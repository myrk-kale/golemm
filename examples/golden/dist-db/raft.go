package main

import (
	"encoding/json"
	"errors"
	"maps"

	"github.com/myrk-kale/golemm/pkg/gsync"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

const (
	RoleFollower  int = 0
	RoleCandidate int = 1
	RoleLeader    int = 2
)

type VoteRequest struct {
	Term         uint64 `json:"term"`
	CandidateID  string `json:"candidate_id"`
	LastLogIndex uint64 `json:"last_log_index"`
	LastLogTerm  uint64 `json:"last_log_term"`
}

type VoteResponse struct {
	Term        uint64 `json:"term"`
	VoteGranted bool   `json:"vote_granted"`
}

type AppendRequest struct {
	Term         uint64     `json:"term"`
	LeaderID     string     `json:"leader_id"`
	PrevLogIndex uint64     `json:"prev_log_index"`
	PrevLogTerm  uint64     `json:"prev_log_term"`
	Entries      []LogEntry `json:"entries"`
	LeaderCommit uint64     `json:"leader_commit"`
}

type AppendResponse struct {
	Term       uint64 `json:"term"`
	Success    bool   `json:"success"`
	MatchIndex uint64 `json:"match_index"`
}

type RaftState struct {
	ID          string
	Term        uint64
	VotedFor    string
	Role        int
	Log         []LogEntry
	CommitIndex uint64
	Applied     uint64
	KV          map[string]string
	WALPath     string
	SnapPath    string
}

type kvRes struct {
	val string
	ok  bool
}

type RaftNode struct {
	State *gsync.Locked[RaftState]
}

func LoadRaftState(id string, walPath string, snapPath string) (RaftState, error) {
	recovered, err := RecoverWAL(walPath)
	if err != nil {
		return RaftState{
			Log: make([]LogEntry, 0),
			KV:  make(map[string]string),
		}, err
	}
	kv := make(map[string]string, 16)
	for i := 0; i < len(recovered); i++ {
		kv[recovered[i].Key] = recovered[i].Value
	}
	return RaftState{
		ID:          id,
		Term:        0,
		VotedFor:    "",
		Role:        RoleFollower,
		Log:         recovered,
		CommitIndex: uint64(len(recovered)),
		Applied:     uint64(len(recovered)),
		KV:          kv,
		WALPath:     walPath,
		SnapPath:    snapPath,
	}, nil
}

func NewRaftNode(id string, walPath string, snapPath string) (RaftNode, error) {
	st, err := LoadRaftState(id, walPath, snapPath)
	return RaftNode{State: gsync.NewLocked(st)}, err
}

func lastLogInfo(log []LogEntry) (uint64, uint64) {
	if len(log) == 0 {
		return 0, 0
	}
	idx := len(log) - 1
	if 0 <= idx && idx < len(log) {
		return log[idx].Index, log[idx].Term
	}
	return 0, 0
}

func (n RaftNode) StartElection() VoteRequest {
	return gsync.WithResult(n.State, func(s *RaftState) VoteRequest {
		s.Term = s.Term + 1
		s.Role = RoleCandidate
		s.VotedFor = s.ID
		lastIdx, lastTerm := lastLogInfo(s.Log)
		return VoteRequest{
			Term:         s.Term,
			CandidateID:  s.ID,
			LastLogIndex: lastIdx,
			LastLogTerm:  lastTerm,
		}
	})
}

func (n RaftNode) BecomeLeader(expectedTerm uint64) bool {
	return gsync.WithResult(n.State, func(s *RaftState) bool {
		if s.Term == expectedTerm && s.Role == RoleCandidate {
			s.Role = RoleLeader
			return true
		}
		return false
	})
}

func (n RaftNode) HandleVote(req VoteRequest) VoteResponse {
	return gsync.WithResult(n.State, func(s *RaftState) VoteResponse {
		if req.Term < s.Term {
			return VoteResponse{Term: s.Term, VoteGranted: false}
		}
		if req.Term > s.Term {
			s.Term = req.Term
			s.Role = RoleFollower
			s.VotedFor = ""
		}
		lastIdx, lastTerm := lastLogInfo(s.Log)
		upToDate := req.LastLogTerm > lastTerm || (req.LastLogTerm == lastTerm && req.LastLogIndex >= lastIdx)
		if (s.VotedFor == "" || s.VotedFor == req.CandidateID) && upToDate {
			s.VotedFor = req.CandidateID
			return VoteResponse{Term: s.Term, VoteGranted: true}
		}
		return VoteResponse{Term: s.Term, VoteGranted: false}
	})
}

func (n RaftNode) Propose(key string, value string) (LogEntry, error) {
	return gsync.WithResultErr(n.State, func(s *RaftState) (LogEntry, error) {
		if s.Role != RoleLeader {
			return LogEntry{}, errors.New("not leader")
		}
		lastIdx, _ := lastLogInfo(s.Log)
		entry := LogEntry{
			Index: lastIdx + 1,
			Term:  s.Term,
			Key:   key,
			Value: value,
		}
		if err := AppendWAL(s.WALPath, entry); err != nil {
			return LogEntry{}, err
		}
		log := s.Log
		log = append(log, entry)
		s.Log = log
		return entry, nil
	})
}

func (n RaftNode) AdvanceCommit(commitIndex uint64) {
	n.State.With(func(s *RaftState) {
		log := s.Log
		target := commitIndex
		if target > uint64(len(log)) {
			target = uint64(len(log))
		}
		if target > s.CommitIndex {
			s.CommitIndex = target
		}
		kv := s.KV
		for s.Applied < s.CommitIndex {
			pos := int(s.Applied)
			if 0 <= pos && pos < len(log) {
				kv[log[pos].Key] = log[pos].Value
			}
			s.Applied = s.Applied + 1
		}
	})
}

func (n RaftNode) HandleAppend(req AppendRequest) AppendResponse {
	reqTerm := req.Term
	prevLogIndex := req.PrevLogIndex
	prevLogTerm := req.PrevLogTerm
	leaderCommit := req.LeaderCommit

	hdrResp := gsync.WithResult(n.State, func(s *RaftState) AppendResponse {
		log := s.Log
		if reqTerm < s.Term {
			return AppendResponse{Term: s.Term, Success: false, MatchIndex: uint64(len(log))}
		}
		if reqTerm >= s.Term {
			s.Term = reqTerm
			s.Role = RoleFollower
		}
		if prevLogIndex > 0 {
			if prevLogIndex > uint64(len(log)) {
				return AppendResponse{Term: s.Term, Success: false, MatchIndex: uint64(len(log))}
			}
			prevPos := int(prevLogIndex) - 1
			if 0 <= prevPos && prevPos < len(log) {
				if log[prevPos].Term != prevLogTerm {
					return AppendResponse{Term: s.Term, Success: false, MatchIndex: uint64(len(log))}
				}
			}
		}
		return AppendResponse{Term: s.Term, Success: true, MatchIndex: uint64(len(log))}
	})
	if !hdrResp.Success {
		return hdrResp
	}

	reqEntries := req.Entries
	for i := 0; i < len(reqEntries); i++ {
		entry := reqEntries[i]
		stepResp := gsync.WithResult(n.State, func(s *RaftState) AppendResponse {
			log := s.Log
			if entry.Index == uint64(len(log))+1 {
				if err := AppendWAL(s.WALPath, entry); err != nil {
					return AppendResponse{Term: s.Term, Success: false, MatchIndex: uint64(len(log))}
				}
				log = append(log, entry)
				s.Log = log
			}
			return AppendResponse{Term: s.Term, Success: true, MatchIndex: uint64(len(log))}
		})
		if !stepResp.Success {
			return stepResp
		}
	}

	return gsync.WithResult(n.State, func(s *RaftState) AppendResponse {
		log := s.Log
		if leaderCommit > s.CommitIndex {
			nextCommit := leaderCommit
			if nextCommit > uint64(len(log)) {
				nextCommit = uint64(len(log))
			}
			s.CommitIndex = nextCommit
		}
		kv := s.KV
		for s.Applied < s.CommitIndex {
			pos := int(s.Applied)
			if 0 <= pos && pos < len(log) {
				kv[log[pos].Key] = log[pos].Value
			}
			s.Applied = s.Applied + 1
		}
		return AppendResponse{Term: s.Term, Success: true, MatchIndex: uint64(len(log))}
	})
}

func (n RaftNode) Get(key string) (string, bool) {
	r := gsync.WithResult(n.State, func(s *RaftState) kvRes {
		kv := s.KV
		v, ok := kv[key]
		return kvRes{val: v, ok: ok}
	})
	return r.val, r.ok
}

func (n RaftNode) SaveSnapshot() error {
	return n.State.WithErr(func(s *RaftState) error {
		lastIdx, lastTerm := lastLogInfo(s.Log)
		snap := SnapshotData{
			LastIncludedIndex: lastIdx,
			LastIncludedTerm:  lastTerm,
			KV:                maps.Clone(s.KV),
		}
		return WriteSnapshotAtomic(s.SnapPath, snap)
	})
}

func (n RaftNode) LoadSnapshot() error {
	return n.State.WithErr(func(s *RaftState) error {
		snap, err := ReadSnapshot(s.SnapPath)
		if err != nil {
			return err
		}
		s.KV = maps.Clone(snap.KV)
		s.CommitIndex = snap.LastIncludedIndex
		s.Applied = snap.LastIncludedIndex
		return nil
	})
}

// Protobuf wire framing across the google.golang.org/protobuf S20 boundary.
func EncodeVoteProto(req VoteRequest) ([]byte, error) {
	raw, err := json.Marshal(req)
	if err != nil {
		return make([]byte, 0), err
	}
	msg := wrapperspb.Bytes(raw)
	wire, marshalErr := proto.Marshal(msg)
	if marshalErr != nil {
		return make([]byte, 0), marshalErr
	}
	return wire, nil
}

func DecodeVoteProto(wire []byte) (VoteRequest, error) {
	var zero VoteRequest
	msg := new(wrapperspb.BytesValue)
	if err := proto.Unmarshal(wire, msg); err != nil {
		return zero, err
	}
	req := new(VoteRequest)
	if unmarshalErr := json.Unmarshal(msg.GetValue(), req); unmarshalErr != nil {
		return zero, unmarshalErr
	}
	return *req, nil
}
