package main

import (
	"fmt"
	"net"
	"path/filepath"
	"sync"
	"testing"
)

func TestThreeNodeClusterReplicationWALAndSnapshot(t *testing.T) {
	dir := t.TempDir()
	nodes := make([]RaftNode, 3)
	for i := 0; i < 3; i++ {
		n, err := NewRaftNode(
			fmt.Sprintf("node-%d", i+1),
			filepath.Join(dir, fmt.Sprintf("wal-%d.bin", i+1)),
			filepath.Join(dir, fmt.Sprintf("snap-%d.json.gz", i+1)),
		)
		if err != nil {
			t.Fatal(err)
		}
		nodes[i] = n
	}

	// Node 0 starts election; encode/decode vote over Protobuf wire format.
	voteReq := nodes[0].StartElection()
	wire, err := EncodeVoteProto(voteReq)
	if err != nil {
		t.Fatal(err)
	}
	decodedReq, err := DecodeVoteProto(wire)
	if err != nil {
		t.Fatal(err)
	}
	votes := 1
	for i := 1; i < 3; i++ {
		resp := nodes[i].HandleVote(decodedReq)
		if resp.VoteGranted {
			votes++
		}
	}
	if votes != 3 || !nodes[0].BecomeLeader(voteReq.Term) {
		t.Fatalf("leader election failed: votes=%d", votes)
	}

	// Propose 12 keys concurrently on the leader under -race, replicate via AppendEntries.
	var wg sync.WaitGroup
	var repMu sync.Mutex
	for i := 0; i < 12; i++ {
		wg.Add(1)
		go func(idx int) {
			defer wg.Done()
			key := fmt.Sprintf("k-%d", idx)
			val := fmt.Sprintf("v-%d", idx)
			repMu.Lock()
			defer repMu.Unlock()
			entry, err := nodes[0].Propose(key, val)
			if err != nil {
				t.Errorf("propose: %v", err)
				return
			}
			acks := 1
			for p := 1; p < 3; p++ {
				resp := nodes[p].HandleAppend(AppendRequest{
					Term:         entry.Term,
					LeaderID:     "node-1",
					PrevLogIndex: entry.Index - 1,
					PrevLogTerm:  entry.Term,
					Entries:      []LogEntry{entry},
					LeaderCommit: entry.Index,
				})
				if resp.Success {
					acks++
				}
			}
			if acks >= 2 {
				nodes[0].AdvanceCommit(entry.Index)
			}
		}(i)
	}
	wg.Wait()

	// All 3 nodes must have replicated and applied every key.
	for nIdx, n := range nodes {
		for i := 0; i < 12; i++ {
			v, ok := n.Get(fmt.Sprintf("k-%d", i))
			if !ok || v != fmt.Sprintf("v-%d", i) {
				t.Fatalf("node %d missing key k-%d: got (%q, %v)", nIdx, i, v, ok)
			}
		}
	}

	// Verify crash recovery from binary WAL on disk.
	restarted, err := NewRaftNode("node-2-recovered", filepath.Join(dir, "wal-2.bin"), filepath.Join(dir, "snap-2.json.gz"))
	if err != nil {
		t.Fatal(err)
	}
	if v, ok := restarted.Get("k-7"); !ok || v != "v-7" {
		t.Fatalf("WAL recovery failed: got (%q, %v)", v, ok)
	}

	// Verify atomic gzip snapshot save + restore into a fresh node.
	if err := nodes[0].SaveSnapshot(); err != nil {
		t.Fatal(err)
	}
	fresh, err := NewRaftNode("node-4", filepath.Join(dir, "wal-4.bin"), filepath.Join(dir, "snap-1.json.gz"))
	if err != nil {
		t.Fatal(err)
	}
	if err := fresh.LoadSnapshot(); err != nil {
		t.Fatal(err)
	}
	if v, ok := fresh.Get("k-11"); !ok || v != "v-11" {
		t.Fatalf("snapshot restore failed: got (%q, %v)", v, ok)
	}

	// Verify gRPC server construction & clean shutdown.
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	srv := NewGRPCServer()
	go func() {
		_ = srv.Serve(lis)
	}()
	srv.GracefulStop()
}
