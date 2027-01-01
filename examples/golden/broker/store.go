package main

import (
	"errors"
	"os"
	"strconv"
	"strings"
)

type QueueMessage struct {
	ID    int64
	Queue string
	Body  string
	Acked bool
}

type BrokerState struct {
	NextID   int64
	Messages []QueueMessage
	WALPath  string
}

func appendBrokerWAL(path string, line string) error {
	f, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0600)
	if err != nil {
		return err
	}
	defer f.Close()
	raw := []byte(line + "\n")
	if _, writeErr := f.Write(raw); writeErr != nil {
		return writeErr
	}
	return f.Sync()
}

func RecoverBrokerState(walPath string) (BrokerState, error) {
	empty := BrokerState{
		NextID:   0,
		Messages: make([]QueueMessage, 0, 16),
		WALPath:  walPath,
	}
	raw, err := os.ReadFile(walPath)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return empty, nil
		}
		return empty, err
	}
	text := string(raw)
	lines := strings.Split(text, "\n")
	acked := make(map[int64]bool, 16)
	msgs := make([]QueueMessage, 0, 16)
	var maxID int64
	for i := 0; i < len(lines); i++ {
		line := strings.TrimSpace(lines[i])
		if line == "" {
			continue
		}
		if strings.HasPrefix(line, "ACK\t") {
			idStr := strings.TrimPrefix(line, "ACK\t")
			id, parseErr := strconv.ParseInt(idStr, 10, 64)
			if parseErr == nil {
				acked[id] = true
			}
			continue
		}
		if strings.HasPrefix(line, "ENQ\t") {
			rest := strings.TrimPrefix(line, "ENQ\t")
			parts := strings.SplitN(rest, "\t", 3)
			if len(parts) == 3 {
				id, parseErr := strconv.ParseInt(partAt(parts, 0), 10, 64)
				if parseErr == nil {
					if id > maxID {
						maxID = id
					}
					msgs = append(msgs, QueueMessage{
						ID:    id,
						Queue: partAt(parts, 1),
						Body:  partAt(parts, 2),
						Acked: false,
					})
				}
			}
		}
	}
	live := make([]QueueMessage, 0, 16)
	for i := 0; i < len(msgs); i++ {
		m := msgs[i]
		if !acked[m.ID] {
			live = append(live, m)
		}
	}
	return BrokerState{
		NextID:   maxID,
		Messages: live,
		WALPath:  walPath,
	}, nil
}
