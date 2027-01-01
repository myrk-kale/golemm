package main

import (
	"bufio"
	"fmt"
	"net"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/myrk-kale/golemm/pkg/gsync"
)

type deqRes struct {
	msg QueueMessage
	ok  bool
}

func partAt(parts []string, idx int) string {
	if 0 <= idx && idx < len(parts) {
		return parts[idx]
	}
	return ""
}

type Broker struct {
	State     *gsync.Locked[BrokerState]
	Conns     chan net.Conn
	PubFrames chan []byte
	SubChan   chan []byte
	Published *atomic.Int64
	Dropped   *atomic.Int64
}

func NewBroker(walPath string) (Broker, error) {
	st, err := RecoverBrokerState(walPath)
	return Broker{
		State:     gsync.NewLocked(st),
		Conns:     make(chan net.Conn, 32),
		PubFrames: make(chan []byte, 32),
		SubChan:   make(chan []byte, 32),
		Published: new(atomic.Int64),
		Dropped:   new(atomic.Int64),
	}, err
}

func (b Broker) Enqueue(queue string, body string) (int64, error) {
	return gsync.WithResultErr(b.State, func(s *BrokerState) (int64, error) {
		id := s.NextID + 1
		line := "ENQ\t" + strconv.FormatInt(id, 10) + "\t" + queue + "\t" + body
		if err := appendBrokerWAL(s.WALPath, line); err != nil {
			return 0, err
		}
		s.NextID = id
		msgs := s.Messages
		msgs = append(msgs, QueueMessage{
			ID:    id,
			Queue: queue,
			Body:  body,
			Acked: false,
		})
		s.Messages = msgs
		return id, nil
	})
}

func (b Broker) Dequeue(queue string) (QueueMessage, bool) {
	res := gsync.WithResult(b.State, func(s *BrokerState) deqRes {
		msgs := s.Messages
		for i := 0; i < len(msgs); i++ {
			m := msgs[i]
			if m.Queue == queue && !m.Acked {
				return deqRes{msg: m, ok: true}
			}
		}
		return deqRes{msg: QueueMessage{}, ok: false}
	})
	return res.msg, res.ok
}

func (b Broker) Ack(id int64) (bool, error) {
	return gsync.WithResultErr(b.State, func(s *BrokerState) (bool, error) {
		msgs := s.Messages
		found := false
		for i := 0; i < len(msgs); i++ {
			if msgs[i].ID == id && !msgs[i].Acked {
				found = true
			}
		}
		if !found {
			return false, nil
		}
		line := "ACK\t" + strconv.FormatInt(id, 10)
		if err := appendBrokerWAL(s.WALPath, line); err != nil {
			return false, err
		}
		for i := 0; i < len(msgs); i++ {
			if msgs[i].ID == id {
				msgs[i].Acked = true
			}
		}
		return true, nil
	})
}

// Publish transfers ownership of a freshly allocated payload frame into the bounded channel.
func (b Broker) Publish(topic string, payload string) bool {
	frame := []byte(topic + ":" + payload)
	pub := b.PubFrames
	select {
	case pub <- frame:
		b.Published.Add(1)
		return true
	default:
		b.Dropped.Add(1)
		return false
	}
}

func (b Broker) dispatchLoop(wg *sync.WaitGroup) {
	defer wg.Done()
	pub := b.PubFrames
	sub := b.SubChan
	for frame := range pub {
		select {
		case sub <- frame:
		default:
			b.Dropped.Add(1)
		}
	}
	close(sub)
}

func (b Broker) handleCommand(line string) string {
	trimmed := strings.TrimSpace(line)
	if trimmed == "PING" {
		return "PONG"
	}
	if strings.HasPrefix(trimmed, "PUB ") {
		rest := strings.TrimPrefix(trimmed, "PUB ")
		parts := strings.SplitN(rest, " ", 2)
		if len(parts) != 2 {
			return "ERR syntax"
		}
		if b.Publish(partAt(parts, 0), partAt(parts, 1)) {
			return "OK"
		}
		return "FULL"
	}
	if strings.HasPrefix(trimmed, "ENQ ") {
		rest := strings.TrimPrefix(trimmed, "ENQ ")
		parts := strings.SplitN(rest, " ", 2)
		if len(parts) != 2 {
			return "ERR syntax"
		}
		id, err := b.Enqueue(partAt(parts, 0), partAt(parts, 1))
		if err != nil {
			return "ERR " + err.Error()
		}
		return "ENQ " + strconv.FormatInt(id, 10)
	}
	if strings.HasPrefix(trimmed, "DEQ ") {
		q := strings.TrimSpace(strings.TrimPrefix(trimmed, "DEQ "))
		msg, ok := b.Dequeue(q)
		if !ok {
			return "EMPTY"
		}
		return "MSG " + strconv.FormatInt(msg.ID, 10) + " " + msg.Body
	}
	if strings.HasPrefix(trimmed, "ACK ") {
		idStr := strings.TrimSpace(strings.TrimPrefix(trimmed, "ACK "))
		id, err := strconv.ParseInt(idStr, 10, 64)
		if err != nil {
			return "ERR bad id"
		}
		ok, err := b.Ack(id)
		if err != nil {
			return "ERR " + err.Error()
		}
		if !ok {
			return "NOTFOUND"
		}
		return "OK"
	}
	return "ERR unknown"
}

func (b Broker) handleConn(conn net.Conn) {
	defer conn.Close()
	if err := conn.SetReadDeadline(time.Now().Add(5 * time.Second)); err != nil {
		return
	}
	sc := bufio.NewScanner(conn)
	bw := bufio.NewWriter(conn)
	for sc.Scan() {
		line := sc.Text()
		if strings.TrimSpace(line) == "QUIT" {
			return
		}
		reply := b.handleCommand(line)
		if err := conn.SetWriteDeadline(time.Now().Add(5 * time.Second)); err != nil {
			return
		}
		if _, err := bw.WriteString(reply + "\n"); err != nil {
			return
		}
		if err := bw.Flush(); err != nil {
			return
		}
		if err := conn.SetReadDeadline(time.Now().Add(5 * time.Second)); err != nil {
			return
		}
	}
}

func (b Broker) workerLoop(wg *sync.WaitGroup) {
	defer wg.Done()
	conns := b.Conns
	for conn := range conns {
		b.handleConn(conn)
	}
}

func (b Broker) Serve(ln net.Listener, workers int) {
	wg := new(sync.WaitGroup)
	wg.Add(1)
	go b.dispatchLoop(wg)
	for i := 0; i < workers; i++ {
		wg.Add(1)
		go b.workerLoop(wg)
	}
	conns := b.Conns
	pub := b.PubFrames
	for {
		conn, err := ln.Accept()
		if err == nil {
			select {
			case conns <- conn:
			default:
				conn.Close()
				b.Dropped.Add(1)
			}
		} else {
			break
		}
	}
	close(conns)
	close(pub)
	wg.Wait()
}

func main() {
	fmt.Println("broker ready")
}
