package main

import (
	"bufio"
	"fmt"
	"net"
	"path/filepath"
	"strings"
	"sync"
	"testing"
)

func sendCmd(t *testing.T, addr string, cmds []string) []string {
	t.Helper()
	conn, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	rd := bufio.NewReader(conn)
	var out []string
	for _, cmd := range cmds {
		if _, err := fmt.Fprintln(conn, cmd); err != nil {
			t.Fatal(err)
		}
		line, err := rd.ReadString('\n')
		if err != nil {
			t.Fatal(err)
		}
		out = append(out, strings.TrimSpace(line))
	}
	_, _ = fmt.Fprintln(conn, "QUIT")
	return out
}

func TestBrokerTCPPubSubDurableQueueAndRecovery(t *testing.T) {
	walPath := filepath.Join(t.TempDir(), "broker.wal")
	b, err := NewBroker(walPath)
	if err != nil {
		t.Fatal(err)
	}
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	addr := ln.Addr().String()
	done := make(chan struct{})
	go func() {
		b.Serve(ln, 4)
		close(done)
	}()

	// Basic ping + durable enqueue + dequeue + ack + pub/sub.
	res := sendCmd(t, addr, []string{
		"PING",
		"ENQ jobs job-one",
		"ENQ jobs job-two",
		"DEQ jobs",
		"ACK 1",
		"PUB events hello-world",
	})
	if res[0] != "PONG" || res[1] != "ENQ 1" || res[2] != "ENQ 2" || res[3] != "MSG 1 job-one" || res[4] != "OK" || res[5] != "OK" {
		t.Fatalf("unexpected protocol replies: %v", res)
	}

	// Verify linear ownership frame arrived on SubChan.
	gotFrame := <-b.SubChan
	if string(gotFrame) != "events:hello-world" {
		t.Fatalf("unexpected pub/sub frame: %q", string(gotFrame))
	}

	// Concurrent TCP clients hammering ENQ/PUB under -race.
	var wg sync.WaitGroup
	for i := 0; i < 6; i++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			sendCmd(t, addr, []string{
				fmt.Sprintf("ENQ jobs item-%d", id),
				fmt.Sprintf("PUB news msg-%d", id),
			})
		}(i)
	}
	wg.Wait()

	// Shut down server cleanly.
	ln.Close()
	<-done

	// Verify crash recovery preserves unacked job-two (id=2) and drops acked job-one (id=1).
	recovered, err := NewBroker(walPath)
	if err != nil {
		t.Fatal(err)
	}
	msg, ok := recovered.Dequeue("jobs")
	if !ok || msg.ID != 2 || msg.Body != "job-two" {
		t.Fatalf("expected unacked job-two after recovery, got (%+v, %v)", msg, ok)
	}
}
