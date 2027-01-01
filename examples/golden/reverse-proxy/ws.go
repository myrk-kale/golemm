package main

import (
	"bufio"
	"bytes"
	"crypto/sha1"
	"encoding/base64"
	"encoding/binary"
	"errors"
	"io"
	"net"
	"sync"
)

const wsGUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

// ComputeWebSocketAccept computes RFC 6455 Sec-WebSocket-Accept header value.
func ComputeWebSocketAccept(secWebSocketKey string) string {
	raw := []byte(secWebSocketKey + wsGUID)
	sum := sha1.Sum(raw)
	digest := make([]byte, 20)
	for i := 0; i < len(sum); i++ {
		if 0 <= i && i < len(digest) {
			digest[i] = sum[i]
		}
	}
	return base64.StdEncoding.EncodeToString(digest)
}

func ReadWSFrame(r *bufio.Reader) (byte, []byte, error) {
	b0, err := r.ReadByte()
	if err != nil {
		return 0, make([]byte, 0), err
	}
	b1, err := r.ReadByte()
	if err != nil {
		return 0, make([]byte, 0), err
	}
	opcode := b0 & 0x0f
	masked := (b1 & 0x80) != 0
	length := int(b1 & 0x7f)
	if length == 126 {
		ext := make([]byte, 2)
		if _, extErr := io.ReadFull(r, ext); extErr != nil {
			return 0, make([]byte, 0), extErr
		}
		length = int(binary.BigEndian.Uint16(ext))
	} else if length == 127 {
		return 0, make([]byte, 0), errors.New("frame too large")
	}
	var maskKey [4]byte
	if masked {
		mBuf := make([]byte, 4)
		if _, maskErr := io.ReadFull(r, mBuf); maskErr != nil {
			return 0, make([]byte, 0), maskErr
		}
		for i := 0; i < len(maskKey); i++ {
			if 0 <= i && i < len(mBuf) {
				maskKey[i] = mBuf[i]
			}
		}
	}
	payload := make([]byte, 0, 64)
	for i := 0; i < length; i++ {
		ch, chErr := r.ReadByte()
		if chErr != nil {
			return 0, make([]byte, 0), chErr
		}
		if masked {
			mIdx := i % 4
			if 0 <= mIdx && mIdx < len(maskKey) {
				ch = ch ^ maskKey[mIdx]
			}
		}
		payload = append(payload, ch)
	}
	return opcode, payload, nil
}

func WriteWSFrame(w *bufio.Writer, opcode byte, payload []byte) error {
	if err := w.WriteByte(0x80 | (opcode & 0x0f)); err != nil {
		return err
	}
	n := len(payload)
	if n < 126 {
		if err := w.WriteByte(byte(n)); err != nil {
			return err
		}
	} else if n <= 65535 {
		if err := w.WriteByte(126); err != nil {
			return err
		}
		ext := make([]byte, 2)
		binary.BigEndian.PutUint16(ext, uint16(n))
		if _, err := w.Write(ext); err != nil {
			return err
		}
	} else {
		return errors.New("frame too large")
	}
	if _, err := w.Write(payload); err != nil {
		return err
	}
	return w.Flush()
}

func closeFrameChan(ch chan<- []byte) {
	close(ch)
}

func wsPumpRead(wg *sync.WaitGroup, connCh <-chan net.Conn, out chan<- []byte) {
	defer wg.Done()
	defer closeFrameChan(out)
	conn, ok := <-connCh
	if !ok {
		return
	}
	defer conn.Close()
	rd := bufio.NewReader(conn)
	for {
		opcode, payload, err := ReadWSFrame(rd)
		if err != nil {
			return
		}
		if opcode == 8 {
			return
		}
		raw := make([]byte, uint(len(payload)+1))
		if len(raw) > 0 {
			raw[0] = opcode
		}
		for i := 0; i < len(payload); i++ {
			pos := i + 1
			if 0 <= pos && pos < len(raw) {
				raw[pos] = payload[i]
			}
		}
		frame := bytes.Clone(raw)
		out <- frame
	}
}

func wsPumpWrite(wg *sync.WaitGroup, connCh <-chan net.Conn, in <-chan []byte) {
	defer wg.Done()
	conn, ok := <-connCh
	if !ok {
		return
	}
	defer conn.Close()
	wr := bufio.NewWriter(conn)
	for frame := range in {
		if len(frame) > 0 {
			opcode := frame[0]
			body := make([]byte, 0, 64)
			for i := 1; i < len(frame); i++ {
				if 0 <= i && i < len(frame) {
					body = append(body, frame[i])
				}
			}
			if err := WriteWSFrame(wr, opcode, body); err != nil {
				return
			}
		}
	}
}

// RelayWebSocket relays RFC 6455 frames bidirectionally using linear chan net.Conn and chan []byte ownership transfer.
func RelayWebSocket(c2uInCh <-chan net.Conn, u2cOutCh <-chan net.Conn, u2cInCh <-chan net.Conn, c2uOutCh <-chan net.Conn) {
	c2u := make(chan []byte, 16)
	u2c := make(chan []byte, 16)
	wg := new(sync.WaitGroup)
	wg.Add(4)
	go wsPumpRead(wg, c2uInCh, c2u)
	go wsPumpWrite(wg, c2uOutCh, c2u)
	go wsPumpRead(wg, u2cInCh, u2c)
	go wsPumpWrite(wg, u2cOutCh, u2c)
	wg.Wait()
}
