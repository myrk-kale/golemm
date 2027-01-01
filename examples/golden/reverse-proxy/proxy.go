package main

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"net/http"
	"sync/atomic"
	"time"

	"github.com/myrk-kale/golemm/pkg/gsync"
)

type BackendInfo struct {
	URL     string
	Healthy bool
}

type PoolState struct {
	Backends []BackendInfo
}

type pickRes struct {
	url string
	ok  bool
}

type ReverseProxy struct {
	Pool    *gsync.Locked[PoolState]
	Client  *http.Client
	NextIdx *atomic.Int64
	Proxied *atomic.Int64
}

func NewReverseProxy(urls []string, client *http.Client) ReverseProxy {
	initState := PoolState{Backends: make([]BackendInfo, 0, 8)}
	pool := gsync.NewLocked(initState)
	for i := 0; i < len(urls); i++ {
		u := urls[i]
		pool.With(func(s *PoolState) {
			b := s.Backends
			b = append(b, BackendInfo{
				URL:     u,
				Healthy: true,
			})
			s.Backends = b
		})
	}
	return ReverseProxy{
		Pool:    pool,
		Client:  client,
		NextIdx: new(atomic.Int64),
		Proxied: new(atomic.Int64),
	}
}

func (p ReverseProxy) PickBackend() (string, bool) {
	start := p.NextIdx.Add(1) - 1
	res := gsync.WithResult(p.Pool, func(s *PoolState) pickRes {
		backends := s.Backends
		n := len(backends)
		if n == 0 {
			return pickRes{url: "", ok: false}
		}
		div := int64(n)
		for offset := 0; offset < n; offset++ {
			if div != 0 {
				idx := int((start + int64(offset)) % div)
				if idx < 0 {
					idx = -idx
				}
				if 0 <= idx && idx < len(backends) {
					if backends[idx].Healthy {
						return pickRes{url: backends[idx].URL, ok: true}
					}
				}
			}
		}
		return pickRes{url: "", ok: false}
	})
	return res.url, res.ok
}

func (p ReverseProxy) CheckHealthOnce() {
	urls := make([]string, 0, 8)
	n := gsync.WithResult(p.Pool, func(s *PoolState) int {
		backends := s.Backends
		return len(backends)
	})
	for i := 0; i < n; i++ {
		idx := i
		u := gsync.WithResult(p.Pool, func(s *PoolState) string {
			backends := s.Backends
			if 0 <= idx && idx < len(backends) {
				return backends[idx].URL
			}
			return ""
		})
		urls = append(urls, u)
	}
	for i := 0; i < len(urls); i++ {
		target := urls[i]
		if target == "" {
			continue
		}
		healthy := false
		resp, err := p.Client.Get(target + "/healthz")
		if err == nil {
			if resp.StatusCode == http.StatusOK {
				healthy = true
			}
			resp.Body.Close()
		}
		idx := i
		ok := healthy
		p.Pool.With(func(s *PoolState) {
			backends := s.Backends
			if 0 <= idx && idx < len(backends) {
				backends[idx].Healthy = ok
			}
		})
	}
}

func (p ReverseProxy) RunHealthLoop(ctx context.Context, interval time.Duration) {
	ticker := time.NewTicker(interval)
	defer ticker.Stop()
	done := ctx.Done()
	tick := ticker.C
	for {
		select {
		case <-done:
			return
		case <-tick:
			p.CheckHealthOnce()
		}
	}
}

func (p ReverseProxy) HandleHTTP(w http.ResponseWriter, r *http.Request) {
	backend, ok := p.PickBackend()
	if !ok {
		w.WriteHeader(http.StatusServiceUnavailable)
		return
	}
	body, err := io.ReadAll(r.Body)
	if err != nil {
		w.WriteHeader(http.StatusBadGateway)
		return
	}
	targetURL := backend + r.URL.Path
	if r.URL.RawQuery != "" {
		targetURL = targetURL + "?" + r.URL.RawQuery
	}
	req, err := http.NewRequestWithContext(r.Context(), r.Method, targetURL, bytes.NewReader(body))
	if err != nil {
		w.WriteHeader(http.StatusBadGateway)
		return
	}
	if ct := r.Header.Get("Content-Type"); ct != "" {
		req.Header.Set("Content-Type", ct)
	}
	resp, err := p.Client.Do(req)
	if err != nil {
		w.WriteHeader(http.StatusBadGateway)
		return
	}
	defer resp.Body.Close()
	respBody, err := io.ReadAll(resp.Body)
	if err != nil {
		w.WriteHeader(http.StatusBadGateway)
		return
	}
	if ct := resp.Header.Get("Content-Type"); ct != "" {
		w.Header().Set("Content-Type", ct)
	}
	w.Header().Set("X-Upstream", backend)
	w.WriteHeader(resp.StatusCode)
	_, err = w.Write(respBody)
	if err != nil {
		return
	}
	p.Proxied.Add(1)
}

func main() {
	fmt.Println("reverse-proxy ready")
}
