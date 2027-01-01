package main

import (
	"bufio"
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/pem"
	"io"
	"math/big"
	"net"
	"net/http"
	"net/http/httptest"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

func generateTestCert(t *testing.T) (certPEM, keyPEM []byte) {
	t.Helper()
	priv, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	tmpl := &x509.Certificate{
		SerialNumber:          big.NewInt(1),
		Subject:               pkix.Name{CommonName: "127.0.0.1"},
		NotBefore:             time.Now().Add(-time.Hour),
		NotAfter:              time.Now().Add(time.Hour),
		KeyUsage:              x509.KeyUsageKeyEncipherment | x509.KeyUsageDigitalSignature | x509.KeyUsageCertSign,
		ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
		IPAddresses:           []net.IP{net.ParseIP("127.0.0.1")},
		IsCA:                  true,
		BasicConstraintsValid: true,
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &priv.PublicKey, priv)
	if err != nil {
		t.Fatal(err)
	}
	keyDER, err := x509.MarshalECPrivateKey(priv)
	if err != nil {
		t.Fatal(err)
	}
	certPEM = pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der})
	keyPEM = pem.EncodeToMemory(&pem.Block{Type: "EC PRIVATE KEY", Bytes: keyDER})
	return certPEM, keyPEM
}

func TestReverseProxyHTTPSHTTP2LoadBalancingAndHealthChecks(t *testing.T) {
	certPEM, keyPEM := generateTestCert(t)
	srvTLS, err := NewServerTLSConfig(certPEM, keyPEM)
	if err != nil {
		t.Fatal(err)
	}
	client, err := NewPooledHTTP2Client(certPEM)
	if err != nil {
		t.Fatal(err)
	}

	var healthy1 atomic.Bool
	healthy1.Store(true)
	makeBackend := func(name string, healthy *atomic.Bool) *httptest.Server {
		ts := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			if r.URL.Path == "/healthz" {
				if healthy != nil && !healthy.Load() {
					w.WriteHeader(http.StatusServiceUnavailable)
					return
				}
				w.WriteHeader(http.StatusOK)
				return
			}
			w.Header().Set("Content-Type", "text/plain")
			_, _ = w.Write([]byte(name + ":" + r.Proto))
		}))
		ts.EnableHTTP2 = true
		ts.TLS = srvTLS.Clone()
		ts.StartTLS()
		return ts
	}

	b1 := makeBackend("b1", &healthy1)
	defer b1.Close()
	b2 := makeBackend("b2", nil)
	defer b2.Close()

	proxy := NewReverseProxy([]string{b1.URL, b2.URL}, client)
	mux := http.NewServeMux()
	mux.HandleFunc("/", proxy.HandleHTTP)

	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	tlsLn := tls.NewListener(ln, srvTLS)
	httpSrv := &http.Server{Handler: mux}
	go func() { _ = httpSrv.Serve(tlsLn) }()
	defer httpSrv.Close()

	proxyURL := "https://" + ln.Addr().String()

	// Concurrent HTTPS/HTTP2 requests hit both backends.
	var wg sync.WaitGroup
	for i := 0; i < 6; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			res, err := client.Get(proxyURL + "/ping")
			if err != nil {
				t.Errorf("proxy get: %v", err)
				return
			}
			defer res.Body.Close()
			if res.StatusCode != http.StatusOK {
				t.Errorf("expected 200, got %d", res.StatusCode)
			}
		}()
	}
	wg.Wait()
	if proxy.Proxied.Load() != 6 {
		t.Fatalf("expected 6 proxied requests, got %d", proxy.Proxied.Load())
	}

	// Mark backend 1 unhealthy and run health check loop; traffic must route exclusively to b2.
	healthy1.Store(false)
	ctx, cancel := context.WithCancel(context.Background())
	go proxy.RunHealthLoop(ctx, 20*time.Millisecond)
	time.Sleep(60 * time.Millisecond)
	cancel()

	for i := 0; i < 4; i++ {
		res, err := client.Get(proxyURL + "/after-failover")
		if err != nil {
			t.Fatal(err)
		}
		raw, _ := io.ReadAll(res.Body)
		res.Body.Close()
		if string(raw)[:2] != "b2" {
			t.Fatalf("expected failover to b2, got %q", string(raw))
		}
	}
}

func TestWebSocketRFC6455AcceptAndRelay(t *testing.T) {
	// RFC 6455 Section 1.3 official test vector.
	got := ComputeWebSocketAccept("dGhlIHNhbXBsZSBub25jZQ==")
	want := "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
	if got != want {
		t.Fatalf("RFC 6455 accept mismatch: got %q, want %q", got, want)
	}

	// Test bidirectional frame relay over net.Pipe pairs using linear chan net.Conn and chan []byte transfer.
	clientA, relayAIn := net.Pipe()
	relayAOut, upstreamA := net.Pipe()
	upstreamB, relayBIn := net.Pipe()
	relayBOut, clientB := net.Pipe()

	c2uInCh := make(chan net.Conn, 1)
	u2cOutCh := make(chan net.Conn, 1)
	u2cInCh := make(chan net.Conn, 1)
	c2uOutCh := make(chan net.Conn, 1)
	c2uInCh <- relayAIn
	u2cOutCh <- relayBOut
	u2cInCh <- relayBIn
	c2uOutCh <- relayAOut

	done := make(chan struct{})
	go func() {
		RelayWebSocket(c2uInCh, u2cOutCh, u2cInCh, c2uOutCh)
		close(done)
	}()

	// Client sends a text frame, upstream echoes it back, then both send close frames.
	go func() {
		w := bufio.NewWriter(clientA)
		_ = WriteWSFrame(w, 1, []byte("hello-ws"))
		_ = WriteWSFrame(w, 8, nil)
		clientA.Close()
	}()
	go func() {
		r := bufio.NewReader(upstreamA)
		op, payload, err := ReadWSFrame(r)
		if err != nil || op != 1 || string(payload) != "hello-ws" {
			t.Errorf("upstream read failed: op=%d payload=%q err=%v", op, string(payload), err)
		}
		w := bufio.NewWriter(upstreamB)
		_ = WriteWSFrame(w, 1, []byte("echo:"+string(payload)))
		_ = WriteWSFrame(w, 8, nil)
		upstreamA.Close()
		upstreamB.Close()
	}()

	r := bufio.NewReader(clientB)
	op, payload, err := ReadWSFrame(r)
	if err != nil || op != 1 || string(payload) != "echo:hello-ws" {
		t.Fatalf("client read failed: op=%d payload=%q err=%v", op, string(payload), err)
	}
	clientB.Close()
	relayAIn.Close()
	relayAOut.Close()
	relayBIn.Close()
	relayBOut.Close()
	<-done
}
