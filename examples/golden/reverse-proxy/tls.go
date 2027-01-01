package main

import (
	"crypto/tls"
	"crypto/x509"
	"errors"
	"net/http"
	"time"
)

func NewServerTLSConfig(certPEM []byte, keyPEM []byte) (*tls.Config, error) {
	cert, err := tls.X509KeyPair(certPEM, keyPEM)
	if err != nil {
		return &tls.Config{MinVersion: tls.VersionTLS12}, err
	}
	certs := make([]tls.Certificate, 0, 1)
	certs = append(certs, cert)
	protos := []string{"h2", "http/1.1"}
	cfg := &tls.Config{
		Certificates: certs,
		NextProtos:   protos,
		MinVersion:   tls.VersionTLS12,
	}
	return cfg, nil
}

func NewPooledHTTP2Client(caPEM []byte) (*http.Client, error) {
	pool := x509.NewCertPool()
	ok := pool.AppendCertsFromPEM(caPEM)
	tlsCfg := &tls.Config{
		RootCAs:    pool,
		MinVersion: tls.VersionTLS12,
	}
	tr := &http.Transport{
		TLSClientConfig:     tlsCfg,
		ForceAttemptHTTP2:   true,
		MaxIdleConns:        64,
		MaxIdleConnsPerHost: 16,
		IdleConnTimeout:     30 * time.Second,
	}
	client := &http.Client{
		Transport: tr,
		Timeout:   10 * time.Second,
	}
	if !ok {
		return client, errors.New("invalid CA PEM")
	}
	return client, nil
}
