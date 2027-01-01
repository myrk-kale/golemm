package main

import (
	"crypto/sha256"
	"encoding/base64"
	"encoding/json"
	"errors"
	"strings"
)

type jwtHeader struct {
	Alg string `json:"alg"`
	Typ string `json:"typ"`
}

type JWTClaims struct {
	Sub string `json:"sub"`
	Exp int64  `json:"exp"`
}

// hmacSHA256 computes RFC 2104 HMAC-SHA256 over key and message using pure stdlib SHA-256.
func hmacSHA256(secret string, msg string) [32]byte {
	keyBytes := []byte(secret)
	var keyBlock [64]byte
	if len(keyBytes) > len(keyBlock) {
		digest := sha256.Sum256(keyBytes)
		for i := 0; i < len(digest); i++ {
			if 0 <= i && i < len(keyBlock) {
				keyBlock[i] = digest[i]
			}
		}
	} else {
		for i := 0; i < len(keyBytes); i++ {
			if 0 <= i && i < len(keyBlock) {
				keyBlock[i] = keyBytes[i]
			}
		}
	}

	msgBytes := []byte(msg)
	inner := make([]byte, 0, 128)
	for i := 0; i < len(keyBlock); i++ {
		inner = append(inner, keyBlock[i]^0x36)
	}
	for i := 0; i < len(msgBytes); i++ {
		inner = append(inner, msgBytes[i])
	}
	innerSum := sha256.Sum256(inner)

	outer := make([]byte, 0, 96)
	for i := 0; i < len(keyBlock); i++ {
		outer = append(outer, keyBlock[i]^0x5c)
	}
	for i := 0; i < len(innerSum); i++ {
		outer = append(outer, innerSum[i])
	}
	return sha256.Sum256(outer)
}

func constantTimeEqual(a []byte, b []byte) bool {
	if len(a) != len(b) {
		return false
	}
	var diff byte
	for i := 0; i < len(a); i++ {
		if 0 <= i && i < len(b) {
			diff = diff | (a[i] ^ b[i])
		}
	}
	return diff == 0
}

func SignJWT(secret string, claims JWTClaims) (string, error) {
	hdr := jwtHeader{Alg: "HS256", Typ: "JWT"}
	hdrRaw, err := json.Marshal(hdr)
	if err != nil {
		return "", err
	}
	claimsRaw, err := json.Marshal(claims)
	if err != nil {
		return "", err
	}
	enc := base64.RawURLEncoding
	hdrB64 := enc.EncodeToString(hdrRaw)
	claimsB64 := enc.EncodeToString(claimsRaw)
	signingInput := hdrB64 + "." + claimsB64
	mac := hmacSHA256(secret, signingInput)
	macSlice := make([]byte, 32)
	for i := 0; i < len(mac); i++ {
		if 0 <= i && i < len(macSlice) {
			macSlice[i] = mac[i]
		}
	}
	sigB64 := enc.EncodeToString(macSlice)
	return signingInput + "." + sigB64, nil
}

func slicePart(parts []string, idx int) string {
	if 0 <= idx && idx < len(parts) {
		return parts[idx]
	}
	return ""
}

func VerifyJWT(secret string, token string, nowUnix int64) (JWTClaims, error) {
	var zero JWTClaims
	parts := strings.Split(token, ".")
	if len(parts) != 3 {
		return zero, errors.New("malformed jwt")
	}
	hdrB64 := slicePart(parts, 0)
	claimsB64 := slicePart(parts, 1)
	sigB64 := slicePart(parts, 2)
	enc := base64.RawURLEncoding

	hdrRaw, err := enc.DecodeString(hdrB64)
	if err != nil {
		return zero, errors.New("invalid jwt header encoding")
	}
	hdr := new(jwtHeader)
	if hdrErr := json.Unmarshal(hdrRaw, hdr); hdrErr != nil {
		return zero, errors.New("invalid jwt header json")
	}
	if hdr.Alg != "HS256" {
		return zero, errors.New("unsupported jwt alg")
	}

	gotSig, err := enc.DecodeString(sigB64)
	if err != nil {
		return zero, errors.New("invalid jwt signature encoding")
	}
	expectedMac := hmacSHA256(secret, hdrB64+"."+claimsB64)
	expectedSlice := make([]byte, 32)
	for i := 0; i < len(expectedMac); i++ {
		if 0 <= i && i < len(expectedSlice) {
			expectedSlice[i] = expectedMac[i]
		}
	}
	if !constantTimeEqual(gotSig, expectedSlice) {
		return zero, errors.New("invalid jwt signature")
	}

	claimsRaw, err := enc.DecodeString(claimsB64)
	if err != nil {
		return zero, errors.New("invalid jwt claims encoding")
	}
	claims := new(JWTClaims)
	if claimsErr := json.Unmarshal(claimsRaw, claims); claimsErr != nil {
		return zero, errors.New("invalid jwt claims json")
	}
	if claims.Sub == "" || claims.Exp <= nowUnix {
		return zero, errors.New("jwt expired or empty subject")
	}
	return *claims, nil
}
