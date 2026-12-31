# syntax=docker/dockerfile:1

FROM golang:1.26-bookworm AS builder
WORKDIR /src
COPY go.mod ./
COPY . .
RUN CGO_ENABLED=0 go build -trimpath -o /out/golemm .

FROM golang:1.26-bookworm
ARG ELAN_VERSION=v4.5.0
ARG TARGETARCH

RUN apt-get update -qq \
    && apt-get install -y --no-install-recommends curl ca-certificates tar gzip \
    && rm -rf /var/lib/apt/lists/*

ENV ELAN_HOME=/opt/elan
ENV GOLEMM_CACHE_DIR=/opt/golemm/cache
ENV PATH="/opt/elan/bin:/usr/local/go/bin:${PATH}"

RUN set -eux; \
    case "${TARGETARCH}" in \
      amd64) ELAN_ASSET="elan-x86_64-unknown-linux-gnu.tar.gz"; ELAN_SHA256="797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4" ;; \
      arm64) ELAN_ASSET="elan-aarch64-unknown-linux-gnu.tar.gz"; ELAN_SHA256="" ;; \
      *) echo "unsupported TARGETARCH: ${TARGETARCH}" >&2; exit 1 ;; \
    esac; \
    curl -fsSL "https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/${ELAN_ASSET}" -o /tmp/elan.tar.gz; \
    if [ -n "${ELAN_SHA256}" ]; then echo "${ELAN_SHA256}  /tmp/elan.tar.gz" | sha256sum -c -; fi; \
    tar -xzf /tmp/elan.tar.gz -C /tmp; \
    /tmp/elan-init -y --no-modify-path --default-toolchain leanprover/lean4:v4.14.0; \
    rm -f /tmp/elan.tar.gz /tmp/elan-init; \
    lean --version

COPY --from=builder /out/golemm /usr/local/bin/golemm
RUN mkdir -p "${GOLEMM_CACHE_DIR}" \
    && golemm cache warm \
    && chmod -R a+rX "${ELAN_HOME}" "${GOLEMM_CACHE_DIR}"

WORKDIR /work
ENTRYPOINT ["golemm"]
