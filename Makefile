.PHONY: all build lint test proof smoke

all: lint proof test smoke

build:
	CGO_ENABLED=0 go build -trimpath -o golemm .

lint:
	@files="$$(gofmt -l .)" && { test -z "$$files" || { echo "$$files"; exit 1; }; }
	go vet ./...
	go mod verify

test:
	go test -count=1 -race ./...

proof:
	sh formal/lean/verify.sh
	@set -eu; for file in formal/smt/lifetime.smt2 formal/smt/views.smt2; do \
		result="$$(z3 -T:30 "$$file")"; echo "$$file: $$result"; test "$$result" = unsat; \
	done

smoke: build
	@set -eu; dir="$$(mktemp -d)"; trap 'rm -f "$$dir/check.json"; rmdir "$$dir"' EXIT; \
		./golemm check -o "$$dir/check.json" examples/pipeline; \
		./golemm verify -cert "$$dir/check.json" examples/pipeline; \
		CGO_ENABLED=0 go run ./examples/pipeline
