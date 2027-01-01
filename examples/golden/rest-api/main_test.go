package main

import (
	"bytes"
	"context"
	"database/sql"
	"database/sql/driver"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/myrk-kale/golemm/pkg/gsync"
)

// In-process database/sql/driver for race-free end-to-end SQL testing without CGo.
type memDB struct {
	mu      sync.Mutex
	nextID  int64
	tasks   map[int64]Task
	created bool
}

var (
	memDriversMu sync.Mutex
	memDrivers   = map[string]*memDB{}
)

type memDriver struct{}

func init() {
	sql.Register("memtasks", memDriver{})
}

func (memDriver) Open(name string) (driver.Conn, error) {
	memDriversMu.Lock()
	defer memDriversMu.Unlock()
	db, ok := memDrivers[name]
	if !ok {
		db = &memDB{tasks: make(map[int64]Task)}
		memDrivers[name] = db
	}
	return &memConn{db: db}, nil
}

type memConn struct{ db *memDB }

func (c *memConn) Prepare(string) (driver.Stmt, error) { return nil, driver.ErrSkip }
func (c *memConn) Close() error                        { return nil }
func (c *memConn) Begin() (driver.Tx, error)           { return nil, driver.ErrSkip }

func (c *memConn) ExecContext(_ context.Context, query string, args []driver.NamedValue) (driver.Result, error) {
	c.db.mu.Lock()
	defer c.db.mu.Unlock()
	switch {
	case strings.HasPrefix(query, "CREATE TABLE"):
		c.db.created = true
		return driver.RowsAffected(0), nil
	case strings.HasPrefix(query, "INSERT INTO tasks"):
		c.db.nextID++
		id := c.db.nextID
		c.db.tasks[id] = Task{
			ID:    id,
			Title: args[0].Value.(string),
			Owner: args[1].Value.(string),
			Done:  args[2].Value.(bool),
		}
		return memResult{lastID: id, rows: 1}, nil
	case strings.HasPrefix(query, "DELETE FROM tasks"):
		id := args[0].Value.(int64)
		if _, ok := c.db.tasks[id]; !ok {
			return driver.RowsAffected(0), nil
		}
		delete(c.db.tasks, id)
		return driver.RowsAffected(1), nil
	default:
		return nil, fmt.Errorf("unsupported exec: %s", query)
	}
}

func (c *memConn) QueryContext(_ context.Context, query string, args []driver.NamedValue) (driver.Rows, error) {
	c.db.mu.Lock()
	defer c.db.mu.Unlock()
	var matched []Task
	switch {
	case strings.Contains(query, "WHERE id = ?"):
		id := args[0].Value.(int64)
		if t, ok := c.db.tasks[id]; ok {
			matched = append(matched, t)
		}
	case strings.Contains(query, "WHERE owner = ?"):
		owner := args[0].Value.(string)
		for _, t := range c.db.tasks {
			if t.Owner == owner {
				matched = append(matched, t)
			}
		}
	default:
		return nil, fmt.Errorf("unsupported query: %s", query)
	}
	return &memRows{tasks: matched}, nil
}

type memResult struct {
	lastID int64
	rows   int64
}

func (r memResult) LastInsertId() (int64, error) { return r.lastID, nil }
func (r memResult) RowsAffected() (int64, error) { return r.rows, nil }

type memRows struct {
	tasks []Task
	idx   int
}

func (r *memRows) Columns() []string { return []string{"id", "title", "owner", "done"} }
func (r *memRows) Close() error      { return nil }
func (r *memRows) Next(dest []driver.Value) error {
	if r.idx >= len(r.tasks) {
		return io.EOF
	}
	t := r.tasks[r.idx]
	r.idx++
	dest[0] = t.ID
	dest[1] = t.Title
	dest[2] = t.Owner
	dest[3] = t.Done
	return nil
}

func TestRESTAPIEndToEnd(t *testing.T) {
	dsn := fmt.Sprintf("test-%d", time.Now().UnixNano())
	db, err := sql.Open("memtasks", dsn)
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	if err := Migrate(context.Background(), db); err != nil {
		t.Fatal(err)
	}

	const secret = "super-secret-hs256-key"
	router, app := NewRouter(db, secret)
	ts := httptest.NewServer(router)
	defer ts.Close()

	// Unauthenticated request must fail with 401.
	resp, err := http.Get(ts.URL + "/tasks")
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	if resp.StatusCode != http.StatusUnauthorized {
		t.Fatalf("expected 401, got %d", resp.StatusCode)
	}

	// Sign real HS256 JWT.
	tok, err := SignJWT(secret, JWTClaims{Sub: "alice", Exp: time.Now().Add(time.Hour).Unix()})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := VerifyJWT("wrong-secret", tok, time.Now().Unix()); err == nil {
		t.Fatal("expected tampered secret rejection")
	}

	// Create tasks concurrently under -race.
	var wg sync.WaitGroup
	for i := 0; i < 8; i++ {
		wg.Add(1)
		go func(idx int) {
			defer wg.Done()
			body := fmt.Sprintf(`{"title":"task-%d"}`, idx)
			req, err := http.NewRequest(http.MethodPost, ts.URL+"/tasks", bytes.NewBufferString(body))
			if err != nil {
				t.Errorf("new req: %v", err)
				return
			}
			req.Header.Set("Authorization", "Bearer "+tok)
			res, err := http.DefaultClient.Do(req)
			if err != nil {
				t.Errorf("post: %v", err)
				return
			}
			defer res.Body.Close()
			if res.StatusCode != http.StatusCreated {
				t.Errorf("expected 201, got %d", res.StatusCode)
			}
		}(i)
	}
	wg.Wait()

	// List tasks.
	req, _ := http.NewRequest(http.MethodGet, ts.URL+"/tasks", nil)
	req.Header.Set("Authorization", "Bearer "+tok)
	res, err := http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	var tasks []Task
	if err := json.NewDecoder(res.Body).Decode(&tasks); err != nil {
		t.Fatal(err)
	}
	res.Body.Close()
	if len(tasks) != 8 {
		t.Fatalf("expected 8 tasks, got %d", len(tasks))
	}

	// Get and delete a specific task.
	getReq, _ := http.NewRequest(http.MethodGet, fmt.Sprintf("%s/tasks/%d", ts.URL, tasks[0].ID), nil)
	getReq.Header.Set("Authorization", "Bearer "+tok)
	getRes, err := http.DefaultClient.Do(getReq)
	if err != nil {
		t.Fatal(err)
	}
	getRes.Body.Close()
	if getRes.StatusCode != http.StatusOK {
		t.Fatalf("expected 200 on get, got %d", getRes.StatusCode)
	}

	delReq, _ := http.NewRequest(http.MethodDelete, fmt.Sprintf("%s/tasks/%d", ts.URL, tasks[0].ID), nil)
	delReq.Header.Set("Authorization", "Bearer "+tok)
	delRes, err := http.DefaultClient.Do(delReq)
	if err != nil {
		t.Fatal(err)
	}
	delRes.Body.Close()
	if delRes.StatusCode != http.StatusNoContent {
		t.Fatalf("expected 204 on delete, got %d", delRes.StatusCode)
	}

	// Verify metrics were recorded safely.
	postCount := gsync.WithResult(app.Metrics, func(m *MetricsState) int64 {
		return m.ByRoute["POST /tasks"]
	})
	if postCount != 8 {
		t.Fatalf("expected 8 POST /tasks metrics, got %d", postCount)
	}
}
