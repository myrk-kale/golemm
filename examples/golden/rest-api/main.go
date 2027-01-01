package main

import (
	"database/sql"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"strconv"
	"strings"
	"sync/atomic"
	"time"

	"github.com/go-chi/chi/v5"
	"github.com/myrk-kale/golemm/pkg/gsync"
)

type MetricsState struct {
	ByRoute map[string]int64
}

type APIServer struct {
	DB       *sql.DB
	Secret   string
	Requests *atomic.Int64
	Errors   *atomic.Int64
	Metrics  *gsync.Locked[MetricsState]
}

type createTaskReq struct {
	Title string `json:"title"`
}

type healthResp struct {
	Status   string `json:"status"`
	Requests int64  `json:"requests"`
	Errors   int64  `json:"errors"`
}

type errResp struct {
	Error string `json:"error"`
}

func writeJSON(w http.ResponseWriter, status int, payload []byte) {
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(status)
	_, err := w.Write(payload)
	if err != nil {
		return
	}
}

func writeError(w http.ResponseWriter, status int, msg string) {
	raw, err := json.Marshal(errResp{Error: msg})
	if err != nil {
		w.WriteHeader(http.StatusInternalServerError)
		return
	}
	writeJSON(w, status, raw)
}

func (a APIServer) record(route string, started time.Time, status int) {
	a.Requests.Add(1)
	if status >= 400 {
		a.Errors.Add(1)
	}
	a.Metrics.With(func(m *MetricsState) {
		byRoute := m.ByRoute
		byRoute[route] = byRoute[route] + 1
	})
	elapsed := time.Since(started)
	if elapsed < 0 {
		return
	}
}

func (a APIServer) authenticate(r *http.Request) (JWTClaims, bool) {
	auth := r.Header.Get("Authorization")
	if !strings.HasPrefix(auth, "Bearer ") {
		return JWTClaims{}, false
	}
	token := strings.TrimPrefix(auth, "Bearer ")
	claims, err := VerifyJWT(a.Secret, token, time.Now().Unix())
	if err != nil {
		return JWTClaims{}, false
	}
	return claims, true
}

func (a APIServer) handleHealth(w http.ResponseWriter, r *http.Request) {
	started := time.Now()
	resp := healthResp{
		Status:   "ok",
		Requests: a.Requests.Load(),
		Errors:   a.Errors.Load(),
	}
	raw, err := json.Marshal(resp)
	if err != nil {
		a.record("GET /health", started, http.StatusInternalServerError)
		writeError(w, http.StatusInternalServerError, "encode failed")
		return
	}
	a.record("GET /health", started, http.StatusOK)
	writeJSON(w, http.StatusOK, raw)
}

func (a APIServer) handleListTasks(w http.ResponseWriter, r *http.Request) {
	started := time.Now()
	claims, ok := a.authenticate(r)
	if !ok {
		a.record("GET /tasks", started, http.StatusUnauthorized)
		writeError(w, http.StatusUnauthorized, "unauthorized")
		return
	}
	tasks, err := ListTasks(r.Context(), a.DB, claims.Sub)
	if err != nil {
		a.record("GET /tasks", started, http.StatusInternalServerError)
		writeError(w, http.StatusInternalServerError, err.Error())
		return
	}
	raw, err := json.Marshal(tasks)
	if err != nil {
		a.record("GET /tasks", started, http.StatusInternalServerError)
		writeError(w, http.StatusInternalServerError, "encode failed")
		return
	}
	a.record("GET /tasks", started, http.StatusOK)
	writeJSON(w, http.StatusOK, raw)
}

func (a APIServer) handleCreateTask(w http.ResponseWriter, r *http.Request) {
	started := time.Now()
	claims, ok := a.authenticate(r)
	if !ok {
		a.record("POST /tasks", started, http.StatusUnauthorized)
		writeError(w, http.StatusUnauthorized, "unauthorized")
		return
	}
	body, err := io.ReadAll(r.Body)
	if err != nil {
		a.record("POST /tasks", started, http.StatusBadRequest)
		writeError(w, http.StatusBadRequest, "read body failed")
		return
	}
	req := new(createTaskReq)
	if unmarshalErr := json.Unmarshal(body, req); unmarshalErr != nil {
		a.record("POST /tasks", started, http.StatusBadRequest)
		writeError(w, http.StatusBadRequest, "invalid json")
		return
	}
	if strings.TrimSpace(req.Title) == "" {
		a.record("POST /tasks", started, http.StatusBadRequest)
		writeError(w, http.StatusBadRequest, "title required")
		return
	}
	task, err := CreateTask(r.Context(), a.DB, req.Title, claims.Sub)
	if err != nil {
		a.record("POST /tasks", started, http.StatusInternalServerError)
		writeError(w, http.StatusInternalServerError, err.Error())
		return
	}
	raw, err := json.Marshal(task)
	if err != nil {
		a.record("POST /tasks", started, http.StatusInternalServerError)
		writeError(w, http.StatusInternalServerError, "encode failed")
		return
	}
	a.record("POST /tasks", started, http.StatusCreated)
	writeJSON(w, http.StatusCreated, raw)
}

func (a APIServer) handleGetTask(w http.ResponseWriter, r *http.Request) {
	started := time.Now()
	claims, ok := a.authenticate(r)
	if !ok {
		a.record("GET /tasks/{id}", started, http.StatusUnauthorized)
		writeError(w, http.StatusUnauthorized, "unauthorized")
		return
	}
	idStr := chi.URLParam(r, "id")
	id, err := strconv.ParseInt(idStr, 10, 64)
	if err != nil {
		a.record("GET /tasks/{id}", started, http.StatusBadRequest)
		writeError(w, http.StatusBadRequest, "invalid id")
		return
	}
	task, err := GetTask(r.Context(), a.DB, id)
	if err != nil {
		a.record("GET /tasks/{id}", started, http.StatusNotFound)
		writeError(w, http.StatusNotFound, "not found")
		return
	}
	if task.Owner != claims.Sub {
		a.record("GET /tasks/{id}", started, http.StatusForbidden)
		writeError(w, http.StatusForbidden, "forbidden")
		return
	}
	raw, err := json.Marshal(task)
	if err != nil {
		a.record("GET /tasks/{id}", started, http.StatusInternalServerError)
		writeError(w, http.StatusInternalServerError, "encode failed")
		return
	}
	a.record("GET /tasks/{id}", started, http.StatusOK)
	writeJSON(w, http.StatusOK, raw)
}

func (a APIServer) handleDeleteTask(w http.ResponseWriter, r *http.Request) {
	started := time.Now()
	_, ok := a.authenticate(r)
	if !ok {
		a.record("DELETE /tasks/{id}", started, http.StatusUnauthorized)
		writeError(w, http.StatusUnauthorized, "unauthorized")
		return
	}
	idStr := chi.URLParam(r, "id")
	id, err := strconv.ParseInt(idStr, 10, 64)
	if err != nil {
		a.record("DELETE /tasks/{id}", started, http.StatusBadRequest)
		writeError(w, http.StatusBadRequest, "invalid id")
		return
	}
	affected, err := DeleteTask(r.Context(), a.DB, id)
	if err != nil {
		a.record("DELETE /tasks/{id}", started, http.StatusInternalServerError)
		writeError(w, http.StatusInternalServerError, err.Error())
		return
	}
	if affected == 0 {
		a.record("DELETE /tasks/{id}", started, http.StatusNotFound)
		writeError(w, http.StatusNotFound, "not found")
		return
	}
	a.record("DELETE /tasks/{id}", started, http.StatusNoContent)
	w.WriteHeader(http.StatusNoContent)
}

func NewRouter(db *sql.DB, secret string) (*chi.Mux, APIServer) {
	initMetrics := MetricsState{ByRoute: make(map[string]int64, 8)}
	app := APIServer{
		DB:       db,
		Secret:   secret,
		Requests: new(atomic.Int64),
		Errors:   new(atomic.Int64),
		Metrics:  gsync.NewLocked(initMetrics),
	}
	r := chi.NewRouter()
	r.Get("/health", app.handleHealth)
	r.Get("/tasks", app.handleListTasks)
	r.Post("/tasks", app.handleCreateTask)
	r.Get("/tasks/{id}", app.handleGetTask)
	r.Delete("/tasks/{id}", app.handleDeleteTask)
	return r, app
}

func main() {
	secret := os.Getenv("JWT_SECRET")
	if secret == "" {
		secret = "dev-secret"
	}
	dsn := os.Getenv("DATABASE_DSN")
	if dsn == "" {
		fmt.Println("rest-api ready (set DATABASE_DSN to start)")
		return
	}
	db, err := sql.Open("memtasks", dsn)
	if err != nil {
		fmt.Println("open db failed:", err.Error())
		return
	}
	defer db.Close()
	r, _ := NewRouter(db, secret)
	srv := &http.Server{
		Addr:              ":8080",
		Handler:           r,
		ReadHeaderTimeout: 5 * time.Second,
	}
	if serveErr := srv.ListenAndServe(); serveErr != nil {
		fmt.Println("server stopped:", serveErr.Error())
	}
}
