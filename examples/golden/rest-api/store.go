package main

import (
	"context"
	"database/sql"
)

type Task struct {
	ID    int64  `json:"id"`
	Title string `json:"title"`
	Owner string `json:"owner"`
	Done  bool   `json:"done"`
}

func Migrate(ctx context.Context, db *sql.DB) error {
	_, err := db.ExecContext(ctx, "CREATE TABLE IF NOT EXISTS tasks (id INTEGER PRIMARY KEY, title TEXT, owner TEXT, done BOOLEAN)")
	return err
}

func CreateTask(ctx context.Context, db *sql.DB, title string, owner string) (Task, error) {
	var zero Task
	res, err := db.ExecContext(ctx, "INSERT INTO tasks (title, owner, done) VALUES (?, ?, ?)", title, owner, false)
	if err != nil {
		return zero, err
	}
	id, err := res.LastInsertId()
	if err != nil {
		return zero, err
	}
	return Task{ID: id, Title: title, Owner: owner, Done: false}, nil
}

func GetTask(ctx context.Context, db *sql.DB, id int64) (Task, error) {
	idPtr := new(int64)
	titlePtr := new(string)
	ownerPtr := new(string)
	donePtr := new(bool)
	row := db.QueryRowContext(ctx, "SELECT id, title, owner, done FROM tasks WHERE id = ?", id)
	err := row.Scan(idPtr, titlePtr, ownerPtr, donePtr)
	if err != nil {
		return Task{}, err
	}
	return Task{ID: *idPtr, Title: *titlePtr, Owner: *ownerPtr, Done: *donePtr}, nil
}

func ListTasks(ctx context.Context, db *sql.DB, owner string) ([]Task, error) {
	rows, err := db.QueryContext(ctx, "SELECT id, title, owner, done FROM tasks WHERE owner = ?", owner)
	if err != nil {
		return make([]Task, 0), err
	}
	defer rows.Close()
	out := make([]Task, 0, 16)
	for rows.Next() {
		idPtr := new(int64)
		titlePtr := new(string)
		ownerPtr := new(string)
		donePtr := new(bool)
		if scanErr := rows.Scan(idPtr, titlePtr, ownerPtr, donePtr); scanErr != nil {
			return make([]Task, 0), scanErr
		}
		out = append(out, Task{ID: *idPtr, Title: *titlePtr, Owner: *ownerPtr, Done: *donePtr})
	}
	if rowsErr := rows.Err(); rowsErr != nil {
		return make([]Task, 0), rowsErr
	}
	return out, nil
}

func DeleteTask(ctx context.Context, db *sql.DB, id int64) (int64, error) {
	res, err := db.ExecContext(ctx, "DELETE FROM tasks WHERE id = ?", id)
	if err != nil {
		return 0, err
	}
	return res.RowsAffected()
}
