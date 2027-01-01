package main

import (
	"fmt"
	"net"
	"os"

	"google.golang.org/grpc"
)

func NewGRPCServer() *grpc.Server {
	return grpc.NewServer()
}

func main() {
	dir := os.Getenv("DISTDB_DATA_DIR")
	if dir == "" {
		fmt.Println("dist-db ready (set DISTDB_DATA_DIR to start)")
		return
	}
	node, err := NewRaftNode("node-1", dir+"/wal.bin", dir+"/snapshot.json.gz")
	if err != nil {
		fmt.Println("init raft failed:", err.Error())
		return
	}
	req := node.StartElection()
	wire, err := EncodeVoteProto(req)
	if err != nil {
		fmt.Println("encode vote failed:", err.Error())
		return
	}
	fmt.Println("dist-db node initialized, vote frame bytes:", len(wire))
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		fmt.Println("grpc listen failed:", err.Error())
		return
	}
	defer lis.Close()
	srv := NewGRPCServer()
	defer srv.GracefulStop()
}
