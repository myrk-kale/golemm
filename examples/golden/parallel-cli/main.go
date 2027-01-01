package main

import (
	"errors"
	"fmt"

	"github.com/spf13/cobra"
)

func BuildCLI() *cobra.Command {
	root := &cobra.Command{
		Use:   "parallel-cli",
		Short: "Verified parallel file digest and gzip analyzer",
	}
	scan := &cobra.Command{
		Use:   "scan",
		Short: "Scan a directory in parallel using verified-lib",
		RunE: func(cmd *cobra.Command, args []string) error {
			if len(args) == 0 {
				return errors.New("target directory required")
			}
			lines, err := ScanDirectory(args[0], 4)
			if err != nil {
				return err
			}
			for i := 0; i < len(lines); i++ {
				fmt.Println(lines[i])
			}
			return nil
		},
	}
	root.AddCommand(scan)
	return root
}

func main() {
	cmd := BuildCLI()
	if err := cmd.Execute(); err != nil {
		fmt.Println("error:", err.Error())
	}
}
