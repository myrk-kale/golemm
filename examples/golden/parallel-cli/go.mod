module example.com/golden-parallel-cli

go 1.26.0

require (
	example.com/verified-lib v0.0.0
	github.com/myrk-kale/golemm v0.0.0
	github.com/spf13/cobra v1.9.1
)

require (
	github.com/inconshreveable/mousetrap v1.1.0 // indirect
	github.com/spf13/pflag v1.0.6 // indirect
)

replace github.com/myrk-kale/golemm => ../../..

replace example.com/verified-lib => ../verified-lib
