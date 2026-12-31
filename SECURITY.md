# Security policy

Use [GitHub private vulnerability reporting](https://github.com/myrk-kale/golemm/security/advisories/new) for a program wrongly accepted, a certificate that replays against different input, a proof bypass, or code execution during analysis. Please keep details private while the issue is being evaluated.

Include a minimal package, exact commands and exit statuses, commit ID, target, and the output of `golemm version` and `lean --version`. Remove credentials and unrelated private source. A certificate can disclose source identifiers and program structure.

The project currently maintains the default branch. There are no supported stable release lines yet. A suspected false rejection without a safety impact can go in a public issue.

Read the [trust boundary](docs/verification.md) before using the verifier in a build. Treat inconclusive checks and interrupted jobs as failures.
