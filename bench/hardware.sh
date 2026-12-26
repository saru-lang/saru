#!/bin/sh
# Checks on a real machine what an emulator cannot show of programs for x86-64:
# that no race comes up, and how fast they are.
#
#   sh bench/hardware.sh [TIMES]    how often the tests for races run, 20 if not given
set -eu
cd "$(dirname "$0")/.."
if [ "$(uname -s) $(uname -m)" != "Linux x86_64" ]; then
	echo "this is not Linux on x86-64" >&2
	exit 1
fi
grep -m 1 "model name" /proc/cpuinfo || true
nproc

echo "== correctness"
go test -count=1 -timeout 0 ./pkg/ir ./pkg/x86 ./pkg/toolchain
echo "== races"
go test -count="${1:-20}" -timeout 0 -run 'Chatter|Channels|Crowds|Depths|HTTPS|Keys|Serve|Service|Sockets|System$|Coroutines$|Waits' ./pkg/toolchain
echo "== coroutines against Go"
go run ./bench/coroutines
if command -v clang++ >/dev/null && command -v rustc >/dev/null; then
	echo "== speed against C, C++, Rust and Go for the same processors"
	go run ./bench -cpu x86-64-v3
	echo "== and for this one"
	go run ./bench
else
	echo "clang++ and rustc are needed to compare the speed with C, C++, Rust and Go"
fi
