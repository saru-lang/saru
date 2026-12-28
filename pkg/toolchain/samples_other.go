//go:build !darwin

package toolchain

import "os"

// sendSamples has nothing to do where a program has a timer, whose signals come in time.
func sendSamples(*os.Process, *os.File, <-chan bool) {}
