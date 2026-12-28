package toolchain

import (
	"encoding/binary"
	"os"
	"syscall"
	"time"
	"unsafe"

	"github.com/saru-lang/saru/pkg/native"
)

// sendSamples stops a program that is made for a profile about once in each millisecond that
// it computes, so that it writes down where it is. It leaves a program that waits alone.
func sendSamples(p *os.Process, samples *os.File, over <-chan bool) {
	const each = time.Millisecond
	start := make([]byte, 8)
	for ready, used := false, time.Duration(0); ; {
		select {
		case <-over:
			return
		case <-time.After(each):
		}
		if !ready { // a signal ahead of the handler would end the program
			if _, err := samples.ReadAt(start, 8); err != nil || binary.LittleEndian.Uint64(start) == 0 {
				continue
			}
			ready = true
		}
		if now, runs := computed(p.Pid); runs && now-used > each/4 {
			used = now
			p.Signal(syscall.Signal(native.Stop))
		}
	}
}

// computed gives the processor time of a process so far, and whether it runs at the moment.
func computed(pid int) (time.Duration, bool) {
	const aboutProcess, aboutTask = 2, 4 // PROC_INFO_CALL_PIDINFO and PROC_PIDTASKINFO
	var info struct {
		virtual, resident, user, system, userOfThreads, systemOfThreads uint64
		counts                                                          [10]int32
		running, priority                                               int32
	}
	n, _, _ := syscall.Syscall6(syscall.SYS_PROC_INFO, aboutProcess, uintptr(pid), aboutTask, 0, uintptr(unsafe.Pointer(&info)), unsafe.Sizeof(info))
	// The clock of these processors makes 24 steps in a microsecond.
	return time.Duration((info.user + info.system) * 1000 / 24), n == unsafe.Sizeof(info) && info.running > 0
}
