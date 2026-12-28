package frontend

import (
	"maps"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/std"
)

// Some types every module knows without a use line, and the compiler makes their values.
// Each has a module in std/builtin that says what it can do, in a spec.sa and in nothing
// else. Those that Saru can declare are declared there, and of the others only saru doc and
// the tests read it: what their methods do is in this package, in pkg/ir and in the
// scheduler. TestMethodsOfTheCompiler holds the two together.

// compiled has the modules of those types.
var compiled = map[string]string{
	optionType:    "std/builtin/option",
	resultType:    "std/builtin/result",
	core.Void:     "std/builtin/result",
	sharedType:    "std/builtin/shared",
	atomicType:    "std/builtin/atomic",
	channelType:   channelPath,
	senderType:    channelPath,
	receiverType:  channelPath,
	coroutineType: "std/builtin/coroutine",
}

const channelPath = "std/builtin/channel"

// compiledAt gives the type that a module of these is named after, or "".
func compiledAt(path string) string {
	for word, at := range compiled {
		if at == path && at == "std/builtin/"+strings.ToLower(word) {
			return word
		}
	}
	return ""
}

// ofCompiler says that a module declares some of these types.
func (m *module) ofCompiler() bool { return m.language || m.form || compiledAt(m.home()) != "" }

// language is the module with those types that Saru can declare, and with those that stand
// for several values.
func language() *module {
	files := map[string]string{}
	for _, path := range compiled {
		maps.Copy(files, std.Module(path))
	}
	m := &module{path: "std/language", prefix: "language", language: true}
	m.read(files)
	makes := func(d *typeDecl) bool {
		return !d.Struct || d.Name == sharedType
	}
	m.logic = slices.DeleteFunc(m.logic, func(d *typeDecl) bool { return !makes(d) })
	m.machine = slices.DeleteFunc(m.machine, func(d *typeDecl) bool { return !makes(d) })
	m.contracts = nil
	clear(m.uses)
	m.several()
	m.join()
	return m
}

// Compiled says that a module is one of theirs, so that its methods have no impl.
func Compiled(path string) bool { return compiledAt(path) != "" }

// endsSelf are the methods after which their value is gone.
var endsSelf = map[string]bool{closes: true, waits: true, results: true}

var handedOver = regexp.MustCompile(`\w+: T\b`)

// AsCode writes the head of a method of these types as its impl would have it, which says
// what moves into it.
func AsCode(method, head string) string {
	if endsSelf[method] {
		head = strings.Replace(head, "(self", "(move self", 1)
	}
	return handedOver.ReplaceAllString(head, "move $0")
}
