package ir

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// What only some processors have instructions for. Each is a bit of the word
// that a Seed with Imm 1 gives.
const (
	SkillSHA256 = 1 << iota
	SkillAES    // with the products that GCM needs
	SkillSHA1
	SkillSHA512
	SkillSHA3
)

// Skill is ahead of the names of the parts of the runtime that use these.
const Skill = inner + "skills."

// Skilled lists functions of the standard library that such instructions do
// many times faster. They change lists that they are lent, and those that need
// nothing special may give a word. What they do is
// proved, and the parts of the runtime do the same. Those with 0 need nothing
// that the processors do not all have.
var Skilled = map[string]int64{
	"std/crypto/sha1.compress":   SkillSHA1,
	"std/crypto/sha256.compress": SkillSHA256,
	"std/crypto/sha512.compress": SkillSHA512,
	"std/crypto/sha3.turn24":     SkillSHA3,
	"std/hash/crc32.fold":        SkillAES,
	"std/crypto/aes.crossBlocks": SkillAES,
	"std/crypto/aes.openBlocks":  SkillAES,
	"std/crypto/aes.substitute":  SkillAES,
	"std/internal/ghash.addUp":   SkillAES,

	"std/internal/chacha20.crossFours": 0,
	"std/internal/chacha20.draw":       0,
	"std/math/big.addRow":              0,
	"std/math/big.subRow":              0,
}

// skill calls the part of the runtime that does the work of f, or f itself on a
// processor without the instructions, and says whether there is such a part.
func (l *lowering) skill(f *core.Fn, in [][]*Value) (result []*Value, ok bool) {
	name := f.Module + "." + f.Name[strings.LastIndexByte(f.Name, '.')+1:]
	bit, ok := Skilled[name]
	if !ok || l.trial.Bare {
		return nil, false
	}
	quick := func() {
		call := l.emit(Call, 0, slices.Concat(in...)...)
		call.Sym = "." + Skill + name
		l.wrote(f, call)
		if l.words(f.Result) == 1 {
			result = []*Value{call}
		}
	}
	if bit == 0 || l.target == core.MacOS {
		quick() // all of the machines of that system can
		return result, true
	}
	yes, no, end := l.block(), l.block(), l.block()
	l.branch(l.op(And, l.emit(Seed, 1), l.num(bit)), yes, no)
	l.begin(yes)
	quick()
	l.jump(end)
	l.begin(no)
	l.invoke(f, in)
	l.jump(end)
	l.begin(end)
	return nil, true
}
