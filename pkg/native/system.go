package native

import (
	"maps"
	"path"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/macho"
)

// calling is what a profile says of the time that the system takes.
const calling = "calling the system"

// parts holds the code of the functions of std/internal/machine that are more
// than an instruction.
var parts = map[string]func(c *Compiler){}

func init() {
	parts[ir.Skill+"std/crypto/sha1.compress"] = func(c *Compiler) { c.Compress1() }
	parts[ir.Skill+"std/crypto/sha3.turn24"] = func(c *Compiler) { c.Turn24() }
	parts[ir.Skill+"std/hash/crc32.fold"] = func(c *Compiler) { c.FoldSum() }
	parts[ir.Skill+"std/crypto/sha512.compress"] = func(c *Compiler) { c.Compress512() }
	parts[ir.Skill+"std/crypto/sha256.compress"] = func(c *Compiler) { c.Compress() }
	parts[ir.Skill+"std/crypto/aes.crossBlocks"] = func(c *Compiler) { c.CrossBlocks() }
	parts[ir.Skill+"std/crypto/aes.openBlocks"] = func(c *Compiler) { c.OpenBlocks() }
	parts[ir.Skill+"std/crypto/aes.substitute"] = func(c *Compiler) { c.Substitute() }
	parts[ir.Skill+"std/internal/ghash.addUp"] = func(c *Compiler) { c.AddUp() }
	parts[ir.Skill+"std/internal/chacha20.crossFours"] = func(c *Compiler) { c.CrossFours() }
	parts[ir.Skill+"std/internal/chacha20.draw"] = func(c *Compiler) { c.Draw() }
	parts[ir.Skill+"std/math/big.addRow"] = func(c *Compiler) { c.Row(false) }
	parts[ir.Skill+"std/math/big.subRow"] = func(c *Compiler) { c.Row(true) }
}

// skilled says whether the program asks what the processor can do.
func (c *Compiler) skilled() bool {
	for _, f := range c.funcs {
		for _, b := range f.Blocks {
			if slices.ContainsFunc(b.Values, func(v *ir.Value) bool { return v.Op == ir.Seed && v.Imm == 1 }) {
				return true
			}
		}
	}
	return false
}

// asked writes what the program needs to call the system, and those functions.
func (c *Compiler) asked() {
	used := map[string]bool{}
	for _, f := range c.funcs {
		for _, b := range f.Blocks {
			for _, v := range b.Values {
				if v.Op == ir.Call && (strings.HasPrefix(v.Sym, ir.SystemCall) || strings.HasPrefix(v.Sym, ir.LibraryCall) || strings.HasPrefix(v.Sym, ir.ForeignCall) || parts[v.Sym[1:]] != nil) {
					used[v.Sym] = true
				}
			}
		}
	}
	for _, name := range slices.Sorted(maps.Keys(used)) {
		c.Label(name[1:])
		if part := own[strings.TrimPrefix(name, ir.LibraryCall)]; part != nil {
			part(c)
			c.Ret()
			continue
		}
		if call, ok := strings.CutPrefix(name, ir.ForeignCall); ok {
			c.mark(ir.Place{Fn: TheSystem})
			passes, of, _ := strings.Cut(call, " ")
			symbol, library, _ := strings.Cut(of, " ")
			args, result, _ := strings.Cut(passes, ">")
			c.Foreign(macho.Need{Library: library, Symbol: "_" + symbol}, args, result)
			c.Ret()
			c.mark(ir.Place{Fn: calling})
			continue
		}
		symbol, asks := strings.CutPrefix(name, ir.LibraryCall)
		number, calls := strings.CutPrefix(name, ir.SystemCall)
		if !asks && !calls {
			c.mark(ir.Place{Fn: path.Base(name)})
			parts[name[1:]](c)
		} else if c.mark(ir.Place{Fn: TheSystem}); asks {
			c.Ask("_" + symbol)
		} else {
			n, _ := strconv.Atoi(number)
			c.Invoke(n)
		}
		c.Ret()
		c.mark(ir.Place{Fn: calling})
	}
}
