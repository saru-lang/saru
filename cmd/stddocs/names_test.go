package main

import (
	"regexp"
	"slices"
	"strings"
	"testing"
)

const (
	operator = "an operator has the name of its method, which reads as a phrase"
	signs    = "people look for the name that the standard gives, and v.verify(...) reads as the question that it answers"
	starts   = "Python, Rust and JavaScript have this name, and everybody looks for it"
	language = "it is a type of the language, as int is"
	acts     = "it does something and says whether it did"
	keys     = "a field for a key that is held, as in e.keys.shift"
	bases    = "promises speak of what it gives, which they can only of a function while Int stands for an int"
	levels   = "promises speak of what it gives, which they can only of a function while Place stands for a list"
)

// exceptions has the names that break a rule, and why each is better than one that does not.
var exceptions = map[string]string{
	"builtin::map.Map.remove":            acts,
	"builtin::set.Set.add":               acts,
	"builtin::set.Set.remove":            acts,
	"builtin::operators.Ordered.before":  operator,
	"builtin::operators.int.before":      operator,
	"builtin::operators.bool.before":     operator,
	"builtin::operators.f64.before":      operator,
	"builtin::operators.bytes.before":    operator,
	"builtin::string.string":             language,
	"builtin::string.char":               language,
	"builtin::string.string.before":      operator,
	"builtin::string.char.before":        operator,
	"builtin::string.string.contains":    starts,
	"builtin::string.string.startsWith":  starts,
	"builtin::string.string.endsWith":    starts,
	"builtin::bytes.bytes.startsWith":    starts,
	"builtin::bytes.bytes.endsWith":      starts,
	"builtin::bytes.bytes.contains":      starts,
	"collections::sorted.Map.remove":     acts,
	"sql::driver.Connection.reset":       acts,
	"crypto::ecdsa.Kind.verify":          signs,
	"crypto::ed25519.verify":             signs,
	"crypto::mldsa.Kind.verify":          signs,
	"crypto::password.verify":            "people look for the name that other languages give, next to that of a signature",
	"crypto::rsa.PublicKey.verify":       signs,
	"crypto::rsa.PublicKey.verifyPss":    signs,
	"crypto::x509.PublicKey.verify":      signs,
	"math::big.Int.before":               operator,
	"math::big.Fraction.before":          operator,
	"math::big.Float.before":             operator,
	"time.Duration.before":               operator,
	"time.Date.before":                   operator,
	"time.Time.before":                   operator,
	"uuid.Id.before":                     operator,
	"uuid.newV5":                         "it makes an id as newV4 and newV7 do, from the space and the name",
	"path.matches":                       "a pattern matches a name, as everybody says it",
	"regex.Pattern.matches":              "an expression matches a text, as everybody says it",
	"window.Modifiers.shift":             keys,
	"window.Modifiers.control":           keys,
	"window.Modifiers.option":            keys,
	"window.Modifiers.command":           keys,
	"math::big.format":                   bases,
	"math::big.power":                    bases,
	"math::big.isLowest":                 bases,
	"encoding::json::jsontext.isAllowed": levels,
	"encoding::json::jsontext.isRoomFor": levels,
	"encoding::json::jsontext.separator": levels,
	"encoding::json::jsontext.before":    levels,
	"compress::gzip.compressNamed":       "the data is what is compressed, and the header goes with it",
	"crypto::tls.startWithTicket":        "it starts a connection as start does, and the ticket helps",
	"encoding.within":                    "it puts a step ahead of a mismatch and does nothing with the step",
	"net::http::cookie.newJarWith":       "the jar is made, and the names go into it",
	"net::http::routes.delete":           "it is named after the method DELETE, as get and post are after theirs",
	"net.Stream.readAvailable":           acts,
	"net.Connection.readAvailable":       acts,
	"net.TlsConnection.readAvailable":    acts,
	"log::syslog.formatLocal":            "a line is written, for which the facility is one value of several",
	"log::syslog.formatRemote":           "as formatLocal",
	"log::syslog.open":                   "it opens the log, and a facility does not",
	"time.sleep":                         "the program sleeps and not the length of time",
}

// unwanted has first words that another one is there for.
var unwanted = map[string]string{
	"as": "to", "of": "from", "delete": "remove", "fresh": "new", "make": "new or create", "seal": "encrypt", "unseal": "decrypt",
	"shown": "text", "given": "a verb", "padded": "pad", "placed": "a noun", "sprintf": "format",
}

var (
	small = regexp.MustCompile(`^[a-z][a-z0-9]*([A-Z][a-z0-9]*)*$`)
	large = regexp.MustCompile(`^[A-Z][a-z0-9]*([A-Z][a-z0-9]*)*$`)
	shout = regexp.MustCompile(`[A-Z]{3}`)
	taken = regexp.MustCompile(`^(?:opaque )?fn \w+(?:\[[^(]*\])?\((?:mut )?\w+: (\w+)`)
)

// The public names of the library follow the rules in std/README.md as far as a program
// can tell.
func TestNames(t *testing.T) {
	t.Parallel()
	all, needed := library(t), map[string]bool{}
	for _, n := range names(all) {
		if n.Kind == aLaw {
			continue
		}
		full, last := n.Module+"."+n.Name, n.Name[strings.LastIndexByte(n.Name, '.')+1:]
		wrong := func(form string, args ...any) {
			if needed[full] = true; exceptions[full] == "" {
				t.Errorf("%s "+form, append([]any{full}, args...)...)
			}
		}
		form := small
		if n.Kind == aType || n.Kind == anInterf || n.Kind == aCase {
			form = large
		}
		if !form.MatchString(last) || shout.MatchString(last) {
			wrong("is not written as the names of a %s are", n.Kind)
		}
		if n.Gives == "bool" && n.Kind != aCase && !slices.Contains([]string{"is", "has", "can", "are"}, n.Word) {
			wrong("gives a bool, so it begins with is, has, can or are")
		}
		if by := unwanted[n.Word]; by != "" && (n.Kind == aFunction || n.Kind == aMethod) {
			wrong("begins with a word that is not used; there is %s", by)
		}
		if m := taken.FindStringSubmatch(n.Sig); n.Kind == aFunction && m != nil && find(t, n.Module).declares(m[1]) {
			wrong("takes a %s of its module, so it is a method of that", m[1])
		}
	}
	for n := range exceptions {
		if !needed[n] {
			t.Errorf("%s is no exception, or there is no such name", n)
		}
	}
}

func (m *Module) declares(name string) bool {
	return slices.ContainsFunc(m.Items, func(i *Item) bool { return i.Kind == aType && i.Name == name })
}

func TestListForTheReleaseNotes(t *testing.T) {
	t.Parallel()
	got := changed("0.4.0")
	for _, want := range []string{"### Modules\n\n| Before | Now |", "| `std::math::cmplx` | `std::math::complex` |", "\n\n### `std::archive::tar`\n", "| `headAt` | `decodeHeader` |", "| `std::net::http::cgi` | gone |"} {
		if !strings.Contains(got, want) {
			t.Errorf("the list has no %q", want)
		}
	}
	if changed("0.0.0") != "" {
		t.Error("a release without changes has a list")
	}
}
