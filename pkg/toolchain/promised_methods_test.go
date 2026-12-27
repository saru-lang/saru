package toolchain

import "testing"

// The impl of a method takes and gives what its promise says, whether that says the
// answer or judges it.
//
// [spec: calls/what-the-promise-gives]
func TestMethodsGiveWhatTheyPromise(t *testing.T) {
	t.Parallel()
	const answers = `pub type Port(n: int):
    fn text(self) -> string:
        return f"port {self.n}"

    fn names(self) -> List[string]:
        return ["a", "b"]

    fn isCalled(self, s: string) -> bool:
        return s == "a"

    fn with(self, n: int) -> Port:
        return Port(n)

    fn of(name: string) -> Port:
        return Port(len(name.bytes))
`
	const judges = `pub type Port(n: int):
    fn text(self) -> string:
        ensure result == f"port {self.n}"
`
	files := func(spec, method string) map[string]string {
		return map[string]string{"spec.sa": spec, "a.sa": "impl Port:\n" + method}
	}
	const inBytes = `    pub impl text(self) -> bytes:
        return f"port {self.n}"
`
	refusedPackages(t, []refusedPackage{
		{"a.sa:2:9: signature: the result of Port.text is bytes, and its promise says string", files(answers, inBytes)},
		{"a.sa:2:9: signature: the result of Port.text is bytes, and its promise says string", files(judges, inBytes)},
		{"a.sa:2:9: signature: the result of Port.names is List[bytes], and its promise says List[string]", files(answers, `    pub impl names(self) -> List[bytes]:
        return ["a".clone(), "b".clone()]
`)},
		{"a.sa:2:9: signature: s of Port.isCalled is view bytes, and its promise says string", files(answers, `    pub impl isCalled(self, s: bytes) -> bool:
        return s == "a"
`)},
		{"a.sa:2:9: signature: name of Port.of is view bytes, and its promise says string", files(answers, `    pub impl of(name: bytes) -> Port:
        return Port(len(name))
`)},
		{"a.sa:2:9: unproved: cannot prove that n fits in u32 for all that the promise admits", files(answers, `    pub impl with(mut self, n: u32):
        self.n = n
`)},
	})
	r := check(t, files(answers, `    pub impl text(self) -> string:
        return f"port {self.n}"

    pub impl names(self) -> List[string]:
        return ["a", "b"]

    pub impl isCalled(self, s: string) -> bool:
        return s == "a"

    pub impl with(mut self, n: int):
        self.n = n

    pub impl of(name: string) -> Port:
        return Port(name.countBytes())
`))
	if !r.OK {
		t.Error(r.Diagnostics)
	}
}
