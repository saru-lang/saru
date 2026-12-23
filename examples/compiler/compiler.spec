# Compiles arithmetic for a stack machine, and states what compiling must mean:
# running the code gives the value of the expression.

type Op = Plus | Minus | Times
type Expr = Lit(value: int) | Neg(of: Expr) | Bin(op: Op, left: Expr, right: Expr)
type Code = Push(value: int) | Negate | Apply(op: Op)

def apply(op: Op, a: int, b: int) -> int:
    match op:
        case Plus: return a + b
        case Minus: return a - b
        case Times: return a * b

def value(e: Expr) -> int:
    decreases size(e)
    match e:
        case Lit(v): return v
        case Neg(of): return -value(of)
        case Bin(op, left, right): return apply(op, value(left), value(right))

def step(stack: list[int], c: Code) -> list[int]:
    n = len(stack)
    match c:
        case Push(v): return stack + [v]
        case Negate:
            if n < 1: return stack
            return stack[:n - 1] + [-stack[n - 1]]
        case Apply(op):
            if n < 2: return stack
            return stack[:n - 2] + [apply(op, stack[n - 2], stack[n - 1])]

def run(code: list[Code], stack: list[int], n: int) -> list[int]:
    decreases n
    if n <= 0: return stack
    return step(run(code, stack, n - 1), code[n - 1])

def compile(e: Expr) -> list[Code]:
    decreases size(e)
    match e:
        case Lit(v): return [Push(v)]
        case Neg(of): return compile(of) + [Negate]
        case Bin(op, left, right): return compile(left) + compile(right) + [Apply(op)]

law compiling_keeps_the_value(e: Expr, stack: list[int]):
    check run(compile(e), stack, len(compile(e))) == stack + [value(e)]
