# Text as lists of bytes: decimal numbers and joining.

def digits(n: int) -> bytes:
    decreases n
    if n < 10: return ['0' + n]
    return digits(n // 10) + ['0' + n % 10]

def int_text(n: int) -> bytes:
    if n < 0: return "-" + digits(-n)
    return digits(n)

def is_digit(c: int) -> bool:
    return '0' <= c <= '9'
