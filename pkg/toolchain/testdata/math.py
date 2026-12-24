# Writes math.txt, what the functions of std/math give when they are computed
# with 300 digits: uv run --with mpmath python math.py > math.txt
import math
import random
from mpmath import mp, mpf

one = {
    "exp": mp.exp, "exp2": lambda x: mpf(2) ** x, "expm1": mp.expm1, "log": mp.log, "log2": lambda x: mp.log(x, 2),
    "log10": lambda x: mp.log(x, 10), "log1p": lambda x: mp.log(1 + x), "cbrt": mp.cbrt, "sin": mp.sin, "cos": mp.cos,
    "tan": mp.tan, "asin": mp.asin, "acos": mp.acos, "atan": mp.atan, "sinh": mp.sinh, "cosh": mp.cosh, "tanh": mp.tanh,
    "asinh": mp.asinh, "acosh": mp.acosh, "atanh": mp.atanh, "gamma": mp.gamma, "logGamma": lambda x: mp.log(abs(mp.gamma(x))),
    "erf": mp.erf, "erfc": mp.erfc,
}
within = {
    "log": (0, 1e300), "log2": (0, 1e300), "log10": (0, 1e300), "log1p": (-1, 1e300), "cbrt": (0, 1e300),
    "asin": (-1, 1), "acos": (-1, 1), "acosh": (1, 1e300), "atanh": (-1, 1), "gamma": (0.1, 171), "logGamma": (2.5, 1e6),
    "exp": (-700, 709), "exp2": (-1000, 1023), "expm1": (-700, 709), "sinh": (-709, 709), "cosh": (-709, 709),
    "tanh": (-700, 700), "erf": (-26, 26), "erfc": (-26, 26),
}
two = {"pow": mp.power, "hypot": mp.hypot, "atan2": mp.atan2}

mp.dps = 300
r = random.Random(1)
inputs = [0.5, 1.0009, 0.9991, 2.0, 7.25, -0.75, 1e-9, 1e22]
inputs += [r.gauss(0, 1) for _ in range(12)] + [r.gauss(0, 60) for _ in range(12)] + [10 ** r.uniform(-300, 299) for _ in range(12)]


def put(name, x, y, value):
    if value == 0 or 1e-300 < abs(value) < 1e300:
        print(name, repr(x), repr(y), repr(float(value)))


for name, f in one.items():
    low, high = within.get(name, (-1e301, 1e301))
    mp.dps = 60 if "amma" in name or "erf" in name else 700
    for x in inputs:
        if low < x < high:
            put(name, x, 0.0, f(mpf(x)))
for name, f in two.items():
    mp.dps = 400
    for x in inputs:
        for y in r.sample(inputs, 4):
            if name != "pow" or x > 0 and abs(y * math.log(x)) < 690:
                put(name, x, y, f(mpf(x), mpf(y)))
