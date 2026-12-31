"""How many of the 40 worst inputs the printed kernel answers wrongly when its bound is made smaller. Computed without a card: follows the kernel in fp64
(separate operations, the same order of additions), rounds both ends with the exact fractions of cases.py and compares with the right answer.
Reads the inputs and nothing else; every file opened is listed at the end. usage: worst_expect.py WORST_FILE > expected.txt
Lines: constant in place of 1.01 as printed, factor, number wrong, which inputs."""
import sys; sys.dont_write_bytecode = True; opened = []
sys.addaudithook(lambda e, a: opened.append(str(a[0])) if e == "open" else None)
import hashlib, os, struct
from fractions import Fraction as F
from cases import val, round_
FACTORS = ["1", "0.995", "0.98", "0.9", "0.5", "0.1", "0"]; ONE = 1.01; f64 = lambda b: struct.unpack('<d', struct.pack('<Q', b))[0]
bits = [struct.unpack('<Q', struct.pack('<d', ONE * float(f)))[0] for f in FACTORS]; assert bits[0] == 0x3ff028f5c28f5c29; wrong = [[] for _ in FACTORS]
data = open(sys.argv[1], "rb").read(); lines = data.decode().splitlines(); assert len(lines) == 40
for i, l in enumerate(lines):
    v = list(map(int, l.split())); K, ans = v[0], v[-1]; x, y = v[1:-1:2], v[2:-1:2]; s, a = [0.0] * 256, [0.0] * 256
    for k in range(K):
        if x[k] & 0x7fff: p = float(val(x[k]) * val(y[k])); s[k % 256] += p; a[k % 256] += abs(p)
    h = 128
    while h:
        for t in range(h): s[t] += s[t + h]; a[t] += a[t + h]
        h //= 2
    for b, w in zip(bits, wrong):
        g = f64(b) * float((K + 255) // 256 + 12) * 2.0 ** -53; lo, hi = round_(F(s[0] - g * a[0])), round_(F(s[0] + g * a[0]))
        if lo == hi and lo != ans: w.append(i + 1)
print("INPUTS", hashlib.sha256(data).hexdigest())
for f, b, w in zip(FACTORS, bits, wrong): print(f"EXPECT 0x{b:016x} {f} {len(w)} inputs {','.join(map(str, w)) or '-'}")
own = sorted({os.path.basename(o) for o in opened if os.path.isabs(o) and not o.startswith((sys.base_prefix, sys.prefix)) or not os.path.isabs(o)}); print("FILES OPENED BESIDE PYTHON ITSELF", " ".join(own))
