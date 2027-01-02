"""Spoilt copies of the printed exp32.c, each changing one thing (at every place the thing is written).
usage: exp_spoil.py FILE OUTDIR"""
import os, sys
src, out = sys.argv[1:3]; t = open(src).read()
S = [("terms", "j < 17ull", "j < 9ull", 1),                       # fewer Taylor terms than the proof needs
     ("square", ">> 31ull ) ) >> 30ull )", ">> 31ull ) ) >> 29ull )", 2),   # a wrong square
     ("exponent", "= 131010ull ;", "= 131011ull ;", 2),           # 2^-62 read as 2^-61
     ("binade", "* 8388608ull ) + v[", "* 8388607ull ) + v[", 2),  # the exponent field of the answer
     ("inf", ": 2139095040ull ) ) ) ;", ": 2139095039ull ) ) ) ;", 1),  # x >= 128 answered by the largest finite number
     ("sign", "v[4] = ( v[0] >> 31ull ) ;", "v[4] = 0ull ;", 1)]   # every input read as positive
os.makedirs(out, exist_ok=True)
for n, a, b, c in S:
    assert t.count(a) == c, (n, t.count(a))
    open(os.path.join(out, n + ".c"), "w").write(t.replace(a, b)); print("spoilt:", n)
