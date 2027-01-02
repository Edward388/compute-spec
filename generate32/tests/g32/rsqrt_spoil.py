"""Spoilt copies of the printed rsqrt32.c, each changing one place. usage: rsqrt_spoil.py FILE OUTDIR"""
import os, sys
src, out = sys.argv[1:3]; t = open(src).read()
S = [("normalize", "v[7] < 8388608ull ? 1ull", "v[7] < 4194304ull ? 1ull"),
     ("rounds", "j < 25ull", "j < 24ull"),
     ("up", "< ( 4ull * v[14] )", "< ( ( 4ull * v[14] ) + 1ull )"),
     ("exponent", "( 188ull + v[9] )", "( 189ull + v[9] )"),
     ("inf", "2143289344ull : 0ull", "2143289344ull : 1ull"),
     ("negzero", "4286578688ull", "2139095040ull")]
os.makedirs(out, exist_ok=True)
for n, a, b in S:
    assert t.count(a) == 1, n
    open(os.path.join(out, n + ".c"), "w").write(t.replace(a, b)); print("spoilt:", n)
