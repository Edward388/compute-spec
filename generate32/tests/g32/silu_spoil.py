"""Spoilt copies of the printed silu16.c, each changing one place. usage: silu_spoil.py FILE OUTDIR"""
import os, sys
src, out = sys.argv[1:3]; t = open(src).read()
S = [("horner16", "j < 17ull", "j < 16ull"),                                           # one Horner step fewer
     ("lower_plus1", "/ v[12] ) : 0ull ) + 1ull ) ) ;", "/ v[12] ) : 0ull ) ) ) ;"),   # the lower chain loses its - 1
     ("square_once_more", "v[20] < v[7]", "v[20] <= v[7]"),                           # one squaring too many
     ("tie_lower", "( v[43] < v[42] ? 1ull : 0ull ) | ( ( v[42] == v[43] ? 1ull : 0ull ) & ( ( v[36] < 64ull",
                   "( v[43] <= v[42] ? 1ull : 0ull ) | ( ( v[42] == v[43] ? 1ull : 0ull ) & ( ( v[36] < 64ull"),  # lower side: half always up
     ("tiny_sign", "+ 1ull ) - v[3] ) >> 1ull", "+ 1ull ) ) >> 1ull"),                # |x| < 2^-10: x < 0 rounded as x > 0
     ("large_neg", "( v[3] != 0ull ? 32768ull : v[0] )", "( v[3] != 0ull ? 0ull : v[0] )"),  # x <= -128 gives +0
     ("flag_value", "32705ull", "32704ull")]                                              # another flag value
os.makedirs(out, exist_ok=True)
for n, a, b in S:
    assert t.count(a) == 1, n
    open(os.path.join(out, n + ".c"), "w").write(t.replace(a, b)); print("spoilt:", n)
