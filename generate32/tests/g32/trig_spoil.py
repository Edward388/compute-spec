"""Spoilt copies of the printed sin32.c or cos32.c, each changing one thing (at every place the thing is written).
usage: trig_spoil.py FILE OUTDIR"""
import os, sys
src, out = sys.argv[1:3]; t = open(src).read(); cos = "v[70] = ( ( v[63] + 1ull ) & 1ull )" in t
S = [("terms", "j < 11ull", "j < 6ull", 1),                                       # 6 Horner steps in place of 11
     ("pi", "14488038916154245684ull", "14488038916154245584ull", 2),             # pi/2 low by 100 units of 2^-63
     ("twoOverPi", "2734261102ull", "2734261103ull", 1),                          # the top 32-bit limb of 2/pi, one unit high
     ("nan", "2143289344ull", "0ull", 1),                                         # infinities and NaN answered by +0
     ("slack", "v[72] = ( v[72] + 1ull ) ;", "v[72] = v[72] ;", 1),              # the upper end without the rest of the series
     ("binade", "* 8388608ull ) + v[", "* 8388607ull ) + v[", 2)]                 # the exponent field of the answer
if cos: S.append(("which", "v[70] = ( ( v[63] + 1ull ) & 1ull )", "v[70] = ( ( v[63] + 0ull ) & 1ull )", 1))   # sin in place of cos
else: S.append(("sign", "v[4] = ( v[0] >> 31ull ) ;", "v[4] = 0ull ;", 1))    # every input read as positive
os.makedirs(out, exist_ok=True)
for n, a, b, c in S:
    assert t.count(a) == c, (n, t.count(a))
    open(os.path.join(out, n + ".c"), "w").write(t.replace(a, b)); print("spoilt:", n)
