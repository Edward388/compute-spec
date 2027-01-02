"""Makes spoilt copies of a printed file: each changes one place. usage: spoil.py FILE OUTDIR f32|b16"""
import sys, os
src, out, kind = sys.argv[1:4]
t = open(src).read()
common = [("fraction", "v[0] & 8388607ull", "v[0] & 8388606ull"),
          ("sign", ">> 31ull ) ;", ">> 30ull ) ;"),
          ("tie", "& 1ull ) & ( ( v[28] & 1ull )", "& 1ull ) & ( ( v[28] & 0ull )"),
          ("piece", "( v[9] >> ( 32ull -", "( v[9] >> ( 33ull -")]
own = {"f32": [("overflow", "v[30] < 2139095040ull", "v[30] < 2139095039ull"), ("negzero", "( v[30] | 2147483648ull )", "( v[30] | 0ull )"),
               ("nan", "2143289344ull", "2143289345ull"), ("place", "- 181ull ) << 23ull", "- 180ull ) << 23ull")],
       "b16": [("overflow", "v[30] < 32640ull", "v[30] < 32639ull"), ("negzero", "( v[30] | 32768ull )", "( v[30] | 0ull )"),
               ("nan", "32704ull :", "32705ull :"), ("place", "- 197ull ) << 7ull", "- 196ull ) << 7ull")]}
os.makedirs(out, exist_ok=True)
for name, a, b in common + own[kind]:
    assert a in t, (name, a)
    open(os.path.join(out, name + ".c"), "w").write(t.replace(a, b, 1))
    print("spoilt:", name)
