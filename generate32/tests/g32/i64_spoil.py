"""Makes spoilt copies of i64to32.c, each changing one place, each in a folder of its own as i64to32.c. usage: i64_spoil.py FILE OUTDIR"""
import sys, os
src, out = sys.argv[1:3]
t = open(src).read()
cuts = [("cut_place", "( v[5] >> 40ull )", "( v[5] >> 39ull )"),
        ("half", "549755813888ull < v[10]", "549755813887ull < v[10]"),
        ("tie_even", "( v[9] & 1ull )", "1ull"),
        ("exponent", "( 189ull - v[7] )", "( 190ull - v[7] )"),
        ("sign", "( v[3] << 31ull )", "0ull"),
        ("negate", "( 0ull - v[2] )", "( ~ v[2] )"),
        ("zero", "v[4] != 0ull ? (", "1ull != 0ull ? ("),
        ("rounds_62", "j < 64ull", "j < 62ull"),
        ("rounds_63", "j < 64ull", "j < 63ull")]    # a = 1 needs 63 doublings: the same answer everywhere, expected
for name, a, b in cuts:
    assert t.count(a) == 1, (name, t.count(a))
    os.makedirs(os.path.join(out, name), exist_ok=True)
    open(os.path.join(out, name, "i64to32.c"), "w").write(t.replace(a, b, 1))
    print("spoilt:", name)
