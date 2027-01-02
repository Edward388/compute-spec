"""Makes spoilt copies of mean32.c: each changes one place. usage: spoil.py FILE OUTDIR"""
import sys, os
src, out = sys.argv[1:3]
t = open(src).read()
cuts = [("sumplace", "+ 724ull ) << 52ull", "+ 725ull ) << 52ull"),
        ("window", "( v[19] << ( 31ull - v[25] ) )", "( v[19] << ( 30ull - v[25] ) )"),
        ("third_digit", "v[33] = ( v[17] != 0ull ? v[34] : v[33] ) ;", "v[33] = ( v[17] != 0ull ? 0ull : v[33] ) ;"),
        ("sticky_sum", "v[20] = ( v[20] | ( v[33] &", "v[20] = ( 0ull | ( v[33] &"),
        ("divide_more", "( ( v[41] << 32ull ) / v[36] )", "( ( v[41] << 31ull ) / v[36] )"),
        ("sticky_quot", "( 0ull < v[45] ? 1ull : 0ull )", "( 0ull < 0ull ? 1ull : 0ull )"),   # no sticky bit for the quotient
        ("nan_flag", "( ( v[10] | ( v[11] & v[12] ) )", "( ( v[10] | ( v[11] & 0ull ) )"),
        ("subnormal", "v[48] < 896ull", "v[48] < 895ull"),
        ("fp32_place", "- 925ull ) << 23ull", "- 924ull ) << 23ull"),
        ("sign", "( v[15] & 2147483648ull )", "( v[15] & 0ull )"),
        ("nan", "? 2143289344ull : ( ( v[10]", "? 2143289345ull : ( ( v[10]"),
        ("count", "v[36] = ( v[36] + 1ull ) ;", "v[36] = ( v[36] + 2ull ) ;")]
os.makedirs(out, exist_ok=True)
for name, a, b in cuts:
    assert t.count(a) == 1, (name, t.count(a))
    open(os.path.join(out, name + ".c"), "w").write(t.replace(a, b, 1))
    print("spoilt:", name)
