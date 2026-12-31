"""Breaks every rounding of this folder on purpose: in the middle always down, or always up. usage (in a copy!): break_ties.py down|up"""
import sys
up = sys.argv[1] == "up"; n = 0
def ed(f, a, b, times=1):
    global n; t = open(f).read(); assert t.count(a) == times, (f, a, t.count(a)); open(f, "w").write(t.replace(a, b)); n += times
r = "half" if up else "half & (rest != 0)"
ed("att.h", "half & ((rest != 0) | (q & 1))", r); ed("unit.h", "half & ((rest != 0) | (q & 1))", r); ed("unit.h", "(half & (rest | (top & 1)))", "half" if up else "(half & rest)")
ed("sameops.h", "(rem == 1024 && (st || (r & 1)))", "rem == 1024" if up else "(rem == 1024 && st)")
ed("sameops.h", "t.u + 0x7fffu + ((t.u >> 16) & 1u)", "t.u + 0x8000u" if up else "t.u + 0x7fffu")
ed("sameops.h", "a.f = (float)s; return", f"a.f = (float)s; { '{' } double o = 2 * s - (double)a.f; if ((double)(float)o == o && (o < 0 ? -o : o) {'>' if up else '<'} (a.f < 0 ? -(double)a.f : (double)a.f)) a.f = (float)o; { '}' } return")
print("broken places:", n)
