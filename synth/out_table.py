"""Area with the output circuit, by notes/output_rule.md. usage: out_table.py OUT_POINTS UNIT_POINTS..."""
import re,sys
A={}
for f in sys.argv[2:]:
    for l in open(f):
        m=re.search(r"SYN3 (\D+\d+) S (\d) cuts (\S+) target (\S+) recipe (\w).*delay ([\d.]+) area (\d+)",l)
        if m and float(m[6])>0: k=(m[1],m[2]); A[k]=min(A.get(k,(9e9,)),(float(m[6])*int(m[7])/1000,float(m[6]),int(m[7])))
O={}
for l in open(sys.argv[1]):
    m=re.search(r"OUTS (\S+) share (\d+) S (\d) cuts (\S+) target (\S+) recipe (\w).*delay ([\d.]+) area (\d+).*exit 0",l)
    if m: O.setdefault((m[1],m[2]),[]).append((int(m[8]),float(m[7]),m[3],m[4],m[5]+m[6]))
# input registers belong to the unit or the control: their area is taken off (one DFF_X1 = 4.522 um2)
R={}
for l in open(sys.argv[1]):
    m=re.search(r"OUTS (\S+) share (\d+) .*input register bits (\d+)",l)
    if m: R[(m[1],m[2])]=int(m[3])
for S in "32":
    base={}
    print(f"\n{S} stages | unit: ns, um2, AT | output circuit alone (1 each) | (a) one each: area, AT, x | (b) 16 share one: area, AT, x")
    for n in ("plain24","flag36","flag38","peak30","peak32","up30","up32","up36","up38"):
        if (n,S) not in A or (n,"1") not in O: print(n,"missing",(n,S) in A,(n,"1") in O); continue
        at,t,a=A[(n,S)]; r=[]
        for sh in ("1","16"):
            c=[(x[0]-4.522*R[(n,sh)],)+x[1:] for x in O[(n,sh)] if x[1]<=t]; r.append(min(c) if c else None)
        if None in r: print(n,"no output circuit is fast enough"); continue
        va=(a+r[0][0])*t/1000; vb=(a+r[1][0]/16)*t/1000
        if n=="plain24": base=dict(u=at,a=va,b=vb)
        print(f"{n:8} {t:.2f} {a} {at:.2f} ({at/base['u']:.2f}x) | {r[0][0]:.0f} um2, {r[0][2]} stages, {r[0][1]:.2f} ns | {a+r[0][0]:.0f}, {va:.2f}, {va/base['a']:.2f}x | {a+r[1][0]/16:.0f}, {vb:.2f}, {vb/base['b']:.2f}x")
