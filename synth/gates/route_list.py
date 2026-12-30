"""Points to route, by notes/routing_rule.md. usage: route_list.py POINTFILE... > list   lines: NAME_S_c_p"""
import re,sys
P={}
for f in [a for a in sys.argv[1:] if a.endswith(".txt")]:
    for l in open(f):
        m=re.search(r'SYN3 (\S+) S (\d) cuts (\S+) target (\S+) recipe (\w)\s+\|.*delay ([\d.]+) area (\d+)',l)
        if m and float(m[6])>0: P[(m[1],m[2],m[3],m[4],m[5])]=float(m[6])*int(m[7])/1000
for n in (sys.argv[1].split(",") if not sys.argv[1].endswith(".txt") else ("plain24","flag36","up32","up30","peak32")):
    for s in "32":
        Q={k:v for k,v in P.items() if k[:2]==(n,s)}; b=min(Q,key=Q.get)
        T=sorted({k[3] for k in Q if k[2]==b[2] and k[4]==b[4]},key=float); i=T.index(b[3]); lo=max(0,min(i-1,len(T)-3))
        print(n,s,"best",b[2:],f"{Q[b]:.2f}","targets",T[lo:lo+3],file=sys.stderr)
        for t in T[lo:lo+3]:
            for r in "ab":
                if (n,s,b[2],t,r) in P: print(f"{n}_S{s}_c{b[2]}_p{t}{r}")
