"""Adds the parts of noh3.sbatch up and applies the committed rule (notes/output_rule.md, noH_rule.md). usage: orders.py PARTS POINTFILE..."""
import re,sys,json
from collections import defaultdict as D
O=("model","last","cancel","pair"); R=D(lambda:[0]*5); P=D(lambda:D(int)); Ls=D(lambda:[0,0,0]); seen=set()
for l in open(sys.argv[1]):
    if l.startswith("FAILED"): print(l.strip()); continue
    if l in seen: continue
    seen.add(l); t=l.split()
    if t[0]=="PART":
        m=re.match(r"PART (\w+) (\S+) seed (\d) line (\d) (\w+) w (\d+) outputs (\d+) undecided (\d+) wrong (\d+) outside (\d+) flag (\d+) passes (\{.*\}) recomputed_wrong (\d+)",l); k=(m[1],m[2][-4:],m[3],m[5],int(m[6])); v=R[k]
        for i,x in enumerate((7,8,9,10,13)): v[i]+=int(m[x])
        for a,b in json.loads(m[12]).items(): P[k][int(a)]+=int(b)
    else:
        m=re.match(r"LEN (\w+) (\S+) seed (\d) line (\d) (\w+) w (\d+) length (\d+) outputs (\d+) undecided (\d+) wrong (\d+)",l); v=Ls[(m[1],m[5],int(m[6]),int(m[7]))]
        for i,x in enumerate((8,9,10)): v[i]+=int(m[x])
A={}
for f in sys.argv[2:]:
    for l in open(f):
        m=re.search(r"SYN3 (\D+)(\d+) S (\d) cuts (\S+) target (\S+) recipe (\w)\s+\|.*delay ([\d.]+) area (\d+)",l)
        if m and float(m[7])>0: k=(m[1],int(m[2]),m[3]); A[k]=min(A.get(k,(9e9,)),(float(m[7])*int(m[8])/1000,m[7],m[8],m[4],m[5],m[6]))
print("rows with the full 42,552 outputs:",sum(v[0]==42552 for v in R.values()),"of",len(R),"| wrong",sum(v[2] for v in R.values()),"| exact sum outside the bound",sum(v[3] for v in R.values()),"| recomputed wrong",sum(v[4] for v in R.values()))
print("not ended (99):",sum(p.get(99,0) for p in P.values()),"| most passes",max(max(p) for p in P.values() if p))
W=D(dict)
print("\nworst of 4 runs, % undecided, by order; mean passes (worst run); most passes")
for n in ("flag","up","peak"):
    for w in (30,32,34,36,38,40):
        s=f"{n:5}{w} |"
        for o in O:
            K=[k for k in R if k[0]==o and k[3]==n and k[4]==w and R[k][0]==42552]
            if len(K)<4: s+=f" {o} incomplete({len(K)}) |"; continue
            r=max(R[k][1]/R[k][0] for k in K); ps=[sum(a*b for a,b in P[k].items())/sum(P[k].values()) for k in K if P[k]]; W[(n,w)][o]=(r,max(ps) if ps else (2.13 if n=="flag" else 0)); s+=f" {o} {100*r:.4f} ({W[(n,w)][o][1]:.2f}, {max([max(P[k]) for k in K if P[k]] or [0])}) |"
        print(s)
print("\ntotal cost, 3 and 2 stages: AT, with worst of the four orders, with model order only")
for S in "32":
    for n in ("flag","up","peak"):
        for w in (30,32,34,36,38,40):
            if (n,w,S) in A and len(W[(n,w)])==4:
                a=A[(n,w,S)]; q=max(W[(n,w)].values()); ps=max(v[1] for v in W[(n,w)].values()); m=W[(n,w)]["model"]
                print(S,n,w,f"AT {a[0]:.2f} (best at {a[3]} {a[4]} {a[5]}) | worst {100*q[0]:.3f} % x {ps:.2f}: {a[0]*(1+q[0]*ps):.2f} | model {a[0]*(1+m[0]*m[1]):.2f}")
print("\nby length, pair order, all runs together")
for n,w in (("up",32),("up",36),("flag",36),("flag",38)): print(n,w," ".join(f"{L}: {100*v[1]/v[0]:.2f} % of {v[0]}" for (o,a,b,L),v in sorted(Ls.items()) if (o,a,b)==("pair",n,w)))
