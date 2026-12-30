"""Applies notes/main_design_rule.md. usage: choose.py SYNTH_POINTS RATES [OUT.pdf]     Process Nangate45, typical corner, estimates after placement; all figures per clock step."""
import re,sys,math
from same_table import load
P={}
for l in open(sys.argv[1]):
    m=re.search(r"SYN3 (plain|flag|loss)(\d+) S (\d) cuts (\S+) (?:period|target) ([\d.]+)(?: recipe (\w))?.*?delay ([\d.]+) area (\d+)",l)
    if m: P.setdefault((m[1],int(m[2]),int(m[3])),set()).add((float(m[7]),int(m[8]),m[4],m[5],m[6] or 'a'))
T,ms=load(sys.argv[2]); ms=[m for m in ms if m[0]==8]
def rate(k,w):
    for q in T:
        s=q.split()
        if s[1]==str(w) and (q.endswith("one flag") if k=="flag" else "circuit 8b" in q) and all(m in T[q] for m in ms): return max(T[q][m][0] for m in ms)
def best(S): return min(S,key=lambda p:p[0]*p[1])
def edge(k,w,s,c):
    if s==1: return ""
    A=sorted({float(p[2].split(',')[0]) for p in P[k,w,s]}); B=sorted({float(p[2].split(',')[-1]) for p in P[k,w,s]}); a,b=float(c.split(',')[0]),float(c.split(',')[-1])
    return " ON THE EDGE" if a in(A[0],A[-1]) or (s==3 and b in(B[0],B[-1])) else ""
R={}
print("stages design points | shortest time ns, area there | smallest area x time: time ns, area um2, product, x ordinary (area, time, product), cuts | not sure % (worst of 4 runs)")
for s in (1,2,3):
    if ("plain",24,s) not in P: continue
    b=best(P["plain",24,s])
    for k,w,_ in sorted(x for x in P if x[2]==s):
        S=P[k,w,s]; q=best(S); f=min(S); r=rate(k,w) if k!="plain" else None; R[k,w,s]=(q[0]*q[1],r,q)
        print(f"{s} {k}{w} {len(S)} | {f[0]:.2f} {f[1]} | {q[0]:.2f} {q[1]} {q[0]*q[1]/1000:.1f} ({q[1]/b[1]:.2f} {q[0]/b[0]:.2f} {q[0]*q[1]/b[0]/b[1]:.2f}) {q[2]}{edge(k,w,s,q[2])} | {r}")
def line(k,s):
    return sorted((math.log(v[1]),v[0]) for (a,w,t),v in R.items() if a==k and t==s and v[1])
def at(L,x):
    x=min(max(x,L[0][0]),L[-1][0])
    for (x0,y0),(x1,y1) in zip(L,L[1:]):
        if x0<=x<=x1: return y0+(y1-y0)*(x-x0)/(x1-x0)
out=[]
for s in (1,2,3):
    F,L=line("flag",s),line("loss",s)
    if len(F)<2 or len(L)<2: continue
    a,b=max(F[0][0],L[0][0]),min(F[-1][0],L[-1][0]); xs=[a+(b-a)*i/200 for i in range(201)]; q=[at(L,x)/at(F,x) for x in xs]
    m=sum(q)/len(q); print(f"stages {s}: bounds / flag, area x time at the same rate, rates {math.exp(a):.4f}..{math.exp(b):.3f} %: mean {m:.3f}, range {min(q):.3f}..{max(q):.3f}{'' if s>1 else '   (not used by the rule)'}")
    if s>1: out.append(m)
if len(out)==2: print("RULE:",*[("tie" if abs(m-1)<=.05 else "flag wins" if m>1 else "bounds win")+f" with {s} stages" for s,m in zip((2,3),out)],sep="  ")
