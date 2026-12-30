"""Give register bits in a netlist their source name back. When a wire of the source is just a bit of a register, the final clean-up may keep the name of that wire for the net.
usage: alias.py BEFORE.il FIELDS NETLIST.v > OUT.v    BEFORE.il: the saved result before the clean-up, where both names still exist and are connected. Only names are changed.
A wrong name cannot make a comparison pass: next values are tied to these names, so it would show up as DIFFERENT."""
import re,sys
W={a:int(b) for a,b in (l.split() for l in open(sys.argv[2]))}; t=open(sys.argv[3]).read(); w={}; par={}
def find(x):
    while par.get(x,x)!=x: par[x]=par.get(par[x],par[x]); x=par[x]
    return x
def bits(s):   # least significant first
    out=[]
    for m in reversed(re.findall(r"(\{|\})|(\d+)'([01xz]+)|([\\$]\S+)(?: \[(\d+)(?::(\d+))?\])?|(?<!\S)(-?\d+)(?!\S)",s)):
        if m[0]: continue
        if m[1]: out+=[None]*int(m[1]); continue
        if m[6]: out+=[None]*32; continue      # a plain number has 32 bits
        n=m[3]; hi,lo=(int(m[4]),int(m[5] or m[4])) if m[4] else (w[n]-1,0); out+=[(n,i) for i in range(lo,hi+1)]
    return out
con=[]
for l in open(sys.argv[1]):
    if l.startswith("  wire "): m=re.search(r"width (\d+)",l); w[l.split()[-1]]=int(m[1]) if m else 1
    elif l.startswith("  connect "): con.append(l[10:].strip())
for c in con:
    m=re.match(r"(\{[^}]*\}|\S+(?: \[[\d:]+\])?) (.*)$",c); a,b=bits(m[1]),bits(m[2]); assert len(a)==len(b),c[:200]
    for x,y in zip(a,b):
        if x and y: par[find(x)]=find(y)
name=lambda n,i,k: f"{n}[{i}]" if k>1 else n
src={}; dup=0
for r in W:
    for i in range(W[r]): src.setdefault(find(("\\"+r,i)),[]).append(name(r,i,W[r]))
S={name(r,i,W[r]) for r in W for i in range(W[r])}; own={}
for n,k in w.items():
    if n[0]=="\\":
        for i in range(k): own[name(n[1:],i,k)]=(n,i)
Q=[m.strip().lstrip("\\") for m in re.findall(r"\.Q\(([^)]*)\)",t)]; have=set(Q); ren={}; left=[]; taken=set(have)
for q in Q:
    if q in S: continue
    c=[s for s in src.get(find(own[q]),[]) if s not in taken] if q in own else []
    if c: ren[q]=c[0]; taken.add(c[0])
    else: left.append(q)
esc=lambda v: "\\"+v+" " if "[" in v else v
def f(m):
    n=m[1][1:-1] if m[1] else m[2]
    return esc(ren[n]) if n in ren else m[0]
sys.stdout.write(re.sub(r"(\\\S+ )|(?<![\w$.'])([A-Za-z_]\w*)\b",f,t)); print(f"ALIAS {len(ren)} register bits named after the source again, {len(left)} left {left[:5]}",file=sys.stderr)
