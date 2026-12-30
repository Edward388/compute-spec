"""A register of the source whose upper bits keep only the name of a plain wire: 'narrowed' cuts the wire that carries the register's name although all its flip-flops are still there.
usage: widen.py FIELDS s2.il s3.il s4.il ...   The names that belong together are read from s2.il (before the cut); the wire gets its full width back and is connected to them.
Nothing but names: the saved results are copies made for the comparison, and a wrong name shows up as DIFFERENT."""
import re,sys
W={a:int(b) for a,b in (l.split() for l in open(sys.argv[1]))}; w={}; par={}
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
for l in open(sys.argv[2]):
    if l.startswith("  wire "): m=re.search(r"width (\d+)",l); w[l.split()[-1]]=int(m[1]) if m else 1
    elif l.startswith("  connect "): con.append(l[10:].strip())
for c in con:
    m=re.match(r"(\{[^}]*\}|\S+(?: \[[\d:]+\])?) (.*)$",c); a,b=bits(m[1]),bits(m[2]); assert len(a)==len(b),c[:200]
    for x,y in zip(a,b):
        if x and y: par[find(x)]=find(y)
cls={}
for n,k in w.items():
    if n[0]=="\\" and k==1: cls.setdefault(find((n,0)),[]).append(n)
for f in sys.argv[3:]:
    t=open(f).read(); now={}; done=[]
    for l in t.split("\n"):
        if l.startswith("  wire "): m=re.search(r"width (\d+)",l); now[l.split()[-1]]=int(m[1]) if m else 1
    for r,W0 in W.items():
        n="\\"+r; k=now.get(n,0)
        if k==0 or k>=W0: continue
        c=[(i,[a for a in cls.get(find((n,i)),[]) if a in now and a!=n]) for i in range(k,W0)]
        c=[(i,a[0]) for i,a in c if a]
        if not c: continue
        top=c[-1][0]+1; out=[]; e=re.escape(n)
        for l in t.split("\n"):
            if l.startswith("  wire ") and l.split()[-1]==n: l=(re.sub(r"width \d+",f"width {top}",l) if "width" in l else l.replace("wire ",f"wire width {top} ",1))
            elif n in l and not l.lstrip().startswith("attribute"): l=re.sub(e+r"(?![\w.$])(?! \[)",lambda m:n+(f" [{k-1}:0]" if k>1 else " [0]"),l)
            out.append(l)
        j=max(i for i,l in enumerate(out) if l=="end"); out[j:j]=[f"  connect {n} [{i}] {a}" for i,a in c]; t="\n".join(out); done.append(f"{r}[{k}..{top-1}]")
    open(f,"w").write(t); print("WIDEN",f,len(done),"registers",done[:4])
