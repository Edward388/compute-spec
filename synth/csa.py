"""Fix the structure of the two long sums in a printed step circuit: rows of full adders (x+(s+c) becomes s'+c') and one ordinary adder at the end.
usage: csa.py IN.v K > OUT.v      K rows replaced in every sum, 0 = nothing changed (then the text is the same), 'all' = as many as there are.
Neighbours K and K+1 differ by one identity per sum, so they are easy to compare; the comparison is made by a tool, this script is not trusted."""
import re,sys
L=open(sys.argv[1]).read().split("\n"); K=sys.argv[2]
P=re.compile(r"  wire \[(\d+):0\] (\w+) = (\w+) \+ (.+);"); A={}
for i,l in enumerate(L):
    m=P.fullmatch(l)
    if m: A[m[2]]=(i,int(m[1])+1,m[3],m[4])
W=max(w for _,w,_,_ in A.values()); A={n:v for n,v in A.items() if v[1]==W}
starts=[n for n,v in A.items() if v[3]==f"{W}'d0"]; assert len(starts)==2,starts
nxt={v[3]:n for n,v in A.items() if v[3] in A}
for st in starts:
    ch=[st]
    while ch[-1] in nxt: ch.append(nxt[ch[-1]])
    for a in ch[:-1]: assert sum(len(re.findall(rf"\b{a}\b",l)) for l in L if l)==2,a      # every partial sum is used once
    k=len(ch)-2 if K=="all" else int(K); assert 0<=k<=len(ch)-2
    if k==0: continue
    s,c=A[ch[0]][2],A[ch[1]][2]; L[A[ch[0]][0]]=None; L[A[ch[1]][0]]=None
    for j in range(k):
        i,_,x,_=A[ch[j+2]]; q=ch[j+2]
        t=[f"  wire [{W-1}:0] {q}xs = {s} ^ {c} ^ {x};",f"  wire [{W-1}:0] {q}xm = ({s} & {c}) | ({s} & {x}) | ({c} & {x});",f"  wire [{W-1}:0] {q}xc = {q}xm << 32'd1;"]
        s,c=q+"xs",q+"xc"
        if j==k-1: t.append(f"  wire [{W-1}:0] {q} = {s} + {c};")
        L[i]="\n".join(t)
    # operands of the first two adders are defined before their old lines, so nothing is used before it is written
print("\n".join(l for l in L if l is not None))
