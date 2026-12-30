"""The output circuit (KC/Out.lean) against exact integer arithmetic. usage: out_test.py EMIT KIND w ew kb q x cb J off W0 all|COUNT [broken]
all: every input; COUNT: random inputs, a third of them next to a rounding boundary. Prints compared / expected / mismatches, and how many decided answers are wrong (must be 0),
and how many outputs are 'not sure' although both ends of the exact interval round to the same number (allowed)."""
import sys,random,subprocess,itertools,os
em,K,w,ew,kb,q,x,cb,J,off,mode=sys.argv[1],sys.argv[2],*map(int,sys.argv[3:11]),sys.argv[11]; BR=len(sys.argv)>12; random.seed(5)
ins=[(a,int(b)) for a,b in (l.split() for l in subprocess.run([em,"outins",K,str(w),str(ew),str(kb)],capture_output=True,text=True,check=True).stdout.splitlines())]; B=sum(b for _,b in ins); W=w if K=="plain" else w+1
sg=off-2**(ew+2) if off>=2**(ew+1) else off    # exponent field = e + sg - moved
def gen(n):
    for i in range(n):
        d={a:random.getrandbits(b) for a,b in ins}
        if K!="plain" and random.random()<.3: d["rf"]=1
        if random.random()<.8 and ew==10: d["re"]=random.randint(120,175) if K in("ups","upx") and random.random()<.7 else random.randint(150,420)     # normal range of results
        d["rm"]>>=random.choice([0,0,0,1,2,5,w//2,w-3])
        if i%3==0:                          # near a boundary between two q-bit numbers
            n_=random.randint(q+1,w); t=(random.getrandbits(q-1)|1<<(q-1))*2+1; d["rm"]=max(0,min(2**w-1,(t<<(n_-q-1))+random.randint(-40,40)))
        if "K" in d: d["K"]>>=random.randint(0,kb-1)
        if "rk" in d and random.random()<.8: d["rk"]=max(0,min(2**ew-1,d["re"]+random.randint(-3,w//2)))
        if "be" in d and random.random()<.8: d["be"]=max(0,min(2**ew-1,d["re"]+random.randint(-12,w-6)))
        yield d
def full():
    for t in itertools.product(*[range(2**b) for _,b in ins]): yield dict(zip([a for a,_ in ins],t))
def rnd(m,e2):   # m * 2^e2 (units: value 2^k has exponent field k+BIAS) -> packed (exponent, fraction), half to even; m>0 ; None below the normal range
    n=m.bit_length()
    if K in("ups","upx") and e2+n-1<1: return sub(m,e2)
    if n>q: s=n-q; a=m>>s; r=m&((1<<s)-1); h=1<<(s-1); a+=(r>h or (r==h and a&1)); f=e2+n-1
    else: a=m<<(q-n); f=e2+n-1
    if a==1<<q: a>>=1; f+=1
    if f<1 and K in("ups","upx"): return sub(m,e2)
    return None if f<1 else ((2**x-1,0) if f>2**x-2 else (f,a-(1<<(q-1))))
def sub(m,e2):   # below the normal range: on the fixed grid whose step is the last place of field 1, exact fractions
    from fractions import Fraction
    v=Fraction(m)*Fraction(2)**(e2-1+(q-1)); a=round(v); assert a<=1<<(q-1); return (1,0) if a==1<<(q-1) else (0,a)      # round: half to even
def want(d):
    e2=d["re"]+sg-(W-1); m=d["rm"]; s=d["rs"]                # leading bit at place n-1 has field e2+n-1 ; moved = W-n
    if K=="plain": r=(0,0) if m==0 else (rnd(m,e2) or (0,0)); return s,r,None,None
    f=d["rf"]; big=0
    if d.get("rp"): return s,None,1,None      # an infinity or NaN came in: always "not sure"
    if not f: er=0
    elif K in("up","ups","upx"): er=d["K"]
    elif K=="peak": sh=max(d["rk"],d["re"])-d["re"]; er=d["K"]<<sh; big=sh>=w or er>=2**W
    else:
        sh=d["be"]-d["re"]; er=(d["bm"]<<(sh+8)>>8)+1 if sh+8>=0 else 1; big=sh+8>=w+8 or er-1>=2**W; tr=d["bm"]*2**(sh) if sh>=0 else d["bm"]/2**(-sh)
        assert er>=tr
    if big: return s,None,1,None
    if m==0 and er==0: return s,(0,0),0,None
    if K in("ups","upx") and d["re"]+sg<1: return s,None,1,None      # register below the normal range: always "not sure"
    lo,hi=m-er,m+er; assert hi<2**W or er>=2**w-1 or 1
    if lo<=0: return s,None,1,None
    a,b=rnd(lo,e2),rnd(hi,e2); return s,b,int(a!=b or a is None or b is None),lo.bit_length()!=hi.bit_length()
import collections; C=collections.Counter(); it=full() if mode=="all" else gen(int(mode)); exp=2**B if mode=="all" else int(mode)
def flush(D):
    L=[]
    for d in D:
        v=0
        for a,b in ins: v=v<<b|d[a]
        L.append(f"{v:x}")
    P=subprocess.run([em,"outlines",K]+[str(v) for v in (w,ew,kb,q,x,cb,J,off)],input="\n".join(L)+"\n",capture_output=True,text=True,check=True).stdout.split(); assert len(P)==len(D)
    for i,(d,p) in enumerate(zip(D,P)):
        p=int(p,16); C["n"]+=1
        if BR and i%97==0: p^=1<<(q-1+(K!="plain"))    # one output bit flipped on purpose
        ns=0
        if K!="plain": ns=p&1; p>>=1
        fr=p&(2**(q-1)-1); ex=p>>(q-1)&(2**x-1); s=p>>(q-1+x); ws,r,u,bin_=want(d)
        C["decided"]+=1-ns
        if not ns and (u==1 or (ex,fr)!=r or s!=ws): C["WRONG"]+=1; C["first"]==0 and print("wrong:",d,(s,ex,fr),want(d)); C["first"]=1
        if ns and u==0: k="careful" if bin_ else "inf" if r and r[0]==2**x-1 else "MISS"; C[k]+=1; C["m1"]==0 and k=="MISS" and print("miss:",d,(s,ex,fr),want(d)); C["m1"]+=k=="MISS"
D=[]
for d in it:
    if d["rm"]+(d.get("K",0) if d.get("rf") and K in("up","ups","upx") else 0)>=2**W: C["skip"]+=1
    D.append(d)
    if len(D)==200000: flush(D); D=[]
if D: flush(D)
ok=C["n"]==exp and C["WRONG"]==0 and C["MISS"]==0
print(f"OUT {K} w={w} q={q} {'BROKEN ' if BR else ''}{mode} | compared {C['n']} / expected {exp} | decided {C['decided']}, wrong {C['WRONG']} | not sure without need: {C['careful']} across a power of two, {C['inf']} too large for the format, {C['MISS']} elsewhere | {'PASS' if ok else 'FAIL'}")
