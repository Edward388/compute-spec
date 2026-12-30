"""Every register bit of the Verilog, accounted for in the gates. Two steps around ABC; a reason is only a guess until ABC has checked it.
 regs.py plan GOLD.aig GATE.aig FIELDS OUT.v     guess a reason for each bit that has no register in the gates and write a circuit whose outputs are all 0 iff every guess is right and every
   next value and output is the same:  constant (its next value is always 0 or 1), copy (its next value is always that of another bit, which is kept), unused (nothing that is kept reads it).
 GOLD.aig: Verilog with registers cut (ports NAME.q in, NAME.d out, bit by bit). GATE.aig: the gates cut the same way. FIELDS: 'name width' of every register in the source.
Two kept bits that always hold the same value are twins: they share one present value, and that their next values are equal is checked.
Unused bits stay free inputs of the Verilog side: if anything kept depended on them, the outputs could not agree. Constants and copies are assumed for the present state and shown for the next one
(induction over clock steps; it starts after the pipeline has been filled once)."""
import sys,re,random,os
def aig(p):
    b=open(p,"rb").read(); h,r=b.split(b"\n",1); _,M,I,L,O,A=h.split(); M,I,L,O,A=map(int,(M,I,L,O,A)); assert L==0,"registers left"
    outs=[]
    for _ in range(O): l,r=r.split(b"\n",1); outs.append(int(l))
    k=0; ands=[]
    def num():
        nonlocal k; x=s=0
        while True:
            c=r[k]; k+=1; x|=(c&127)<<s; s+=7
            if c<128: return x
    for i in range(A): l=2*(I+i+1); d0=num(); d1=num(); ands.append((l-d0,l-d0-d1))
    ni={};no={}
    for l in r[k:].split(b"\n"):
        m=re.match(rb"([io])(\d+) (.*)",l)
        if m: (ni if m[1]==b"i" else no)[int(m[2])]=m[3].decode()
        elif l[:1]==b"c": break
    assert len(ni)==I and len(no)==O; return I,ni,outs,no,ands
I,ni,outs,no,ands=aig(sys.argv[2]); B=4096; rnd=random.Random(7); full=(1<<B)-1
name=lambda s: s[1:] if s.startswith("\\") else s
def names(p):   # all port names of the gate side, from the file itself; the number of names must be the number in its header
    b=open(p,"rb").read(); h=[int(v) for v in b.split(b"\n",1)[0].split()[1:6]]; s=b[re.search(rb"i0 \S+\n(i1|o0) ",b).start():]
    q=[(m[1].decode(),name(m[3].decode())) for m in re.finditer(rb"(?m)^([io])(\d+) (\S+)$",s)]; i={n for k,n in q if k=="i"}; o={n for k,n in q if k=="o"}
    assert len(i)==h[1] and len(o)==h[3] and h[2]==0,("names",len(i),len(o),"header",h); return i,o
gi,go=names(sys.argv[3])
want={(f"{n}[{i}]" if int(w)>1 else n) for n,w in (l.split() for l in open(sys.argv[4])) for i in range(int(w))}
Q={name(n)[:-2] for n in ni.values() if n.endswith(".q")}; D={name(n)[:-2] for n in no.values() if n.endswith(".d")}
gq={n[:-2] for n in gi if n.endswith(".q")}; gd={n[:-2] for n in go if n.endswith(".d")}
if os.environ.get("GOLDSELF"): # one step of a chain: the registers to account for are those the previous result still has; what vanished before was accounted for in the step where it vanished
    assert Q==D and Q<=want,("not in the source or only one side cut",sorted((Q^D)|(Q-want))[:5]); want=set(Q)
err=[]
if Q!=want or D!=want: err.append(f"Verilog side: {len(want-Q)} register bits without a cut, {len(Q-want)} unknown: {sorted(want^Q)[:5]}")
if gq-want or gd-want: err.append(f"gates have register bits the Verilog does not: {sorted((gq|gd)-want)[:5]}")
if gd!=gq: err.append("gate register with only one side cut")
gone=sorted(want-gq)
def sim(fix):
    v=[0]*(2*(I+len(ands)+1)); v[1]=full
    for i in range(I):
        n=name(ni[i]); x=rnd.getrandbits(B)
        if n.endswith(".q") and n[:-2] in fix: x=fix[n[:-2]]
        val[n]=x; v[2*i+2]=x; v[2*i+3]=x^full
    k=2*(I+1)
    for a,b in ands: x=v[a]&v[b]; v[k]=x; v[k+1]=x^full; k+=2
    return {name(no[j])[:-2]:v[outs[j]] for j in range(len(outs)) if no[j].endswith(".d")}
import os
NOT=set(open(sys.argv[6]).read().split()) if len(sys.argv)>6 and os.path.exists(sys.argv[6]) else set()   # guesses 'always equal' that the tool has refuted: never guessed again
tw={}
why={}; val={}
for turn in range(12):   # constants and copies feed later stages: repeat until nothing new appears
    fix={}
    for b,(k,x) in why.items():
        if k=="constant": fix[b]=full*x
    val={}; pre={b:rnd.getrandbits(B) for b in want}
    for b,(k,x) in why.items():
        if k in("copy","twin"): pre[b]=pre[x]
        if k=="constant": pre[b]=full*x
    d=sim(pre); sig={}
    for b in sorted(gq): sig.setdefault(d.get(b),b)
    new=dict(why)
    for b in sorted(gq):   # two registers that always get the same next value: the tool may use either one for both, so they share one present value here; that their next values agree is checked below
        a=sig[d[b]]
        if a!=b and b not in NOT and b not in why and a not in why and d[b] not in (0,full): new[b]=("twin",a)
    for b in gone:
        x=d.get(b)
        if b in why: continue
        if x in(0,full): new[b]=("constant",int(x==full))
        elif x in sig: new[b]=("copy",sig[x])
    if new==why: break
    why=new
for b in list(why):   # a partner that has a partner itself: follow to the end
    k,x=why[b]; seen={b}
    while k in("copy","twin") and x in why and why[x][0]!="unused" and x not in seen:
        seen.add(x); k2,x2=why[x]
        if k2=="constant": k,x="constant",x2; break
        x=x2
    assert not(k in("copy","twin") and x in seen),("circle",b)
    why[b]=(k if k=="constant" else why[b][0],x)
for b in gone: why.setdefault(b,("unused",None))
cnt={k:sum(1 for x in why.values() if x[0]==k) for k in("constant","copy","twin","unused")}
other_i=sorted({name(n) for n in ni.values() if not n.endswith(".q")}|{n for n in gi if not n.endswith(".q")}); other_o=sorted({name(n) for n in no.values() if not n.endswith(".d")}); go2={n for n in go if not n.endswith(".d")}
other_o=[n for n in other_o if not(n.endswith(".c") and n[:-2] in want and n[:-2] not in gq)]   # the clock pin of a register that vanished (constant, copy or unused; its reason is checked below)
if set(other_o)!=go2: err.append(f"outputs differ: {sorted(set(other_o)^go2)[:5]}")
gin={name(n) for n in ni.values()}; lone={n for n in gin if not n.endswith(".q")}^{n for n in gi if not n.endswith(".q")}
if lone: err.append(f"inputs without a partner: {len(lone)} {sorted(lone)[:5]}")
esc=lambda n:"\\"+n+" "
src=lambda b: f"1'b{why[b][1]}" if b in why and why[b][0]=="constant" else esc((why[b][1] if b in why and why[b][0] in("copy","twin") else b)+".q")
free=[b for b in sorted(want) if b not in why or why[b][0]=="unused"]
ins=other_i+[b+".q" for b in free]; chk=[]; w=[]; pg=[];ph=[]
for n in other_i:
    if n in gin: pg.append(f".{esc(n)}({esc(n)})")
    if n in gi: ph.append(f".{esc(n)}({esc(n)})")
for b in sorted(want): pg.append(f".{esc(b+'.q')}({src(b)})")
for b in sorted(gq): ph.append(f".{esc(b+'.q')}({src(b)})")
k=0
def wire():
    global k; k+=1; w.append(f"w{k}"); return f"w{k}"
g={};h={}
for n in other_o: g[n]=wire();h[n]=wire();chk.append(f"{g[n]} ^ {h[n]}")
for b in sorted(want):
    g[b+".d"]=wire()
    if b in gq: h[b+".d"]=wire()
for b in sorted(want):
    x=g[b+".d"]
    if b in gq:
        chk.append(f"{x} ^ {h[b+'.d']}")
        if b in why and why[b][0]=="constant": tw[len(chk)]=b; chk.append(f"{x} ^ 1'b{why[b][1]}")
        elif b in why: tw[len(chk)]=b; chk.append(f"{x} ^ {g[why[b][1]+'.d']}")
    elif why[b][0]=="constant": chk.append(f"{x} ^ 1'b{why[b][1]}")
    elif why[b][0]=="copy": chk.append(f"{x} ^ {g[why[b][1]+'.d']}")
pg+=[f".{esc(n)}({v})" for n,v in g.items()]; ph+=[f".{esc(n)}({v})" for n,v in h.items() if n in go or n[:-2] in gd]
open(sys.argv[5],"w").write("module mt("+", ".join("input "+esc(n) for n in ins)+f", output [{len(chk)-1}:0] bad);\n"+"".join(f"wire {x};\n" for x in w)+"gold g("+", ".join(pg)+");\ngate h("+", ".join(ph)+");\n"+"".join(f"assign bad[{i}] = {c};\n" for i,c in enumerate(chk))+"endmodule\n")
# Start: relations between register bits (twin, constant, copy) must also hold at the beginning. Pipeline registers have no reset, so: from ANY register contents, after STEPS clocks with rst = 1 and any inputs, do they hold?
STEPS=int(os.environ.get("STEPS","4")); rel=[(b,k,x) for b,(k,x) in sorted(why.items()) if k!="unused"]; base=sys.argv[5]+".base.v"
if os.path.exists(base): os.remove(base)
if rel:
    assert "rst" in other_i,"no reset input"; p=[esc(b+".s0") for b in sorted(want)]; dec=[]; ins0=[(n,i) for i in range(STEPS) for n in other_i if n!="rst"]; cur={b:esc(b+".s0") for b in want}; body=[]
    for i in range(STEPS):
        nx={b:f"n{i}_{j}" for j,b in enumerate(sorted(want))}; dec+=list(nx.values())
        c=[f".{esc(n)}({'1' + chr(39) + 'b1' if n=='rst' else esc(n+'.t'+str(i))})" for n in other_i if n in gin]+[f".{esc(b+'.q')}({cur[b]})" for b in sorted(want)]+[f".{esc(b+'.d')}({nx[b]})" for b in sorted(want)]
        body.append(f"gold s{i}("+", ".join(c)+");\n"); cur=nx
    q=[f"{cur[b]} ^ "+(f"1'b{x}" if k=="constant" else cur[x]) for b,k,x in rel]
    open(base,"w").write("module mt("+", ".join(["input "+v for v in p]+["input "+esc(n+'.t'+str(i)) for n,i in ins0])+f", output [{len(q)-1}:0] bad);\n"+"".join(f"wire {v};\n" for v in dec)+"".join(body)+"".join(f"assign bad[{i}] = {c};\n" for i,c in enumerate(q))+"endmodule\n")
open(sys.argv[5]+".tw","w").write("".join(f"{i} {b}\n" for i,b in tw.items()))
open(sys.argv[5]+".why","w").write("".join(f"{b} {k} {'' if x is None else x}\n" for b,(k,x) in sorted(why.items())))
print(f"register bits {len(want)} and {len(gq)}, without partner or reason {len(want-gq-set(why))+len(gq-want)}: kept {len(gq)} ({cnt['twin']} of them always equal to another kept bit, {len(NOT)} wrong guesses of that kind withdrawn), constant {cnt['constant']}, copy {cnt['copy']}, unused {cnt['unused']}, unexplained {len(want)-len(gq&want)-len(gone)+len(err)}; inputs {len(gin)} and {len(gi)}, without partner {len(lone)}; {len(chk)} outputs compared"+(" | PROBLEM "+"; ".join(err) if err else ""))
sys.exit(1 if err else 0)
