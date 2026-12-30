"""Give a printed unit (output of pipe.py unit) borders: the same lines, sorted into modules. Nothing is rewritten; wires that cross a border become ports.
usage: hier.py UNIT.v tree|adders|few|fadd > OUT.v     tree: each sum (positive, negative) is one module.  adders: every adder of the sums is a module of its own.  few: multipliers, both sums together, the rest.  fadd: multipliers, every adder of the sums, the rest.
Modules: mul* (one multiplier), shift* (one aligner), sum*/add* (sums), scale (largest exponent, distances, signs), lost (bits cut?), norm (difference and normalization).
Registers, resets and pure wiring (copies, shifts by a constant) stay in the top module. check(): every line is used exactly once and no module reads a clock."""
import re,sys,collections
src=open(sys.argv[1]).read().replace(");\n","\n);\n",1).split("\n"); MODE=sys.argv[2]; ID=re.compile(r"(?<![\w'])[A-Za-z_]\w*")
k=src.index(");"); head,body=src[:k+1],[l for l in src[k+1:] if l and l!="endmodule"]
W={};E={};order=[];top=[];U=collections.defaultdict(set)
for l in head+body:
    m=re.match(r"\s*(?:input|output reg|reg) \[(\d+):0\] (\w+)",l)
    if m: W[m[2]]=int(m[1])+1
for l in body:
    m=re.fullmatch(r"  wire \[(\d+):0\] (\w+) = (.*);",l)
    if m: W[m[2]]=int(m[1])+1;E[m[2]]=m[3];order.append(m[2])
    else: assert "posedge" in l,l; top.append(l)
A={n:[a for a in ID.findall(e)] for n,e in E.items()}
free=lambda n: re.fullmatch(r"\w+( (<<|>>) \d+'d\d+)?",E[n]) is not None
wc=max(W[n] for n in E if " + " in E[n]); G={}
D={}                                     # wire -> does it depend on a finished sum
root=lambda n: re.sub(r"_s\d+$","",n)
isadd=lambda n: " + " in E[n] and W[n]==wc
regsrc={m[1]:m[2] for l in top for m in [re.fullmatch(r"  reg \[\d+:0\] (\w+); always @\(posedge clk\) \w+ <= (\w+);",l)] if m}   # pipeline register -> value before it
def after(n,seen={}):
    if n in seen: return seen[n]
    seen[n]=False
    src_=A[n] if n in E else ([regsrc[n]] if n in regsrc else [])
    seen[n]=any(after(a) or (a in E and isadd(a)) for a in src_) or (n in E and isadd(n)); return seen[n]
sys.setrecursionlimit(100000)
chain={};nc=0;cnt=collections.Counter()
def back(a):
    while a in regsrc: a=regsrc[a]
    return a
for n in order:
    if free(n): continue
    e=E[n]
    if " * " in e: G[n]=f"mul{cnt['m']}";cnt['m']+=1
    elif re.search(r">> [A-Za-z]",e): G[n]=f"shift{cnt['s']}";cnt['s']+=1
    elif isadd(n):
        p=[chain[back(a)] for a in A[n] if back(a) in chain]
        if p: chain[n]=p[0]
        else: chain[n]=nc;nc+=1
        G[n]=f"sum{chain[n]}" if MODE not in("adders","fadd") else f"add{cnt['a']}";cnt['a']+=1
    elif after(n): G[n]="norm"
# what only the flag needs, before the sums are known
use=collections.defaultdict(set)
for n in order:
    for a in A[n]: use[a].add(n)
for r,s in regsrc.items(): use[s].add(r)
for l in top:
    for m in re.finditer(r"always @\(posedge clk\) (\w+) <= rst \? \d+'d0 : (\w+);",l): use[m[2]].add("OUT_"+m[1])
mem={}
def goal(n):
    if n in mem: return mem[n]
    if n.startswith("OUT_"): return {n[4:]}
    if n in G and not G[n].startswith("norm"): return {"value"}
    mem[n]=set(); r=set()
    for u in use[n]: r|=goal(u)
    mem[n]=r; return r
for n in reversed(order):
    if free(n) or n in G: continue
    G[n]="lost" if goal(n)<={"rf"} else "scale"
if MODE in("few","fadd"): G={n:(g if g[:3] in("mul","add") else "sums" if g.startswith("sum") else "rest") for n,g in G.items()}
mods=collections.defaultdict(list)
for n in order: mods[G[n]].append(n) if n in G else top.append(f"  wire [{W[n]-1}:0] {n} = {E[n]};")
topread=set(ID.findall(" ".join(l.split("=",1)[-1] for l in top)))
out=[];inst=[];tot=0
for g,ns in mods.items():
    s=set(ns); i=list(dict.fromkeys(a for n in ns for a in A[n] if a not in s)); o=[n for n in ns if n in topread or any(G.get(u)!=g for u in use[n])]
    assert o and "clk" not in i; tot+=len(ns)
    out.append(f"module {g}(\n"+",\n".join([f"  input [{W[a]-1}:0] {a}" for a in i]+[f"  output [{W[a]-1}:0] {a}" for a in o])+");\n"+"\n".join((f"  assign {n} = {E[n]};" if n in o else f"  wire [{W[n]-1}:0] {n} = {E[n]};") for n in ns)+"\nendmodule\n")
    inst.append((f"  wire "+"; wire ".join(f"[{W[a]-1}:0] {a}" for a in o)+";",f"  {g} u_{g}("+", ".join(f".{a}({a})" for a in i+o)+");"))
assert tot+sum(1 for n in order if free(n))==len(order)
wires=[l for l in top if l.startswith("  wire")]; regs=[l for l in top if not l.startswith("  wire")]
dec=[]; rest=[]
for l in regs:
    m=re.fullmatch(r"  reg (\[\d+:0\] \w+); (always .*)",l)
    if m: dec.append(f"  reg {m[1]};"); rest.append("  "+m[2])
    else: rest.append(l)
wd=[re.sub(r"  wire (\[\d+:0\]) (\w+) = (.*);",r"  wire \1 \2;",l) for l in wires]; wa=[re.sub(r"  wire \[\d+:0\] (\w+) = (.*);",r"  assign \1 = \2;",l) for l in wires]
print("\n".join(head+dec+[a for a,_ in inst]+wd+wa+[b for _,b in inst]+rest+["endmodule\n"])+"\n".join(out))
print({g:len(n) for g,n in mods.items()},file=sys.stderr)
