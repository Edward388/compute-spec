"""Pipeline a printed step circuit (output of `emit comb KIND`) into S stages, the same rule for every design.
usage: pipe.py IN.v KIND S CUTS MODE > OUT.v     CUTS: fractions of the estimated delay, e.g. 0.4,0.7 ('-' for S=1)
MODE unit    input registers, S-1 ranks of pipeline registers, state register, feedback. A sum uses the unit every S-th
             cycle, S independent sums take turns. Hold rst for S cycles.
     cell    as unit, and the operand registers are visible outside (o_...), so that the next cell of a grid can take them
     core    inputs and state in, new state out S-1 cycles later (for simulation against the original)
     strip   core with every pipeline register replaced by a wire, original wire names kept (for the equivalence check)
Each wire is given a stage from a rough delay estimate; a value used in a later stage passes through one register per stage.
check() then reads the result again and makes sure that logic of stage k reads stage k only and registers go from k to k+1.
     feed N the output circuit (KC/Out.lean): no state, no feedback; N > 1: a selector in front, N accumulators take turns
KIND plain: the flag circuit without flag input and flag output."""
import re,sys,os
START=int(os.environ.get('START') or 0)   # exponent in the register after a reset
src=open(sys.argv[1]).read();KIND,S,CUTS,MODE=sys.argv[2],int(sys.argv[3]),sys.argv[4],sys.argv[5]
cuts=[] if CUTS=='-' else [float(c) for c in CUTS.split(',')]; assert len(cuts)==S-1 and cuts==sorted(cuts)
W={};E={};ins=[]
for w,n in re.findall(r"^  input \[(\d+):0\] (\w+)",src,re.M): W[n]=int(w)+1;ins.append(n)
for w,n,e in re.findall(r"^  wire \[(\d+):0\] (\w+) = (.*);$",src,re.M): W[n]=int(w)+1;E[n]=e
outs=re.search(r"assign out = \{(.*)\};",src)[1].split(', ')
state=[n for n in ins if n in('rs','rm','re','rk','rf','rp','pm','pe','nm','ne','rr')]
KIND=KIND.split('+')[0]
order={'loss':['rs','rm','re','pm','pe','nm','ne'],'fixed':['rr'],'peak':['rs','rm','re','rk','rf'],'upx':['rs','rm','re','rf','rp'],'upc':['rs','rm','re','rf','rp']}.get(KIND,['rs','rm','re','rf'])
if MODE=='feed': NS=int(sys.argv[6]); order=['os','oe','of','ons'][:len(outs)]; state=[]; W.update({n:W[o] for n,o in zip(order,outs)}); KIND='out_'+KIND
assert MODE=='feed' or sorted(order)==sorted(state) and len(outs)==len(order)
if KIND=='plain': order,outs=order[:-1],outs[:-1];ins.remove('rf');state.remove('rf')
ops=[n for n in ins if n not in state]
ID=re.compile(r"(?<![\w'])[A-Za-z_]\w*")
args={n:list(dict.fromkeys(ID.findall(e))) for n,e in E.items()}
free=lambda n: n in E and re.fullmatch(r"\w+( (<<|>>) \d+'d\d+)?",E[n]) is not None   # shift by a constant: wiring only
def cost(n):
    e=E[n]
    if free(n): return 0
    if ' * ' in e: return 1.1
    if ' ^ ' in e or ' & ' in e: return .1     # one row of full adders (csa.py)
    if ' + ' in e or ' - ' in e: return .15 if any(' + ' in E.get(a,'') for a in args[n]) and W[n]>16 else .6
    if ' > ' in e: return .4
    if '<<' in e or '>>' in e: return .6
    if '!= 0' in e: return .04 if W[n]==1 else .1
    return .3
own=[n for n in ins if n not in('K','bm','be')]   # from the accumulators; the others are the same for all and come from the control
arr={n:(.6 if MODE=='feed' and NS>1 and n in own else 0.) for n in ins}
if KIND=='plain': arr['rf']=0.   # only reached by logic that is not printed
for n in E: arr[n]=max([arr[a] for a in args[n]],default=0)+cost(n)   # printed in order of use
total=max(arr[o] for o in outs if o in arr)
stage={n:sum(arr[n]>c*total+1e-9 for c in cuts) for n in arr}
lines=[];done={}
def at(n,k):
    """name of value n in stage k"""
    if n not in W: return n
    if (n,k) in done: return done[n,k]
    s=stage[n]; assert k>=s,(n,k,s)
    x=f"{n}_s{k}"
    if n in E and (k==s or free(n)): lines.append(f"  wire [{W[n]-1}:0] {x} = {ID.sub(lambda m:at(m[0],k),E[n])};")
    elif k==0: lines.append(f"  wire [{W[n]-1}:0] {x} = {n};")
    else:
        p=at(n,k-1); lines.append(f"  reg [{W[n]-1}:0] {x}; always @(posedge clk) {x} <= {p};")
    done[n,k]=x; return x
fin=[at(o,S-1) for o in outs]
def check():
    rk=lambda t: {int(m) for m in re.findall(r"\w+_s(\d+)\b",t)}
    r=0
    for l in lines:
        m=re.fullmatch(r"  reg \[(\d+):0\] (\w+)_s(\d+); always @\(posedge clk\) (\w+)_s(\d+) <= (\w+)_s(\d+);",l)
        if m: assert m[2]==m[4]==m[6] and m[3]==m[5] and int(m[3])==int(m[7])+1; r+=int(m[1])+1; continue
        m=re.fullmatch(r"  wire \[\d+:0\] \w+_s(\d+) = (.*);",l); a=rk(m[2]); assert a<={int(m[1])},l
        if not a: assert int(m[1])==0 or not ID.findall(m[2]),l   # inputs enter in stage 0 only
    assert all(rk(f)<={S-1} for f in fin); return r
pr=check(); sb=sum(W[n] for n in order); ib=sum(W[n] for n in ops)
name={'cell':'pe','unit':'top','feed':'top','core':'pipe','strip':'gate'}[MODE]
print(f"// pipe.py: {KIND}, {S} stages, cuts {CUTS}; register bits={sb} pipeline bits={pr} input bits={ib} estimate {total:.2f}\n// SPDX-License-Identifier: Apache-2.0   Copyright 2026 Yoonsu Lee   https://github.com/Edward388/compute-spec")
if MODE in('unit','cell'):
    print(f"module {name}(\n  input clk, input rst,\n"+f"  input i_last, output o_last, output [{S*sb-1}:0] held,\n"*(MODE=='cell')+",\n".join([f"  input [{W[n]-1}:0] i_{n}" for n in ops]+[f"  output [{W[n]-1}:0] o_{n}" for n in ops if MODE=='cell']+[f"  output reg [{W[n]-1}:0] {n}" for n in order])+");")
    for n in ops: print(f"  reg [{W[n]-1}:0] {n}; always @(posedge clk) {n} <= i_{n};"+(f" assign o_{n} = {n};" if MODE=='cell' else ""))
elif MODE=='feed':
    many=[n for n in ops if NS>1 and n in own]; one=[n for n in ops if n not in many]; I=[(f"{n}_{j}",W[n]) for n in many for j in range(NS)]+[(n,W[n]) for n in one]+([('sel',(NS-1).bit_length())] if NS>1 else [])
    print(f"module top(\n  input clk, input rst,\n"+",\n".join([f"  input [{w-1}:0] i_{n}" for n,w in I]+[f"  output reg [{W[n]-1}:0] {n}" for n in order])+");\n// input register bits {}, of these the selector's {}".format(sum(w for _,w in I),(NS-1).bit_length() if NS>1 else 0))
    for n,w in I: print(f"  reg [{w-1}:0] {n}; always @(posedge clk) {n} <= i_{n};")
    # a tree of 2-way choices, one per selector bit; places beyond N are 0. (Before Dec 30, 2026 this was an indexed part-select, which leaves places beyond N undefined.)
    def tree(n,j,b): return (f"{n}_{j}" if j<NS else f"{W[n]}'d0") if b<0 else f"(sel[{b}] ? {tree(n,j+2**b,b-1)} : {tree(n,j,b-1)})"
    for n in many: print(f"  wire [{W[n]-1}:0] {n} = {tree(n,0,(NS-1).bit_length()-1)};")
else: print(f"module {name}(\n"+"  input clk,\n"*(MODE=='core')+",\n".join([f"  input [{W[n]-1}:0] {n}" for n in ins]+[f"  output [{sb-1}:0] out"])+");")
for l in lines:
    if MODE=='strip': l=re.sub(r"  reg (\[\d+:0\]) (\w+); always @\(posedge clk\) \w+ <= (\w+);",r"  wire \1 \2 = \3;",l)
    print(l)
if MODE in('unit','cell'):
    lm=''
    if MODE=='cell':     # KC/Cell.lean, heldStep: the mark goes along with its operands; the marked result goes to the second register, the loop starts again
        print("  reg last_s0; always @(posedge clk) last_s0 <= i_last; assign o_last = last_s0;")
        for k in range(1,S): print(f"  reg last_s{k}; always @(posedge clk) last_s{k} <= last_s{k-1};")
        lm=f" | last_s{S-1}"; new="{"+", ".join(fin)+"}"; ini="{"+", ".join(f"{W[n]}'d{START if n=='re' else 0}" for n in order)+"}"
        print(f"  reg [{sb-1}:0] "+", ".join(f"held_{k}" for k in range(S))+";")
        for k in range(S): print(f"  always @(posedge clk) held_{k} <= rst ? {ini} : last_s{S-1} ? {new if k==S-1 else f'held_{k+1}'} : held_{k};")
        print("  assign held = {"+", ".join(f"held_{k}" for k in reversed(range(S)))+"};")
    for n,f in zip(order,fin): print(f"  always @(posedge clk) {n} <= (rst{lm}) ? {W[n]}'d{START if n=='re' else 0} : {f};")
elif MODE=='feed':
    for n,f in zip(order,fin): print(f"  always @(posedge clk) {n} <= {f};")
else:
    if MODE=='strip':
        for n in E:
            if (n,stage[n]) in done: print(f"  wire [{W[n]-1}:0] {n} = {done[n,stage[n]]};")
    print("  assign out = {"+", ".join(fin)+"};")
print("endmodule")
