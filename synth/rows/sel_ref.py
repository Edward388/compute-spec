"""Two combinational files from the output circuit that is synthesized: gate = the file itself with every pipeline register as a wire; gold = the reference text printed from Lean,
fed with the registers of accumulator number sel, chosen by comparing sel with every number (no tree). usage: sel_ref.py FILE.v OUTREF.v N GATE GOLD [broken]"""
import re,sys
t=re.sub(r"(?m)^//.*\n","",open(sys.argv[1]).read()); r=open(sys.argv[2]).read(); N=int(sys.argv[3]); I=[(n,int(w)+1) for w,n in re.findall(r"^  input \[(\d+):0\] (\w+)",t,re.M)]
O=[(n,int(w)+1) for w,n in re.findall(r"^  output reg \[(\d+):0\] (\w+)",t,re.M)]; body=[]; nx={}
for l in t[t.index(");\n")+3:].split("\n"):
    m=re.fullmatch(r"  reg (\[\d+:0\]) (\w+); always @\(posedge clk\) (\w+) <= (\w+);",l)
    if m: assert m[2]==m[3]; body.append(f"  wire {m[1]} {m[2]} = {m[4]};"); continue
    m=re.fullmatch(r"  always @\(posedge clk\) (\w+) <= (.*);",l)
    if m: assert m[1] in dict(O); nx[m[1]]=m[2]; continue
    assert "posedge" not in l and " reg" not in l,l
    body.append(l)
assert set(nx)==set(dict(O)); body="\n".join(x for x in body if x!="endmodule"); P=",\n".join(f"  input [{w-1}:0] {n}" for n,w in I); B=sum(w for _,w in O); br=len(sys.argv)>6
last=O[-1][0]; g=", ".join(f"n_{n}" for n,_ in O)
if br:
    if N>1: k=re.search(r"\w+_3 : \w+_2",body); assert k; a,b=k[0].split(" : "); body=body.replace(k[0],f"{b} : {a}",1)      # two accumulators exchanged in the selector, one register only
    else: g=f"{{{g}}} ^ 1"
open(sys.argv[4],"w").write(f"module gate(\n{P},\n  output [{B-1}:0] out);\n{body}\n"+"".join(f"  wire [{w-1}:0] n_{n} = {nx[n]};\n" for n,w in O)+f"  assign out = {{{g}}};\nendmodule\n")
Q=[(n,int(w)+1) for w,n in re.findall(r"^  input \[(\d+):0\] (\w+)",r,re.M)]; d=dict(I); s="";c=[]
for n,w in Q:
    if N>1 and f"i_{n}_0" in d:
        assert all(d[f"i_{n}_{j}"]==w for j in range(N)); s+=f"  wire [{w-1}:0] c_{n} = "+" | ".join(f"({{{w}{{i_sel == {d['i_sel']}'d{j}}}}} & i_{n}_{j})" for j in range(N))+";\n"
    else: assert d[f"i_{n}"]==w; s+=f"  wire [{w-1}:0] c_{n} = i_{n};\n"
    c.append(f".{n}(c_{n})")
rn=re.search(r"module (\w+)",r)[1]
open(sys.argv[5],"w").write(r+f"\nmodule gold(\n{P},\n  output [{B-1}:0] out);\n{s}  {rn} u({', '.join(c)}, .out(out));\nendmodule\n"); print(sum(w for _,w in I),B)
