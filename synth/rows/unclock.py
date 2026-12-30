"""The exact Verilog file that was synthesized -> one combinational step: every register becomes a wire (the registers' place in the pipeline is checked by pipe.py).
usage: unclock.py UNIT.v FIELDS > OUT.v      Ports get the names of the reference text; the packed output has the first field on top."""
import re,sys
t=open(sys.argv[1]).read(); F=[(a,int(b)) for a,b in (l.split() for l in open(sys.argv[2]))]
I=[(n,int(w)+1) for w,n in re.findall(r"^  input \[(\d+):0\] i_(\w+)",t,re.M)]; out=[]; nxt={}
for l in t[t.index(");\n")+3:].split("\n"):
    m=re.fullmatch(r"  reg \[\d+:0\] (\w+); always @\(posedge clk\) (\w+) <= i_(\w+);",l)
    if m: assert m[1]==m[2]==m[3] and m[1] in dict(I); continue
    m=re.fullmatch(r"  reg (\[\d+:0\]) (\w+); always @\(posedge clk\) (\w+) <= (\w+);",l)
    if m: assert m[2]==m[3]; out.append(f"  wire {m[1]} {m[2]} = {m[4]};"); continue
    m=re.fullmatch(r"  always @\(posedge clk\) (\w+) <= rst \? (\d+)'d(0|126) : (.*);",l)
    if m: assert dict(F)[m[1]]==int(m[2]) and (m[3]=="0" or m[1]=="re"); nxt[m[1]]=m[4]; continue   # start: all 0, or exponent 126 (then a register below the normal range does not occur)
    assert "posedge" not in l and "reg" not in l,l
    out.append(l)
assert set(nxt)==set(dict(F)) and out[-2:]==["endmodule",""]
print("module gate(\n"+",\n".join([f"  input [{b-1}:0] {n}" for n,b in I+F]+[f"  output [{sum(b for _,b in F)-1}:0] out"])+");"); print("\n".join(out[:-2]))
for n,b in F: print(f"  wire [{b-1}:0] n_{n} = {nxt[n]};")
print("  assign out = {"+", ".join(f"n_{n}" for n,_ in F)+"};\nendmodule")
