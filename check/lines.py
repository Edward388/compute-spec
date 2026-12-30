"""Compare two printings of one circuit line by line. usage: lines.py GATE.v GOLD.v OUTDIR [broken]
Both texts name every value tN and define it from earlier values. Checked here: the same wires in the same order, the same operands, the same
output line. Then the two circuits are equal if every line computes the same from equal operands (induction along the file). Lines of the same
form are proved once: one small module pair per form goes to OUTDIR (operands are free inputs, constants stay constants)."""
import re,sys,os
g,r,d=open(sys.argv[1]).read(),open(sys.argv[2]).read(),sys.argv[3]
os.makedirs(d,exist_ok=True)
if len(sys.argv)>4:
    k=[m for m in re.finditer(r"  wire \[\d+:0\] t\d+ = (\w+ \+ \w+);",g)][5]; g=g[:k.start(1)]+f"({k[1]}) & ~40'd1"+g[k.end(1):]
W={n:int(w)+1 for w,n in re.findall(r"^  input \[(\d+):0\] (\w+)",g,re.M)}; assert W=={n:int(w)+1 for w,n in re.findall(r"^  input \[(\d+):0\] (\w+)",r,re.M)}
body=lambda t:t[t.index(");\n")+3:]
gl=re.findall(r"^  wire \[(\d+):0\] (t\d+) = (.*);$",body(g),re.M)
gold={};order=[]
for l in body(r).split("\n"):
    m=re.match(r"  wire (?:\[\d+:0\] )?(t\d+)(_\w+)? = ",l)
    if not m: continue
    if m[1] not in gold: gold[m[1]]=[];order.append(m[1])
    gold[m[1]].append(l)
assert order==[n for _,n,_ in gl],"different wires"
tail=lambda t:[l for l in body(t).split("\n") if re.match(r"  (wire \[\d+:0\] q\d+|assign)",l)]
assert tail(g)==tail(r) and tail(g),"outputs differ"
# no line may be left out: whatever is neither a value line nor an output line stops the comparison
val={"g":r"  wire \[\d+:0\] t\d+ = .*;","r":r"  wire (?:\[\d+:0\] )?t\d+(_\w+)? = .*;"}
for k,t in(("g",g),("r",r)):
    left=[l for l in body(t).split("\n") if l.strip() not in("","endmodule") and not re.fullmatch(val[k],l) and l not in tail(t)]; assert not left,("line not covered",left[:2])
forms={}
for w,n,e in gl:
    w=int(w)+1; b="\n".join(gold[n]); ops=re.findall(rf"^  wire \[(\d+):0\] {n}_(\d+) = (.*);$",b,re.M); ops=[(int(a)+1,v) for a,i,v in ops]
    assert [int(i) for _,i,_ in re.findall(rf"^  wire \[(\d+):0\] {n}_(\d+) = (.*);$",b,re.M)]==list(range(len(ops))) and ops
    used=re.findall(r"(?<![\w'])[a-z]\w*",e); vs=[v for _,v in ops if not re.match(r"\d",v)]
    assert set(used)==set(vs),(n,e,vs)
    for a,v in ops: assert re.match(r"\d+'d",v) or W[v]==a,(n,v)
    nm={}; [nm.setdefault(v,f"A{len(nm)}") for v in vs]
    sub=lambda s:re.sub(r"(?<![\w'])[a-z]\w*",lambda m:nm.get(m[0],m[0]),s)
    G=sub(e); 
    B="\n".join(re.sub(rf"\b{n}\b(?!_)","Y",re.sub(rf"\b{n}_(\w+)",r"p_\1",re.match(r"(.*? = )(.*)",l)[1]))+re.sub(rf"\b{n}_(\w+)",r"p_\1",sub(l[l.index(' = ')+3:]) if re.match(rf"  wire \[\d+:0\] {n}_\d+ = ",l) else l[l.index(' = ')+3:]) for l in gold[n])
    key=(tuple(W[v] for v in nm),w,G,B); forms.setdefault(key,[]).append(n); W[n]=w
for i,((ws,w,G,B),ns) in enumerate(forms.items()):
    p=",\n".join([f"  input [{a-1}:0] A{j}" for j,a in enumerate(ws)]+[f"  output [{w-1}:0] Z"])
    ty="mul" if "*" in G else "sat"
    open(f"{d}/{i:03d}_{ty}.v","w").write(f"// {len(ns)} lines, first {ns[0]}: {G} | inputs {ws} output {w}\nmodule gold(\n{p});\n{B}\n  assign Z = Y;\nendmodule\nmodule gate(\n{p});\n  wire [{w-1}:0] Y = {G};\n  assign Z = Y;\nendmodule\n")
    if ty=="mul":
        t=sum(ws); assert len(ws)==2
        open(f"{d}/{i:03d}_mul.tb","w").write(f"module m; reg [{t}:0] k; wire [{w-1}:0] a,b; integer n=0,bad=0; gold u(.A0(k[{ws[0]-1}:0]),.A1(k[{t-1}:{ws[0]}]),.Z(a)); gate v(.A0(k[{ws[0]-1}:0]),.A1(k[{t-1}:{ws[0]}]),.Z(b)); initial begin for(k=0;k<{1<<t};k=k+1) begin #1 n=n+1; if(a!==b) bad=bad+1; end $display(\"compared %0d / expected {1<<t} / mismatches %0d\",n,bad); $finish; end endmodule\n")
assert sum(map(len,forms.values()))==len(gl)
print(f"lines {len(gl)} of {len(gl)}, bits {sum(int(w)+1 for w,_,_ in gl)}, output lines {len(tail(g))}, forms {len(forms)}")
