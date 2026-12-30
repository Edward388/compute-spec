"""Every multiplier of a combinational file, taken out as it is written there, on all inputs against the integer product. usage: mul_full.py FILE.v P N [broken]
Prints how many multipliers there are (must be N) and compared / expected / mismatches. broken: one multiplier gets a wrong bit for one pair of operands."""
import re,subprocess,sys,tempfile,os
f,p,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); br=len(sys.argv)>4; t=re.sub(r"//.*","",open(f).read()); L=[l for l in t.split("\n") if "*" in l]; M=[]
for l in L:
    m=re.fullmatch(rf"  wire \[{2*p-1}:0\] (\w+) = (\w+) \* (\w+);",l)
    if m: M.append((l,m[1],m[2],m[3],"")); continue
    m=re.fullmatch(r"  wire \[\d+:0\] (\w+)_w = (.*);",l); assert m,l
    c=re.search(rf"^  wire \[{2*p-1}:0\] {m[1]} = {m[1]}_w\[{2*p-1}:0\];$",t,re.M); assert c,l
    M.append((l,m[1],None,None,c[0]))
W={n:int(w)+1 for w,n in re.findall(r"(?:wire|input) \[(\d+):0\] (\w+)",t)}; d=tempfile.mkdtemp(prefix="mul_"); s="";inst=""
for i,(l,q,a,b,c) in enumerate(M):
    v=[]                                                  # operand wires, in order of appearance
    for n in re.findall(r"(?<!['\w])[A-Za-z_]\w*",l.split("=",1)[1]):
        if n in W and n not in v: v.append(n)
    assert len(v)==2 and all(W[n]==p for n in v),(l,v)
    r=f"{q} ^ (({v[0]} == {p}'d201 && {v[1]} == {p}'d77) ? 1 : 0)" if br and i==N//2 else q
    s+=f"module m{i}(input [{p-1}:0] {v[0]}, input [{p-1}:0] {v[1]}, output [{2*p-1}:0] y);\n{l}\n{c}\n  assign y = {r};\nendmodule\n"; inst+=f"  wire [{2*p-1}:0] y{i}; m{i} u{i}(a[{p-1}:0], b[{p-1}:0], y{i});\n"
s+=f"module tb; integer a,b,n=0,bad=0; reg [{2*p-1}:0] w;\n{inst}  initial begin for(a=0;a<{2**p};a=a+1) for(b=0;b<{2**p};b=b+1) begin #1 w=0; begin:k integer j; for(j=0;j<{p};j=j+1) if(b[j]) w=w+(a<<j); end\n"
s+="".join(f"    n=n+1; if(y{i}!==w) bad=bad+1;\n" for i in range(len(M)))+"  end $display(\"MUL %0d %0d\",n,bad); $finish; end endmodule\n"
open(d+"/m.v","w").write(s); q=subprocess.run(f"cd {d}; iverilog -g2012 -s tb -o s m.v && vvp s",shell=True,capture_output=True,text=True); m=re.search(r"MUL (\d+) (\d+)",q.stdout); e=N*4**p; subprocess.run(["rm","-rf",d])
n,bad=(int(m[1]),int(m[2])) if m else (0,-1); ok=len(M)==N and n==e and bad==0
print(f"MULT {os.path.basename(f)} | multipliers {len(M)} of {N} | compared {n} / expected {e} / mismatches {bad} | {'PASS' if ok else 'FAIL'} {q.stderr[:120]}"); sys.exit(not ok)
