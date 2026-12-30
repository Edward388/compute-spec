"""No undefined value (x or z) anywhere in a printed circuit. usage: no_x.py FILE.v [TOP]     exit code 0 only if every check passed
 1 text:      no x, z or ? digits, no casex/casez, no indexed part-select with a variable index (it is undefined out of range)
 2 structure: after Yosys has read and flattened it: no x or z constant, no wire without a driver, no cell of the kind $shiftx; and it can be written as plain and-inverter logic, which Yosys refuses if a used bit is x or z
 3 running:   Icarus Verilog (it knows x): after the reset and enough clocks no output bit is x or z, for 200 random inputs, every selector value among them
Registers without a reset are unknown until the first values have passed through; 3 waits for that and nothing more."""
import re,subprocess,sys,tempfile,os,random
f=os.path.abspath(sys.argv[1]); t=open(f).read(); code=re.sub(r"//.*","",t); bad=[]
top=sys.argv[2] if len(sys.argv)>2 else re.findall(r"^\s*module (\w+)",code,re.M)[-1]
n1=len(re.findall(r"\d*'s?[bodhBODH][0-9a-fA-F_]*[xXzZ?]",code))+len(re.findall(r"\bcase[xz]\b",code))
n1b=len([m for m in re.findall(r"\[([^\]:]*)[+-]:",code) if re.search(r"[A-Za-z_]",m)])
if n1: bad.append("text")
if n1b: bad.append("variable part-select")
d=tempfile.mkdtemp(prefix="nox_"); os.chdir(d)
r=subprocess.run(["yosys","-q","-p",f"read_verilog {f}; hierarchy -check -top {top}; proc; flatten; opt_clean; tee -o chk check; write_rtlil a.il; async2sync; dffunmap; techmap; opt_clean; aigmap; write_aiger a.aig"],capture_output=True,text=True)
il=open("a.il").read() if os.path.exists("a.il") else "8'x"
n2=len(re.findall(r"\b\d+'[01xz\-m]*[xz\-m][01xz\-m]*(?![\w])",il)); n3=len(re.findall(r"cell \$shiftx ",il)); chk=open("chk").read() if os.path.exists("chk") else "is used but has no driver"
n4=len(re.findall(r"no driver|undriven|multiple conflicting drivers",chk+r.stdout+r.stderr))
if n2: bad.append("x constant")
if n3: bad.append("$shiftx")
if n4: bad.append("no driver")
if r.returncode: bad.append("not plain logic: "+(r.stdout+r.stderr).strip()[-90:].replace("\n"," "))
head=re.search(rf"module {top}\s*\((.*?)\);",code,re.S)[1]
P=[(m[1],int(m[2] or 0)+1,m[3]) for m in re.finditer(r"(input|output)(?:\s+(?:reg|wire))?(?:\s*\[(\d+):0\])?\s+(\w+)",head)]
I=[(n,w) for k,w,n in P if k=="input" and n not in("clk","rst")]; O=[(n,w) for k,w,n in P if k=="output"]; C=any(n=="clk" for _,_,n in P); R=any(n=="rst" for _,_,n in P); N=200; random.seed(1)
tb="module tb;\n reg clk=0,rst=1; integer nox_k,nox_bad=0,nox_seen=0;\n"+"".join(f" reg [{w-1}:0] {n}=0;\n" for n,w in I)+"".join(f" wire [{w-1}:0] {n};\n" for n,w in O)
tb+=f" {top} d("+",".join(f".{n}({n})" for _,_,n in P)+");\n task put; begin "+"".join(f"{n}={{{','.join(['$random']*((w+31)//32))}}}; " if not n.endswith("sel") else f"{n}=nox_k; " for n,w in I)+"end endtask\n"
tb+=" initial begin\n  for(nox_k=0;nox_k<40;nox_k=nox_k+1) begin put; #1 clk=1; #1 clk=0; end rst=0;\n"+f"  for(nox_k=0;nox_k<{N};nox_k=nox_k+1) begin put; #1 clk=1; #1 clk=0; #1 nox_seen=nox_seen+1; if(^{{{','.join(n for n,_ in O)}}}===1'bx) nox_bad=nox_bad+1; end\n  $display(\"RUN %0d %0d\",nox_seen,nox_bad); $finish; end\nendmodule\n"
open("tb.v","w").write(tb); q=subprocess.run("iverilog -g2012 -o s tb.v "+f+" && vvp s",shell=True,capture_output=True,text=True); m=re.search(r"RUN (\d+) (\d+)",q.stdout)
if not m or int(m[1])!=N: bad.append("did not run: "+q.stderr.strip()[-90:].replace("\n"," "))
elif int(m[2]): bad.append("x while running")
print(f"NOX {os.path.basename(f)} | text {n1+n1b}, constants {n2}, $shiftx {n3}, no driver {n4}, clocks {m[1] if m else 0} of {N}, with x {m[2] if m else '?'} | "+("PASS" if not bad else "FAIL: "+"; ".join(bad)))
subprocess.run(["rm","-rf",d]); sys.exit(bool(bad))
