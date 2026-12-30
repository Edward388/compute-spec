"""Takes the multipliers out of both texts: every product becomes an input shared by both circuits, and one multiplier (all have the same text)
goes to a small test bench that compares it on all inputs. usage: cut.py PRINTED.v REFERENCE.v p n ok|broken"""
import re,sys
g,r,p,n=open(sys.argv[1]).read(),open(sys.argv[2]).read(),int(sys.argv[3]),int(sys.argv[4]); b=sys.argv[5]
G=re.findall(rf"^  wire \[{2*p-1}:0\] (t\d+) = (\w+) \* (\w+);$",g,re.M); assert len(G)==n and g.count('*')-g[:g.index('module')].count('*')==n,(len(G),g.count('*'))
ports="".join(f"  input [{2*p-1}:0] prod_{t},\n" for t,_,_ in G); forms=set(); cone=[]
for t,x,y in G:
    g=g.replace(f"  wire [{2*p-1}:0] {t} = {x} * {y};",f"  wire [{2*p-1}:0] {t} = prod_{t};")
    m=re.search(rf"  wire \[\d+:0\] {t}_0 = {x};\n  wire \[\d+:0\] {t}_1 = {y};\n  wire \[\d+:0\] {t}_w = .* \* .*;\n  wire \[{2*p-1}:0\] {t} = {t}_w\[{2*p-1}:0\];",r); assert m,t
    f=m[0].replace(x+";","A;",1).replace(y+";","B;",1).replace(t+"_","T_").replace(f"] {t} =","] T =");forms.add(f)
    r=r.replace(m[0],f"  wire [{2*p-1}:0] {t} = prod_{t};")
assert len(forms)==1 and r.count('*')-r[:r.index('module')].count('*')==0
g=g.replace("module gate(\n","module gate(\n"+ports);r=r.replace("module gold(\n","module gold(\n"+ports)
if b=='broken':
    k=[m for m in re.finditer(r"  wire \[\d+:0\] t\d+ = (\w+ >> \w+);",g)][n//2]; g=g[:k.start(1)]+f"({k[1]}) & ~1"+g[k.end(1):]
open(sys.argv[1]+'.cut','w').write(g);open(sys.argv[2]+'.cut','w').write(r)
f=forms.pop()
open(sys.argv[1]+'.mul','w').write(f"module m; reg [{2*p}:0] k; wire [{p-1}:0] A=k[{p-1}:0], B=k[{2*p-1}:{p}]; integer n=0,bad=0;\n{f}\n  wire [{2*p-1}:0] G = A * B; wire [{4*p-1}:0] X = {{{2*p}'d0,A}}*{{{2*p}'d0,B}};\n initial begin for(k=0;k<{1<<2*p};k=k+1) begin #1 n=n+1; if(T!==G || {{{2*p}'d0,G}}!==X) bad=bad+1; end $display(\"MUL compared %0d / expected {1<<2*p} / mismatches %0d\",n,bad); $finish; end endmodule\n")
