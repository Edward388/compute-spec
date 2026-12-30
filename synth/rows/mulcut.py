import re,sys
# Every p x p product becomes an input, and its two operands become outputs, so that they are compared too: equal operands give equal products. Named after the wire (both printers number alike; pipeline suffix dropped).
f,p=sys.argv[1],int(sys.argv[2]); t=open(f).read(); P={}
def rep(m): q=re.sub(r"_s\d+$","",m[1]); assert q not in P; P[q]=(m[2],m[3]); return f"  wire [{2*p-1}:0] {m[1]} = prod_{q};"
t=re.sub(rf"^  wire \[{2*p-1}:0\] (\w+) = (\w+) \* (\w+);$",rep,t,flags=re.M)
def rep2(m): q=m[1]; assert q not in P; P[q]=(q+"_0",q+"_1"); return f"  wire [{2*p-1}:0] {q} = prod_{q};"
t=re.sub(rf"^  wire \[\d+:0\] (\w+)_w = .* \* .*;\n  wire \[{2*p-1}:0\] \1 = \1_w\[{2*p-1}:0\];$",rep2,t,flags=re.M); assert "*" not in re.sub(r"//.*","",t) and P
t=re.sub(r"^(module \w+\()\n",lambda m:m[1]+"\n"+"".join(f"  input [{2*p-1}:0] prod_{q},\n  output [{p-1}:0] opa_{q},\n  output [{p-1}:0] opb_{q},\n" for q in P),t,1,re.M)
k=t.rindex("endmodule"); t=t[:k]+"".join(f"  assign opa_{q} = {a};\n  assign opb_{q} = {b};\n" for q,(a,b) in P.items())+t[k:]; open(f,"w").write(t); print(len(P))
