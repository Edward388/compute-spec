"""Best point after routing per circuit; only runs with 0 rule violations (notes/routing_rule.md). usage: route_table.py ROUTE_POINTS"""
import re,sys
from collections import defaultdict as D
B={};n=D(lambda:[0,0])
for l in sorted(set(open(sys.argv[1]))):
    k=re.match(r"ROUTE (\D+\d+)_S(\d)_c([\d.,]+)_p([\d.]+)([ab])",l)
    if not k: print("line not understood:",l.strip()[:160]); continue
    g=(k[1],k[2]); n[g][0]+=1
    m=re.search(r"routes ([\d.]+) ns area (\d+) at ([\d.]+) \| rule violations left: (\d+)",l)
    if not m or m[4]!="0": print("not used:",l.strip()[:170]); continue
    n[g][1]+=1; B[g]=min(B.get(g,(9e9,)),(float(m[3]),m[1],m[2],k[3],k[4]+k[5]))
for S in "32":
    b=B[("plain24",S)][0]
    for g in sorted(B):
        if g[1]==S: print(f"{S} stages {g[0]:8} clean {n[g][1]} of {n[g][0]} | {B[g][1]} ns, {B[g][2]} um2, AT {B[g][0]:.2f} = {B[g][0]/b:.3f} x ordinary | cuts {B[g][3]} target {B[g][4]}")
