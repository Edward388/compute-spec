"""How far the tools move: best area x time of one design after small changes of two placement settings. usage: noise.py POINTS NOISE"""
import re,sys,statistics as st
def rd(f):
    D={};v="utilization 40 density 0.6"
    for l in open(f):
        if l.startswith("utilization"): v=l.strip()
        m=re.search(r"SYN3 (flag36|loss24) S ([23]) cuts (\S+) (?:period|target) ([\d.]+)(?: recipe (\w))?.*?delay ([\d.]+) area (\d+)",l)
        if m: D.setdefault((m[1],m[2]),{}).setdefault(v,{})[m[3].replace('0.','.'),float(m[4]),m[5] or 'a']=float(m[6])*int(m[7])
    return D
A,B=rd(sys.argv[1]),rd(sys.argv[2]); R={}
for k in sorted(B):
    base=next(iter(A[k].values())); keys=set.intersection(*[set(x) for x in B[k].values()]); keys&=set(base); full=min(base.values()); b0=min(base[q] for q in keys); one=min(keys,key=base.get)
    best=[min(x[q] for q in keys)/b0-1 for x in B[k].values()]; same=[x[one]/base[one]-1 for x in B[k].values()]
    R[k]=[b0*(1+x) for x in [0]+best]; print(k,"settings",len(best),"runs each",len(keys),"best/original %",[round(100*x,1) for x in best],"| best single run repeated %",[round(100*x,1) for x in same])
for s in "23":
    r=[b/a for a in R["flag36",s] for b in R["loss24",s]]; print("stages",s,"bounds w24 / flag w36, all pairs of settings: min %.3f max %.3f"%(min(r),max(r)))
