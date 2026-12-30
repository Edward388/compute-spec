"""Are the size settings right and minimal? Run this before every synthesis run (flow.sh does). Written after we had measured two designs with a wrong J.
 w+c <= 2^(J+1) (the shifter can bring the sum back fully; Sizes.stage in KC/Accum.lean); for up only c < 2^(J+1), as nothing moves left), n+1 <= 2^c (carries), 2^J < 2^ew.
usage: check_params.py LIST...  Lines: NAME KIND n p x w c ew J ... or NAME unit|acc KIND n p x w c ew J"""
import sys
R={}
for f in sys.argv[1:]:
    for l in open(f):
        t=l.split()
        if len(t)<9: continue
        o=1 if t[1] in("unit","acc","comb") else 0
        k=t[1+o]
        k=k.split("+")[0]; k={"upx":"up","upc":"up"}.get(k,k)
        if k not in("plain","flag","loss","dual","peak","up"): continue
        n,p,x,w,c,ew,J=map(int,t[2+o:9+o]); R.setdefault((k,n,w,c,ew,J),set()).add(f.split('/')[-1])
bad=0
for (k,n,w,c,ew,J),f in sorted(R.items()):
    need=0
    if k=="up":                      # brings the sum back to the right only, by at most c places: cJ of SizesUp in KC/Up.lean
        while c>=2**(need+1): need+=1
    else:
        while w+c>2**(need+1): need+=1
    e=[]
    if J<need: e.append(f"J={J} TOO SMALL, needs {need}")
    if J>need: e.append(f"J={J} one stage too many, {need} is enough" if J==need+1 else f"J={J} too large")
    if n+1>2**c: e.append("too few carry bits")
    if n+1<=2**(c-1): e.append("more carry bits than needed")
    if 2**J>=2**ew: e.append("J against ew")
    bad+=bool(e); print(k,"n",n,"w",w,"c",c,"ew",ew,"J",J,"OK" if not e else "WRONG: "+"; ".join(e),"|",", ".join(sorted(f))[:90])
print("settings",len(R),"wrong",bad); sys.exit(1 if bad or not R else 0)
