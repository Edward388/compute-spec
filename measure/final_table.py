"""Final table and graph of stage 1. usage: final_table.py SYNTH_POINTS RATES EXTRA_POINTS OUT_PREFIX    writes OUT_PREFIX.md, .html and, with matplotlib, .pdf
SYNTH_POINTS: the grid the choice rests on. EXTRA_POINTS: accumulator only and full width, one stage, not used for the choice."""
import sys,re,io,contextlib,runpy
a=sys.argv; o=io.StringIO(); sys.argv=["choose.py",a[1],a[2]]
with contextlib.redirect_stdout(o): G=runpy.run_path("choose.py")
R,P=G["R"],G["P"]; choice=[l for l in o.getvalue().split("\n") if l.startswith(("stages 2:","stages 3:","RULE"))]
X={}
for l in open(a[3]):
    m=re.search(r"SYN3 (plain|flag|loss|full)(\d*) S 1 cuts - target ([\d.]+) recipe (\w) (unit|acc) .*?delay ([\d.]+) area (\d+)",l)
    if m and float(m[6])>0: X.setdefault((m[1],int(m[2] or 0),m[5]),[]).append((float(m[6]),int(m[7])))
best=lambda S:min(S,key=lambda p:p[0]*p[1])
bits={("plain",24):35,("flag",34):46,("flag",36):48,("flag",38):50,("flag",40):52,("flag",42):54,("full",0):544,**{("loss",w):w+47 for w in(22,24,26,28,30)}}
name={"plain":"ordinary fp32 accumulation","flag":"one flag","loss":"two running bounds","full":"full width, exact"}
fr=lambda r:"0 by design" if r==0 else "gives no signal" if r is None else f"{r:.2g} %" if r<.1 else f"{r:.2f} %"
WR={}   # wrong answers among the decided ones, all runs, from the same log
for l in open(a[2]):
    if l.startswith("SAME") and "|" in l:
        q=l[5:].split("|"); s=q[0].split(); k="flag" if q[0].strip().endswith("one flag") else "loss" if "circuit 8b" in q[0] else None
        if k: WR[k,int(s[1])]=WR.get((k,int(s[1])),0)+int(q[1].split()[1])
rows=[]
def row(part,s,k,w,q,b):
    r=0 if k=="full" else None if k=="plain" else R[k,w,s if (k,w,s) in R else 3][1]
    rows.append((part,s,("**" if (k,w)==("flag",36) else "")+name[k]+(f", window {w}" if k!="full" else "")+("**" if (k,w)==("flag",36) else ""),bits[k,w],f"{q[1]:,} ({q[1]/b[1]:.2f}x)",f"{q[0]:.2f} ({q[0]/b[0]:.2f}x)",f"{q[0]*q[1]/1000:.1f} ({q[0]*q[1]/b[0]/b[1]:.2f}x)",fr(r),"not known" if k=="plain" else 0 if k=="full" else WR[k,w]))
for s in(3,2,1):
    b=best(P["plain",24,s])
    for k,w in [("plain",24)]+[("flag",w) for w in(34,36,38,40,42)]+[("loss",w) for w in(22,24,26,28,30)]:
        if (k,w,s) in P: row("whole block",s,k,w,best(P[k,w,s]),b)
    if s==1 and ("full",0,"unit") in X: row("whole block",1,"full",0,best(X["full",0,"unit"]),b)
b=best(X["plain",24,"acc"])
for k,w in [("plain",24),("flag",36),("flag",38),("loss",24),("loss",26),("loss",28),("full",0)]:
    if (k,w,"acc") in X: row("accumulator only",1,k,w,best(X[k,w,"acc"]),b)
H=["Part","Stages","Design","Register bits","Area um2","Time ns","Area x time","Undecided rate (worst case measured)","Wrong among decided answers"]
open(a[4]+".md","w").write("| "+" | ".join(H)+" |\n|"+"---|"*9+"\n"+"".join("| "+" | ".join(map(str,r))+" |\n" for r in rows))
h=lambda c:re.sub(r"\*\*(.*)\*\*",r"<b>\1</b>",str(c)).replace("x)","&times;)")
open(a[4]+".html","w").write('<div class="wide"><table>\n<tr>'+"".join(f"<th>{c}</th>" for c in("Part","Stages","Design","Register bits","Area, &micro;m&sup2;","Time, ns","Area &times; time",'Undecided rate (worst case measured)','Wrong among decided answers'))+"</tr>\n"+"".join("<tr>"+"".join(f"<td>{h(c)}</td>" for c in r)+"</tr>\n" for r in rows)+"</table></div>\n")
print("\n".join(choice)); print(open(a[4]+".md").read())
try: import matplotlib; matplotlib.use("pdf"); import matplotlib.pyplot as plt
except ImportError: sys.exit("no matplotlib: table only")
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":9,"axes.edgecolor":"#666666","text.color":"#191919","axes.labelcolor":"#191919","xtick.color":"#666666","ytick.color":"#666666"})
fig,ax=plt.subplots(1,2,figsize=(9,4.1),sharey=True)
for x,s in zip(ax,(2,3)):
    b=best(P["plain",24,s]); b=b[0]*b[1]; x.axhline(1,color="#666666",lw=1); x.annotate("Ordinary fp32 accumulation",(12,1),textcoords="offset points",xytext=(0,4),ha="left",fontsize=8,color="#666666")
    for k,c,mk,n,dy in(("flag","#257de0","o","One flag",-14),("loss","#f47230","s","Two running bounds",8)):
        d=sorted((v[1],v[0]/b,w) for (kk,w,t),v in R.items() if kk==k and t==s); x.plot([q[0] for q in d],[q[1] for q in d],color=c,marker=mk,ms=7,lw=2,mec="white",mew=1,label=n)
        for q in d: x.annotate(str(q[2]),(q[0],q[1]),textcoords="offset points",xytext=(0,dy),ha="center",fontsize=8,color="#666666")
    x.set_xscale("log"); x.invert_xaxis(); x.set_ylim(.9,2.1); x.grid(color="#e4e4e4",lw=.6); x.set_axisbelow(True); [x.spines[q].set_visible(False) for q in("top","right")]
    x.set_title(f"{s} pipeline stages",loc="left",fontsize=10); x.set_xlabel("Undecided rate, worst case measured (%)")
ax[0].set_ylabel("Area × time, ordinary = 1"); ax[0].legend(frameon=False,loc="upper left")
fig.text(.01,.01,"Best point of each window (label: bits). bf16, 8 products per clock step. Nangate45, typical corner, estimates after placement. Wrong answers among the decided ones: 0.",fontsize=7.5,color="#666666")
fig.tight_layout(rect=(0,.04,1,1)); fig.savefig(a[4]+".pdf",dpi=300); fig.savefig(a[4]+".png",dpi=110); plt.rcParams["svg.fonttype"]="none"; fig.savefig(a[4]+".svg"); print("PLOT_DONE")
