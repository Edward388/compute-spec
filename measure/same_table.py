"""Not-sure rates per design from logs of same.py: python3 same_table.py FILE   (columns: block size, model, seed)"""
import re,sys
def load(f):
    T={};m=None
    for l in open(f):
        if l.startswith('MODEL'):
            p=l.split();m=(int(p[p.index('block')+1]),p[1].split('-')[1]+'s'+p[3])
        elif l.startswith('SAME ') and '|' in l:
            k,v=l[5:].split('|');v=v.split();T.setdefault(k.strip(),{})[m]=(float(v[0]),int(v[1]),int(v[2]))
    return T,sorted({x for v in T.values() for x in v})
if __name__=="__main__":
    T,ms=load(sys.argv[1]);print(ms)
    print('designs',len(T),'wrong answers',sum(x[1] for v in T.values() for x in v.values()),'bounds violated',sum(x[2] for v in T.values() for x in v.values()))
    for k,v in T.items():
        if re.search(r'(24|28|30|32|34|36|38|40) (one flag|circuit|flag on|none)',k) or k.startswith('soft'): print(k,[round(v[x][0],3) if x in v else None for x in ms])
