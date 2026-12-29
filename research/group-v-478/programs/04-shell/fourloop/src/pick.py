"""choose single dependent relations with short lists that span all relations between the functions; writes w/hid.U and w/hid.d"""
import sys; sys.path.insert(0,'src'); from rdbin import rd
from collections import Counter,defaultdict
P=2**61-1; ms,R=rd('w/ds.bin'); cl=defaultdict(list)
for l in open('w/ds.d.list'): t=l.split(None,1); cl[int(t[0])].append(t[1].strip())
piv={}; pick=[]
for t in sorted((t for t in cl if t in R and R[t]),key=lambda t:(len(cl[t]),t)):
    v={k:x[2] for k,x in R[t].items()}
    if 0 in v: print('other labels',t); continue
    while v:
        j=min(v)
        if j in piv:
            c=v[j]
            for k,x in piv[j].items():
                y=(v.get(k,0)-c*x)%P
                if y: v[k]=y
                else: v.pop(k,None)
        else: c=pow(v[j],-1,P); piv[j]={k:x*c%P for k,x in v.items()}; pick.append(t); break
print('picked',len(pick),[(t,len(cl[t]),len(R[t])) for t in pick])
seen=set(); o=open('w/hid.U','w')
for t in pick:
    for x in cl[t]:
        if x not in seen: seen.add(x); print('U',x,file=o)
s=set(pick)
with open('w/hid.d','w') as o:
    for l in open('w/ds.d'):
        if int(l.split(None,1)[0]) in s: o.write(l)
