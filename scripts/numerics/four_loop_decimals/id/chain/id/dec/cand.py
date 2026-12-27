"""Convergent labels without numerators and their reductions (cand)."""
import sys,json,store,os,itertools,subprocess; sys.dont_write_bytecode=True
B='@W@/id/dec/'
os.chdir(B+'poles'); sys.path.insert(0,B+'poles'); sys.argv=['x']
import pol
from pol import Fm,sec
A='@W@/id/ibp3'; os.chdir(A); sys.path.insert(0,A)
from fast import *
used=json.load(open(B+'par/system36.json'))['labels']; S=sorted({k for k,e in used}|{41,42,40,38,31,33,23,22,28,29,30,32,24,8,9})
cand=[]
for k in S:
    t=len(sec[k]['A']); Fk=Fm(k); mxd={3:4,4:4,5:3,6:2,7:1,8:1}[t]
    for D in range(mxd+1):
        for v in basisrem(t,D):
            e=tuple(1+x for x in v)+(0,)*(9-t); SS,te=Fk.terms(e); rows,inc,E,BB,_=Fk.sector(SS)
            if min(sum(p*q for p,q in zip(mu,nu))-m*(2+kk) for mu,m in rows for nu,kk in te)>=1: cand.append((k,e))
print('candidates',len(cand),Counter(k for k,e in cand),flush=True)
M=Model(3); Z=make(M)
for k in [1,6,43,15]:
    for D in range(4): Z.gen(k,D,3-D)
for k in S+[0,1,2,3,4,5,6,7]:
    t=len(sec[k]['A'])
    if t<=6: Z.gen(k,3,0)
    if t<=5: Z.gen(k,2,1)
    if t<=4: Z.gen(k,4,0)
ms=set(store.load(open('de3a.json','r'))[1]); out=[]; miss=0
for i in cand:
    if len(sec[i[0]]['A'])>=5 or 1:
        m=Z.rest({i:one}) if False else None
    r,h=Z.reduce({i:one},1)
    if not set(r)<=ms: miss+=1; continue
    out.append((i,dump((r,h))))
store.dump(out,open(B+'cand.json','w')); info('reduced',len(out),'not reduced',miss,Counter(i[0] for i,_ in out))
