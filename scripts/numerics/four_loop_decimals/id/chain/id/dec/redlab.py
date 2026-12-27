"""Reduces the 36 convergent labels to the master integrals (conv36)."""
import sys,json,store,os; sys.dont_write_bytecode=True
A='@W@/id/ibp3'; os.chdir(A); sys.path.insert(0,A)
from fast import *
L=json.load(open('@W@/id/dec/par/system36.json'))['labels']
M=Model(3); Z=make(M)
for k in [1,6,43,15]:
    for D in range(4): Z.gen(k,D,3-D)
for k in sorted({k for k,e in L}|{0,2,7,1,3,4,5}):
    Z.gen(k,3,0)
    if sum(e>0 for e in M.sec[k].b)<=5: Z.gen(k,2,1)
    if sum(e>0 for e in M.sec[k].b)<=4: Z.gen(k,4,0)
ms=set(store.load(open('de3a.json','r'))[1]); out=[]
for k,e in L:
    i=(k,tuple(e)); r,h=Z.reduce({i:one},1); assert set(r)<=ms,(i,[desc(j) for j in r if j not in ms])
    out.append((i,dump((r,h)))); info(desc(i),len(r),max(len(x.to_dict()) for x in r.values()))
store.dump(out,open('@W@/id/dec/conv36.json','w'))
