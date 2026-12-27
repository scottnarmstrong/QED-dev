import sys; 
from blocks import *; from gauge import *; import itertools
O,F,Pr=loadF('high'); A=matrix(F,Pr); B=[('b21',0),('b14',0),('b7',0),('b4',0),('b3',0)]; H=fmpq(1,2)
def info(s): return {('oo' if k=='oo' else PT[k]):str(resmat(s,B,k).charpoly().factor()[1]) for k in (0,3,4,'oo')}
def start():
    s=Sys({(i,j):x for (i,j),x in A.items() if i in B and j in B},B); s.scale(B[0],(0,0,0,1,-1)); return s
from collections import Counter
sols=[]
for order in itertools.permutations([(4,-1,3,None),('oo',1,3,None),('oo',1,3,None)]):
    for bs in set(itertools.permutations([fmpq(1),H,H])):
        for pk in itertools.product(range(2),repeat=3):
            s=start(); ok=True
            for (k1,a,k2,_),b,p in zip(order,bs,pk):
                if not balance(s,B,k1,a,k2,b,(p,0)): ok=False;break
            if ok:
                m=max(x.d[k] for r in s.A.values() for x in r.values() for k in range(5)); di=max(deginf(x) for r in s.A.values() for x in r.values())
                if m>1 or di>-1: continue
                e=sum(len(r) for r in s.A.values()); sols.append((e,str(order),str(bs),pk,str(info(s)),[[str(s.A[i].get(j,0)) for j in B] for i in B]))
sols.sort(key=lambda x:x[0]); print(len(sols))
for x in sols[:3]: print(x[0],x[1],x[2],x[3],x[4]); [print('   ',r) for r in x[5]]
