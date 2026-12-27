"""Start values at s = 0 for the three systems (start1/2/3)."""
import store
from inspectde import *
from vac import atzero
def boundary(L,report=False):
    M=Model(L);Z=Solver(Model(L,True))
    t,A=get(L);out={}
    for i in A:
        k,e=atzero(M,i)
        n=sum(e)-len(M.sec[k].A)
        if report:print(desc(i),'-->',desc((k,e)),n)
    Z.base(2)
    if L==3:
        for a in Z.M.S:
            for D in [3]:Z.gen(a.k,D,0)
    for i in A:
        r,h=Z.reduce({atzero(M,i):one})
        if report:print(desc(i),fmt(r),h.factor())
        out[i]=dump((r,h))
    store.dump(out,open('start%d.json'%L,'w'))
if __name__=='__main__':
    for L in (1,2,3):boundary(L,True)
