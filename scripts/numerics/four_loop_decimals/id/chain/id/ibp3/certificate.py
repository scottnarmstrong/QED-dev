"""Selects the relations actually used; "write" writes polarization1/2/3.json."""
from fast import *
from json_input import raw
from vac import atzero
import json
def inputs(L,vac):
    t,A,F=raw(L)
    M=Model(L)
    if vac:
        return Model(L,True),[(({atzero(M,i):one},1),F[i]) for i in A]
    return M,[(tracevec(M),t)]+[(M.de(i),A[i]) for i in A]
def check(actual,expected):
    r,h=actual
    v,b=expected
    assert h and b and r.keys()==v.keys()
    assert all(x*b==v[j]*h for j,x in r.items())
def makecert(L,vac):
    M,targets=inputs(L,vac)
    if vac:
        Z=Solver(M);Z.base(2)
        if L==3:
            for a in M.S:Z.gen(a.k,3,0)
    elif L<3:
        Z=Solver(M);Z.base(1)
    else:
        Z=make(M)
        for k in [1,6,43,15]:
            for D in range(4):Z.gen(k,D,3-D)
    for t,a in targets:check(Z.reduce(*t),a)
    pivots=getattr(Z,'local',Z.full)
    ids={i:n for n,i in enumerate(pivots)}
    cert=[]
    for i in pivots:
        r,deps=Z.src[i]
        cert.append([i,Z.ref[id(r)],[ids[j] for j in deps]])
    info(L,vac,'selected',len(cert),'eliminations',sum(len(row[2]) for row in cert))
    return cert
def replay(L,vac,rows):
    M,targets=inputs(L,vac)
    Z=Solver(M)
    seeds=defaultdict(dict)
    for n,(_,ref,_) in enumerate(rows):
        k,D,U,j=ref
        seeds[k,D,U].setdefault(j,[]).append(n)
    src={}
    for tag,T in seeds.items():
        for j,r in enumerate(M.eqs(*tag)):
            for n in T.get(j,[]):src[n]=r
    order=[]
    for n,((k,e),ref,deps) in enumerate(rows):
        i=(k,tuple(e));r=src[n]
        for a in deps:
            j=order[a]
            r=elim(r,j,Z.full[j])
        assert i not in Z.full and r[i] and max(r,key=Z.key)==i
        Z.full[i]=r;Z.src[i]=None;order.append(i)
    for t,a in targets:check(Z.reduce(*t),a)
    info(L,vac,len(rows),len(targets),'checked')
if __name__=='__main__':
    for L in range(1,4):
        for vac in (False,True):
            path=('vacuum' if vac else 'polarization')+str(L)+'.json'
            if 'write' in sys.argv:
                with open(path,'w') as f:json.dump(makecert(L,vac),f,separators=(',',':'))
            else:replay(L,vac,json.load(open(path)))
