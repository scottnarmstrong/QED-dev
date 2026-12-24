from uf import *
from fractions import Fraction as Fr
def rank(rows,n):
    B=[]
    for r in rows:
        r=[Fr(z) for z in r]
        for q in B:
            c=next(i for i in range(n) if q[i])
            if r[c]: k=r[c]/q[c]; r=[a-k*b for a,b in zip(r,q)]
        if any(r): B.append(r)
    return len(B)
dot=lambda a,b:sum(x*y for x,y in zip(a,b)); mn=lambda P,v:min(dot(e,v) for e in P)
def isray(ps,v,n):
    rows=[]
    for p in ps:
        m=mn(p,v); T=[e for e in p if dot(e,v)==m]; rows+=[tuple(a-b for a,b in zip(e,T[0])) for e in T[1:]]
    return rank(rows,n)==n-1
if __name__=='__main__':
  for x in PH:
    n,L,U,F,mult=fam(x); Ul=list(U);UF=Ul+list(F); one=(1,)*n
    rd=lambda k:[tuple(map(int,l.split())) for l in open(f'{x}_{k}.rays') if l.strip()]
    unc,cut=rd('unc'),rd('cut'); cu=[[(0,)*n,tuple(int(i==l) for i in range(n))] for l in range(L)]
    assert all(isray([Ul,UF],v,n) for v in unc) and all(isray(cu+[Ul,UF],v,n) for v in cut) and set(unc)<=set(cut)
    h=lambda v:mn(Ul,v); f=lambda v:mn(F,v); pol=lambda v:f(v)>=h(v)
    Pu=[v for v in unc if pol(v)]; Pc=[v for v in cut if pol(v)]
    conn=rank([tuple(a-b for a,b in zip(e,Ul[0])) for e in Ul],n)==n-1
    N=len(Ul); b=[Fr(sum(e[i] for e in Ul),N) for i in range(n)]
    dom=all(dot(b,v)>min(h(v),f(v)) or v==one for v in cut)
    onlyUF=[v for v in unc if isray([UF],v,n)]
    print(f'== {x}: lines {n} (photons 0..{L-1}), matroid connected {conn}, base point strict on all rays {dom}')
    print('   uncut: rays',len(unc),'polar',len(Pu),'one sign',all(min(v)>=0 or max(v)<=0 for v in Pu),'max|h|',max(abs(h(v)) for v in Pu),'h=0:',[v for v in Pu if h(v)==0])
    print('   rays of U+F alone',len(onlyUF),'polar',sum(map(pol,onlyUF)),'| nonpolar with (f,h):',[(v,f(v),h(v)) for v in onlyUF if not pol(v)])
    add=[v for v in Pc if v not in Pu]; H=[v for v in Pc if h(v)==0 and v not in Pu]
    print('   cut: polar',len(Pc),'added',len(add),'| added h=0:',[(v) for v in H],'| of these with a negative entry:',[v for v in H if min(v)<0],'| max|h|',max(abs(h(v)) for v in Pc))
    print('   added, mixed signs:',[(v,h(v)) for v in add if min(v)<0<max(v)][:40])
    R=[v for v in Pc if not any(v[:L])]; print('   polar cut rays with all photon entries 0:',R)
