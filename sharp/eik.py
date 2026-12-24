"""Soft functions of the D faces = leading soft limit of the lift of plain labels (eikonal Gaussian), with coefficients; compared with the F1 two-soft faces."""
from fac import *
from softC import lsolve
def eik(lab,nu,vg,al):
    """lift of prod D^-lab with parent nu, leading soft order. lab,nu: dict line->power; vg: electron line -> tuple of photon lines it carries; photon powers equal the parent"""
    m={e:2*sum(sum(al[x] for x in vg if g in vg[x])*iv(al[g]) for g in vg[e])%PP for e in vg}
    c={(e,h):-2*sum(iv(al[g]) for g in vg[e] if g in vg[h])%PP for e in vg for h in vg}
    es=sum(([e]*(nu[e]-lab[e]) for e in vg),[])
    def E(L):
        if not L: return 1
        e,r=L[0],L[1:]; t=m[e]*E(r)
        for i in range(len(r)): t+=c[e,r[i]]*E(r[:i]+r[i+1:])
        return t%PP
    g_=1
    for g in {g for e in vg for g in vg[e]}: g_=g_*al[g]%PP
    return E(es)*iv(g_*g_)%PP
FACT=[1,1,2,6]
def rr(v):
    for q in range(1,2000):
        z=v*q%PP; z=z-PP if z>PP//2 else z
        if abs(z)<10**7: return f'{z}/{q}'
    return '?'
def three(x,k,inner,vg,labs):
    f=F_.setdefault(x,Fam(x)); M,pr,pb,rest=table(f,els(f)[k],inner,2,10,seed=4); T=M[0]; nu={e:f.nu[e] for e in vg}
    G=[[eik(l,nu,vg,p_) for l in labs]+[t] for p_,t in zip(pr,T)]; s,ok,r=lsolve(G)
    c=[s.get(i,0) for i in range(len(labs))]; ref=next(v for v in c if v); 
    print('f3'+x,k,'parent',nu,'spanned by labels',ok,'| ratios',[rr(v*iv(ref)%PP) for v in c],labs,flush=True)
    # absolute: divide by the same inner function (block point 0) of the family's inner block, normalised by F2_1 labels is common (section 6)
    return c,pb[0]
if __name__=='__main__':
    N3={3:(0,),4:(0,1)}
    three('j','D',(2,5),N3,[{3:2,4:2},{3:3,4:1},{3:1,4:3}])
    three('g','D',(2,5),{3:(0,),4:(0,1),6:(1,)},[{3:1,4:2,6:1},{3:2,4:1,6:1},{3:1,4:1,6:2}])
    three('b','D',(2,6),{3:(0,),4:(0,1),5:(1,)},[{3:1,4:1,5:2},{3:1,4:2,5:1},{3:2,4:1,5:1}])
    three('h','D',(2,5),N3,[{3:3,4:1},{3:2,4:2}]); three('h','E',(1,4),{3:(0,),5:(0,2)},[{3:3,5:1},{3:2,5:2}])
