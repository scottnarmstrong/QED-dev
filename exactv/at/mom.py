"""Collected momentum numerators and their Gaussian mean in atoms.
Momentum ring: z00 z01 z02 z11 z12 z22 (k_a.k_b), w0 w1 w2 (k_a.p), d ; p^2=-1.  D_i=(V_i.(k,p))^2+m_i^2."""
import pickle
from flint import fmpq_mpoly_ctx,Ordering,fmpq
Mz=fmpq_mpoly_ctx.get(['z00','z01','z02','z11','z12','z22','w0','w1','w2','d'],Ordering.degrevlex); G=Mz.gens(); dM=G[9]
IX={(0,0):0,(0,1):1,(0,2):2,(1,1):3,(1,2):4,(2,2):5}
ix=lambda a,b:IX[(min(a,b),max(a,b))]
z=lambda a,b:G[ix(a,b)]
w=lambda a:G[6+a]
def Dpol(V,m2):
    r=Mz.constant(m2-V[3]**2)
    for a in range(3):
        r=r+2*V[a]*V[3]*w(a)
        for b in range(3): r=r+V[a]*V[b]*z(a,b)
    return r
def collect(fam):
    D=[Dpol(v,m) for v,m in zip(fam['V'],fam['m2'])]; pw=[[Mz.constant(1)] for _ in D]
    tot=Mz.constant(0)
    for a,c in fam['T']:
        t=sum((fmpq(x.numerator,x.denominator)*dM**k for k,x in enumerate(c)),Mz.constant(0))
        for i,n in enumerate(a):
            while len(pw[i])<=n: pw[i].append(pw[i][-1]*D[i])
            if n: t=t*pw[i][n]
        tot=tot+t
    return tot
def deg(e,W):   # weight of a monomial, W=(weights of k0,k1,k2)
    return sum(n*(W[a]+W[b]) for (a,b),n in zip(IX,e[:6]))+sum(n*W[a] for a,n in enumerate(e[6:9]))
def parts(P,W):
    r={}
    for e,c in P.to_dict().items(): r.setdefault(deg(e,W),{})[e]=c
    return {k:Mz.from_dict(v) for k,v in r.items()}
FX=lambda x:pickle.load(open('../gx/fam_%s.pkl'%x,'rb'))
if __name__=='__main__':
    import sys
    for x in sys.argv[1:]:
        F=FX(x); N=collect(F['f']); ms={tuple(e[:9]) for e in N.to_dict()}
        print('f3'+x,'labels',len(F['f']['T']),'collected momentum monomials',len(ms),'with d-powers',len(N),'nu',F['f']['nu'])
        for W in ((0,0,1),(0,1,0),(1,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)): print('  degree in',W,{k:len(v) for k,v in sorted(parts(N,W).items())})
        if 'fI' in F: NI=collect(F['fI']); print('  insertion fI: collected',len({tuple(e[:9]) for e in NI.to_dict()}),'nu',F['fI']['nu'],'V',F['fI']['V'][:7],[ (W,sorted(parts(NI,W))) for W in ((1,0,0),(0,1,0),(0,0,1),(1,1,0))])
