"""Supplement to conv.py: the lifted P terms.  Their single r-monomials are only log-convergent for a massless electron parameter -> infinity; after combining M_P over the common
denominator U^k V^kv the numerator is a polynomial in alpha (coefficients in Q[d]); every monomial of THAT is tested by itself on all lines of the arrangement."""
from conv import *; from n_dens import U as U5,z5,A as AA,a0,a1,a3,a4,a5,dd,one
from num2l import fmpq_mpoly_ctx,Ordering,fmpq
for key,n in((('j2','f2a'),5),(('j2','f2b'),4),(('y2','f2a'),5),(('y2','f2b'),4)):
    t={z['name']:z for z in parse()[key]}['P']; ix=list(range(n)); nu=np.array([t['nu'][k] for k in ['a0','a1','a3','a4','a5'] if k in t['nu']]); U_=U5 if n==5 else z5(U5); V=a1+a4
    Bq=dict(a0=a0,a1=a1,a3=a3,a4=a4,a5=a5,fmpq=fmpq); M=eval(ex(t['M']),dict(zip(VN+['d'],B.gens()),fmpq=fmpq)); nm={}
    for v,s in t['vars'].items(): x,y=ex(s).rsplit('/',1); nm[v]=(eval(x,Bq)*one,eval(y,Bq)*one)
    es=[(list(map(int,e)),c) for e,c in M.to_dict().items()]; isU=[v in nm and nm[v][1]==U_ for v in VN]
    ku=max(sum(e[i] for i in range(6) if isU[i]) for e,c in es); kv=max(sum(e[i] for i in range(6) if not isU[i]) for e,c in es); P=AA.constant(0)
    for e,c in es:
        m=dd**e[6]*c;u=ku;w=kv
        for i in range(6):
            if e[i]: m*=nm[VN[i]][0]**e[i]; u-=e[i]*isU[i]; w-=e[i]*(not isU[i])
        P+=m*U_**u*V**w
    for D_ in('U','V'):
        q=U_ if D_=='U' else V
        while (ku if D_=='U' else kv)>0:
            a,b=divmod(P,q)
            if b!=0: break
            P=a
            if D_=='U': ku-=1
            else: kv-=1
    mu=[tuple(int(e[i]) for i in ix) for e in U_.to_dict()]; mv=[tuple(int(e[i]) for i in ix) for e in V.to_dict()]
    NN={tuple(int(i==j) for i in range(n)) for j in range(n)}
    for G in(mu,mv):
        for x,y in itertools.combinations(G,2): NN.add(prim(np.array(x)-np.array(y)))
    R,tot=lines(NN,n); l1=np.abs(R).sum(1); od=lambda G:np.min(R@np.array(G).T,axis=1); ph=R[:,:2]
    for mode,ds,mn in(('R',(4.,),{e[:n] if n==5 else e[:4] for e in [tuple(int(z) for z in q) for q in P.compose(a0,a1,a3,a4,a5,AA.constant(4),ctx=AA).to_dict()]}),('Q',(4-1/3,4+1/3),{tuple(int(z) for z in q)[:n] for q in P.to_dict()}),('none',(4.,),{tuple(int(z) for z in q)[:n] for q in P.to_dict()})):
        w=np.where(ph>0,ph,50*-ph).sum(1) if mode=='R' else 5*np.abs(ph).sum(1) if mode=='Q' else 0
        w=w+50*np.maximum(0,-ph).sum(1); best=min((float(x),tuple(map(int,R[k]))) for d in ds for m in mn for z in [(R@nu+R@np.array(m)-ku*od(mu)-kv*od(mv)-d/2*od(mu)+w)/l1] for k in [int(np.argmin(z))] for x in [z[k]])
        print(key,'P combined: monomials',len(mn),'denominator U^%d V^%d'%(ku,kv),'directions',len(R),'mode',mode,'smallest margin',round(best[0],4),best[1],flush=True)
