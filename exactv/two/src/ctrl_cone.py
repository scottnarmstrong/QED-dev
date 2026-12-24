"""controls: remove a cone, duplicate a cone, alter a ray, swap a ray in a cone, replace or alter a polynomial, wrong group"""
from cone import *
import copy
x=sys.argv[1]; N=int(sys.argv[2]); rnd=random.Random(1); J,R,C=load(x); n=len(J['nu']); fac=[facets(R,c,n) for c in C]; out=collections.OrderedDict()
def rec(k,hit): a=out.setdefault(k,[0,0]); a[0]+=bool(hit); a[1]+=1
for _ in range(N):
    i=rnd.randrange(len(C)); rec('cone removed: cover',cover(R,n,C[:i]+C[i+1:],fac[:i]+fac[i+1:])[0]); rec('cone doubled: cover',cover(R,n,C+[C[i]],fac+[fac[i]])[0])
for _ in range(N):
    r=rnd.randrange(len(R)); v=list(R[r]); v[rnd.randrange(n)]+=rnd.choice((-1,1)); R2=R[:r]+[tuple(v)]+R[r+1:]; idx=[i for i,c in enumerate(C) if r in c]
    geo=False; f2=list(fac)
    for i in idx:
        F=facets(R2,C[i],n); f2[i]=F or []; geo|=not F or not verify_facets(R2,C[i],F,n)
    cov=cover(R2,n,C,f2)[0] if all(f2) else ['degenerate']; b,_,td=checkF(J,R2,[C[i] for i in idx]); b.pop('unused rays',None)
    rec('ray +-1 in one entry: exported ray table',td); rec('ray +-1: cover or facets',cov or geo); rec('ray +-1: (a)-(d) with recomputed tables, old classes',b)
for _ in range(N):
    i=rnd.randrange(len(C)); c=list(C[i]); q=rnd.choice([r for r in range(len(R)) if r not in c]); c[rnd.randrange(len(c))]=q; c=tuple(sorted(c)); C2=C[:i]+[c]+C[i+1:]; F=facets(R,c,n); rec('one ray of one cone exchanged: cover',not F or cover(R,n,C2,fac[:i]+[F]+fac[i+1:])[0]); b,_,_=checkF(J,R,[c]); b.pop('unused rays',None); rec('one ray of one cone exchanged: (a)-(d)',b)
for q in range(len(J['P'])):
    p=J['P'][q]
    for kind in ('replaced','monomial added','monomial dropped'):
        K=dict(J); e=[0]*n; f=[0]*n; e[rnd.randrange(n)]=1; f[rnd.randrange(n)]=2
        if kind=='replaced': new=[[e,1],[f,1]]
        elif kind=='monomial added': m=list(rnd.choice(p)[0]); a,b=rnd.sample(range(n),2); m[a]+=1; m[b]=max(0,m[b]-1); new=p+[[m,1]]
        else:
            if len(p)<2: continue
            t=rnd.randrange(len(p)); new=p[:t]+p[t+1:]
        K['P']=J['P'][:q]+[new]+J['P'][q+1:]; b,_,td=checkF(K,R,C); rec('polynomial %s: tables'%kind,td); rec('polynomial %s: (a) alone'%kind,b.get('a')); rec('polynomial %s: (a)-(d)'%kind,b)
print('f3'+x,*['%s %d/%d'%(k,*v) for k,v in out.items()],sep='\n  ')
