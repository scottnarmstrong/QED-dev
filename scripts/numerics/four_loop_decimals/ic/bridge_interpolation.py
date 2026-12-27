"""Solution on a given support and rational reconstruction modulo a prime."""
from bridge_points import *
from flint import nmod_poly
def solve_sup(sup,K,L,target=None,extra=12):
    rows=[];rhs=[]
    for _ in range(len(sup)+extra):
        a,d,q=point(K,L)
        A0,B0,M1,M2,der=wtot(a,d,q,K,L,0)
        rows.append(basis_eval(a,d,q,K,L,der,sup)); rhs.append((A0+B0+M1+M2)%p)
    s,rk=solve(rows,rhs)
    return s,rk
def ratrec(xs,ys):
    # rational reconstruction: minimal deg num+den
    n=len(xs)
    m=nmod_poly([1],p)
    for x in xs: m*=nmod_poly([(-x)%p,1],p)
    # lagrange
    f=nmod_poly([0],p)
    for x,y in zip(xs,ys):
        q=m//nmod_poly([(-x)%p,1],p); f+=q*nmod_poly([y*inv(int(q(x)))%p],p)
    r0,r1=m,f; t0,t1=nmod_poly([0],p),nmod_poly([1],p); best=None
    while True:
        dn=max(r1.degree(),0)+max(t1.degree(),0)
        if best is None or dn<best[0]: best=(dn,r1,t1)
        if r1.degree()<=0: break
        q=r0//r1; r0,r1=r1,r0-q*r1; t0,t1=t1,t0-q*t1
    dn,a,b=best; g=a.gcd(b) if a!=0 else b; a//=g;b//=g
    c=nmod_poly([inv(int(b[b.degree()]))],p)
    return a*c,b*c,dn
def small(x):
    # rational number small rep
    r0,r1,t0,t1=p,x%p,0,1
    while r1*r1>p//4: 
        q=r0//r1; r0,r1=r1,r0-q*r1; t0,t1=t1,t0-q*t1
    if t1<0: r1,t1=-r1,-t1
    return f"{r1}/{t1}" if t1!=1 else str(r1)
def degs(sup,npt=26,verbose=True):
    L=random.randrange(p); xs=[random.randrange(p) for _ in range(npt)]
    S=[solve_sup(sup,x,L) for x in xs]
    if any(s[0] is None for s in S) : print('infeasible',[s[1] for s in S][:3]); return
    print('rank',S[0][1],len(sup))
    dK=[ratrec(xs,[s[0][i] for s in S]) for i in range(len(sup))]
    K=random.randrange(p); S=[solve_sup(sup,K,x) for x in xs]
    dL=[ratrec(xs,[s[0][i] for s in S]) for i in range(len(sup))]
    for m,a,b in zip(sup,dK,dL):
        print(m,'K',(a[0].degree(),a[1].degree()), 'L',(b[0].degree(),b[1].degree()))
    return dK,dL
