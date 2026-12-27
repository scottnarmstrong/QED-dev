from fractions import Fraction as Fr
from flint import nmod_poly,nmod
q=32749; PT=(0,1,2,4,16)
def digits(vals,k0,ms):
    """vals[i]=sum_{k>=k0} (m_i q)^k x_k (X numbers) -> list of (x_k mod q^e, e)"""
    M=len(vals); a=min(min(x.a for x in vals)-k0,M); Q=q**a
    y=[(x.u*q**(x.v-k0) if x.u else 0)*pow(m,-k0,Q)%Q for m,x in zip(ms,vals)]
    c=y[:]
    for j in range(1,M):
        for i in range(M-1,j-1,-1): c[i]=(c[i]-c[i-1])*pow(ms[i]-ms[i-j],-1,Q)%Q
    p=[0]
    for i in range(M-1,-1,-1): p=[((p[k-1] if k else 0)-ms[i]*(p[k] if k<len(p) else 0))%Q for k in range(len(p)+1)]; p[0]=(p[0]+c[i])%Q
    o=[]
    for k in range(M):
        if k>=a: break
        assert p[k]%q**k==0,('digit',k); o.append((p[k]//q**k,a-k))
    return o
def rat(a,Q):
    r0,r1,t0,t1=Q,a%Q,0,1
    while 2*r1*r1>Q: w=r0//r1;r0,r1,t0,t1=r1,r0-w*r1,t1,t0-w*t1
    return Fr(r1,t1)
def ratT(xs,ys,e,stat=None):
    """ys mod q^e at the integers xs -> (numerator coefficients as Fractions, {point:mult})"""
    if not any(ys): return None
    y1=[y%q for y in ys]
    # rational function modulo q
    M=nmod_poly([1],q);f=nmod_poly([0],q)
    for x,y in zip(xs,y1): r=(nmod(y,q)-f(nmod(x,q)))/M(nmod(x,q));f=f+M*nmod_poly([int(r)],q);M=M*nmod_poly([-x%q,1],q)
    r0,r1,t0,t1=M,f,nmod_poly([0],q),nmod_poly([1],q);best=None
    while True:
        cand=(max(r1.degree(),0)+t1.degree(),r1,t1)
        if best is None or cand[0]<best[0]:best=cand
        if r1.degree()<0 or r1.degree()+t1.degree()==0 and False:break
        w=r0//r1;r0,r1=r1,r0-w*r1;t0,t1=t1,t0-w*t1
    n=len(xs); assert best[0]<=n-3,('degree',best[0],n)
    d=best[2];den={}
    for z in PT:
        while d.degree()>0 and int(d(nmod(z,q)))==0: d=d//nmod_poly([-z%q,1],q);den[z]=den.get(z,0)+1
    assert d.degree()==0,('other factor',[int(c) for c in d.coeffs()])
    Q=q**e; c=[]
    for x,y in zip(xs,ys):
        for z,m in den.items(): y=y*(x-z)**m%Q
        c.append(y)
    for j in range(1,n):
        for i in range(n-1,j-1,-1): c[i]=(c[i]-c[i-1])*pow(xs[i]-xs[i-j],-1,Q)%Q
    dg=max(i for i in range(n) if c[i]); assert dg<n-1,('numerator',dg)
    p=[0]
    for i in range(dg,-1,-1): p=[((p[k-1] if k else 0)-xs[i]*(p[k] if k<len(p) else 0))%Q for k in range(len(p)+1)]; p[0]=(p[0]+c[i])%Q
    while p and p[-1]==0: p.pop()
    r=[rat(x,Q) if x else Fr(0) for x in p]
    if stat is not None:
        for x in r: stat.append((max(abs(x.numerator),x.denominator).bit_length(),e))
    return r,den
