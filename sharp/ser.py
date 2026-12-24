"""Laurent series mod p along rays; terms = (sign, polynomial in w1,x1,w2,x2,i,j, set of delta kept in b, explicit delta powers handled through w,x)"""
import itertools,random
P=(1<<61)-1; K=int(__import__("os").environ.get("SK","10"))
iv=lambda a:pow(a%P,P-2,P)
class S:
    __slots__=('o','c')
    def __init__(s,o,c):
        i=0
        while i<len(c) and c[i]==0: i+=1
        s.o=o+i; s.c=(c[i:]+[0]*i)[:K]; 
        if i==len(c): s.o=10**6; s.c=[0]*K
    def __mul__(a,b):
        if a.o>10**5 or b.o>10**5: return ZERO
        r=[0]*K
        for i,x in enumerate(a.c):
            if x:
                for j in range(K-i): r[i+j]+=x*b.c[j]
        return S(a.o+b.o,[z%P for z in r])
    def __add__(a,b):
        if a.o>b.o: a,b=b,a
        d=b.o-a.o
        if d>=K: return a
        r=a.c[:]
        for i in range(K-d): r[i+d]=(r[i+d]+b.c[i])%P
        return S(a.o,r)
    def scale(a,k): return S(a.o,[x*k%P for x in a.c])
    def inv(a):
        i0=iv(a.c[0]); r=[i0]
        for k in range(1,K): r.append(-i0*sum(a.c[j]*r[k-j] for j in range(1,k+1))%P)
        return S(-a.o,r)
ZERO=S.__new__(S); ZERO.o=10**6; ZERO.c=[0]*K
def m(o,c): return S(o,[c%P]+[0]*(K-1))
ONEs=m(0,1)
def expm(phi):   # exp(-phi), phi.o>0
    r=ONEs; t=ONEs; 
    for k in range(1,K):
        t=(t*phi).scale(-iv(k)); 
        if t.o>=K: break
        r=r+t
    return r
# outer Gaussian means of D0^i D3^j: polynomials in r=1/W0, y=b/W0 (vector p^2=-1)
_o={}
def outer(i,j):
    if (i,j) in _o: return _o[i,j]
    # variables: z.z, z.p ; k=y p+z ; D0=zz+2y zp - y^2 ; D3= zz+2y zp - y^2 -2 zp +2y ; <z z>=r/2, d=4
    from fractions import Fraction as Q
    from functools import lru_cache
    def mul(a,b):
        t={}
        for k,v in a.items():
            for l,u in b.items(): q=tuple(x+y for x,y in zip(k,l)); t[q]=t.get(q,0)+v*u
        return t
    a={(1,0,0,0):1,(0,1,0,1):2,(0,0,0,2):-1}; b={(1,0,0,0):1,(0,1,0,1):2,(0,0,0,2):-1,(0,1,0,0):-2,(0,0,0,1):2}   # (zz,zp,r,y)
    t={(0,0,0,0):1}
    for _ in range(i): t=mul(t,a)
    for _ in range(j): t=mul(t,b)
    def E(n,l):    # <zz^n zp^l> as (coef, power of r)
        if l%2: return 0
        c=Q(1); L=l
        while L: c*=Q(1,2)*(L-1)*(-1) if n==0 else 1; 
        return c
    def mean(n,l):
        if l%2: return Q(0)
        if l==0: return Q(1) if n==0 else Q(1,2)*(4+2*(n-1))*mean(n-1,0)
        # take one z.p : (r/2)[ 2n zz^(n-1) zp^l + (l-1) p^2 zz^n zp^(l-2) ]
        return Q(1,2)*((2*n*mean(n-1,l) if n else 0)-(l-1)*mean(n,l-2))
    r={}
    for (n,l,_,y),v in t.items():
        q=mean(n,l)
        if q and v: kk=(n+l//2,y); assert l%2==0; r[kk]=r.get(kk,0)+v*q
    _o[i,j]={k:int(v.numerator)*iv(int(v.denominator))%P for k,v in r.items() if v}; return _o[i,j]
def pows(x,n):
    r=[ONEs]
    for _ in range(n): r.append(r[-1]*x)
    return r
class Ray:
    def __init__(s,w,al,nb):
        """w,al dict: 0,3 and (1,4),(2,5)"""
        s.a={l:m(w[l],al[l]) for l in w}; s.nb=nb; s.w=[];s.x=[];s.d=[];s.e=[]
        for g,e in ((1,4),(2,5))[:nb]:
            W=(s.a[g]+s.a[e]).inv(); x=s.a[e]*W; s.w.append(W); s.x.append(x); s.d.append(s.a[g]*x); s.e.append(s.a[e]*x)
        s.pw=[pows(z,14) for p in zip(s.w,s.x) for z in p]; s.dp=[pows(z,6) for z in s.d]; s.out={}
    def outerdata(s,keep):
        if keep not in s.out:
            b=s.a[3]
            for j in keep: b=b+s.d[j]
            r=(s.a[0]+b).inv(); y=b*r; ph=b*y
            for e in s.e: ph=ph+e
            s.out[keep]=(pows(r,14),pows(y,28),ph,{})
        return s.out[keep]
    def poly(s,p,keep):
        """p: dict (w1,x1,w2,x2,i,j[,d1,d2]) -> coefficient mod P"""
        rp,yp,ph,mm=s.outerdata(keep); tot=ZERO; gr={}
        for k,c in p.items(): gr.setdefault(k[4:6],[]).append((k,c))
        for ij,l in gr.items():
            if ij not in mm:
                t=ZERO
                for (n,y),c in outer(*ij).items(): t=t+(rp[n]*yp[y]).scale(c)
                mm[ij]=t
            u=ZERO
            for k,c in l:
                t=s.pw[0][k[0]]*s.pw[1][k[1]]
                if s.nb>1: t=t*s.pw[2][k[2]]*s.pw[3][k[3]]
                for q,dd in enumerate(k[6:]):
                    if dd: t=t*s.dp[q][dd]
                u=u+t.scale(c)
            tot=tot+u*mm[ij]
        tot=tot*rp[2]
        for W in s.w: tot=tot*W*W
        return tot,ph
def num(p):
    r={}
    for k,v in p.items(): r[k]=int(v.numerator)*iv(int(v.denominator))%P
    return r
def order(terms,w,al,nb,nu):
    """terms: list of (name, sign, poly mod P, keep, uv) with uv = None or function(ray)->(series,phi)"""
    R=Ray(w,al,nb); grp={}; rawo=10**6
    mw=sum(nu[l]*w[l] for l in w)
    for nm,sg,p,keep in terms:
        if callable(p): v,ph=p(R)
        else: v,ph=R.poly(p,keep)
        if ph.o<0: continue
        c0=ph.c[0] if ph.o==0 else 0
        v=v*expm(S(0,[0]+ph.c[1:]) if ph.o==0 else ph); rawo=min(rawo,v.o); v=v.scale(sg%P); grp[c0]=grp.get(c0,ZERO)+v
    return min([v.o for v in grp.values()]+[10**6])+mw,rawo+mw
def phis(terms,w,al,nb):
    R=Ray(w,al,nb); return {R.outerdata(k)[2].o for k in {t[3] for t in terms}}
