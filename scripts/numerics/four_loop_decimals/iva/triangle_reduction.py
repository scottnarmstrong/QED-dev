"""Exact reduction of integrals of polynomial/D^n over the triangle to five basic integrals.

D = 1+s3 x y+s1 x z+s2 y z with z = 1-x-y; the basic integrals are C0, beta(s1), beta(s2), beta(s3)
and 1. The number type is generic. Writes no Lean file."""
from fractions import Fraction as Fr
def padd(p,q,c=1):
    r=dict(p)
    for k,v in q.items(): r[k]=r.get(k,0)+c*v
    return r
def pmul(p,q):
    r={}
    for (a,b),v in p.items():
        for (c,d),w in q.items(): r[a+c,b+d]=r.get((a+c,b+d),0)+v*w
    return r
def psc(p,c): return {k:v*c for k,v in p.items()}
def d(p,i):
    r={}
    for k,v in p.items():
        if k[i]:
            q=list(k); q[i]-=1; r[tuple(q)]=r.get(tuple(q),0)+v*k[i]
    return r
class Red:
    def __init__(s,s1,s2,s3,one=Fr(1)):
        s.S=(s1,s2,s3); s.one=one; half=one/2
        # D = 1 + s1 x + s2 y + (s3-s1-s2) xy - s1 x^2 - s2 y^2
        c=s3-s1-s2
        # grad: s1+c y-2 s1 x ; s2+c x-2 s2 y ; H=[[-2s1,c],[c,-2s2]]
        det=4*s1*s2-c*c
        s.H=[[-2*s2/det,-c/det],[-c/det,-2*s1/det]]
        s.rc=(-(s.H[0][0]*s1+s.H[0][1]*s2),-(s.H[1][0]*s1+s.H[1][1]*s2))
        s.Dc=1+(s1*s.rc[0]+s2*s.rc[1])/2
        X=s.rc
        # edges as (point p0, direction, normal*length, s)
        s.edges=[((0,1),(0,-1),(-1,0),s2),((0,0),(1,0),(0,-1),s1),((1,0),(-1,1),(1,1),s3)]
        s.memoE={}; s.half=half
    # result vectors: [C0,b1,b2,b3,1]
    def zero(s): return [0*s.one]*5
    def add(s,a,b,c=1): return [x+c*y for x,y in zip(a,b)]
    # one-dimensional: int t^k /E^n, n>=1, and int t^k ln E, t=r-1/2, E=1+s r(1-r)=Em - s t^2
    def e1(s,i,k,n):
        key=(i,k,n)
        if key in s.memoE: return s.memoE[key]
        sv=s.S[i]; Em=1+sv/4; h=s.half; bt=(h**(k+1)-(-h)**(k+1))   # [t^{k+1}] , E(ends)=1
        if k%2: r=(0*s.one,0*s.one)
        elif n==0: r=(0*s.one,bt/(k+1))
        elif n==1:
            if k==0: r=(s.one,0*s.one)
            else: a=s.e1(i,k-2,1); b=s.e1(i,k-2,0); r=((Em*a[0]-b[0])/sv,(Em*a[1]-b[1])/sv)
        elif n>1:
            # Em I_n[t^k] = I_{n-1}[t^k] + 1/(2(n-1)) (bt - (k+1) I_{n-1}[t^k])
            a=s.e1(i,k,n-1); c=s.one/(2*(n-1)); r=tuple((x*(1-c*(k+1))+c*(bt if j else 0))/Em for j,x in enumerate(a))
        else: # n=-1 : log ; (k+1) L[t^k] = bt ln1 - int t^{k+1} E'/E = 2 s int t^{k+2}/E
            a=s.e1(i,k+2,1); r=tuple(2*sv*x/(k+1) for x in a)
        s.memoE[key]=r; return r
    def bdry(s,p,vec,n):
        """oint p (vec.nu) * D^{-n} (n>=1), or * ln D (n=-1), p polynomial in u=r-rc, vec: pair of polys in u"""
        out=s.zero()
        for (p0,dr,nu,_),i in zip(s.edges,(1,0,2)):
            q=padd(psc(pmul(p,vec[0]),nu[0]*s.one),psc(pmul(p,vec[1]),nu[1]*s.one))
            # u = p0 + dr*(t+1/2) - rc
            a=[p0[j]+dr[j]*s.half-s.rc[j] for j in (0,1)]; pw=[[[s.one]],[[s.one]]]
            deg=max((max(k) for k in q),default=0)
            for j in (0,1):
                for _ in range(deg):
                    o=pw[j][-1]; nn=[0*s.one]*(len(o)+1)
                    for e,v in enumerate(o): nn[e]+=v*a[j]; nn[e+1]+=v*dr[j]
                    pw[j].append(nn)
            tot={}
            for (e,f),v in q.items():
                if v==0: continue
                for g,x in enumerate(pw[0][e]):
                    for h,y in enumerate(pw[1][f]): tot[g+h]=tot.get(g+h,0)+v*x*y
            for k,v in tot.items():
                if k%2==0:
                    r=s.e1(i,k,n); out[1+i]+=v*r[0]; out[4]+=v*r[1]
        return out
    U=({(1,0):1},{(0,1):1})
    def J(s,p,n):
        out=s.zero(); p={k:v for k,v in p.items() if v!=0}
        if not p: return out
        if n==0: # int p = sum hom parts oint/(k+2)
            for k in {a+b for a,b in p}:
                q={m:v for m,v in p.items() if sum(m)==k}; out=s.add(out,s.bd0(q),s.one/(k+2))
            return out
        if n>1:
            q=padd(psc(p,s.one),{k:v*(2+k[0]+k[1]) for k,v in p.items()},-s.one/(2*(n-1)))
            out=s.J(q,n-1); out=s.add(out,s.bdry(p,s.U,n-1),s.one/(2*(n-1)))
            return [x/s.Dc for x in out]
        for (a,b),v in p.items():
            if a+b==0: out[0]+=v; continue
            j=0 if a else 1; q={(a-1,b) if a else (a,b-1):v}
            h=s.H[j]; vec=({(0,0):h[0]},{(0,0):h[1]})
            out=s.add(out,s.bdry(q,vec,-1))
            out=s.add(out,s.K(padd(psc(d(q,0),h[0]),psc(d(q,1),h[1]))),-1)
        return out
    def bd0(s,q):
        out=s.zero()
        # D^0: use e1 with n=0
        return s.bdry(q,s.U,0)
    def K(s,p):
        out=s.zero()
        for k in {a+b for a,b in p}:
            q={m:v for m,v in p.items() if sum(m)==k and v!=0}
            if not q: continue
            r=s.bdry(q,s.U,-1); r=s.add(r,s.J(q,0),-2); r=s.add(r,s.J(q,1),2*s.Dc)
            out=s.add(out,r,s.one/(k+2))
        return out
    def shift(s,P):
        """polynomial in x,y -> polynomial in u"""
        X=[{(0,0):s.rc[0],(1,0):s.one},{(0,0):s.rc[1],(0,1):s.one}]; pw=[[{(0,0):s.one}],[{(0,0):s.one}]]
        out={}
        for (a,b),v in P.items():
            for j,e in ((0,a),(1,b)):
                while len(pw[j])<=e: pw[j].append(pmul(pw[j][-1],X[j]))
            out=padd(out,pmul(pw[0][a],pw[1][b]),v)
        return out
