"""exact numerator polynomials in general d. f2a: G(r00,r01,r11,y0,y1;d); one loop: outer(i,j)(r,y;d)."""
import sys,os,pickle; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/src')
from fractions import Fraction as Fr
from collections import defaultdict
import functools
from sympy import QQ; from sympy.polys.rings import ring
Rd,d=ring('d',QQ)
@functools.lru_cache(None)
def wick(m):   # <z_i.z_j>, p^2=-1, <z_i^mu z_j^nu>=r_ij/2 delta, dim d.  m=(00,01,11,0p,1p)
    if not any(m): return {(0,0,0):Rd(1)}
    F=[(0,0),(0,1),(1,1),(0,'p'),(1,'p')]; ix={}
    for q,(a,b) in enumerate(F): ix[a,b]=q; ix[b,a]=q
    k=next(q for q in range(5) if m[q]); i,w=F[k]; rest=list(m); rest[k]-=1; out=defaultdict(lambda:Rd(0))
    def acc(mm,c,r):
        for e,v in wick(tuple(mm)).items(): e=list(e); e[r]+=1; out[tuple(e)]+=v*c
    for j in (0,1):
        r=i+j
        if w==j: acc(rest,d/2 if False else d*QQ(1,2),r)
        for q in range(5):
            if rest[q]:
                a,b=F[q]; q2=rest[:]; q2[q]-=1
                for x,o in ((a,b),(b,a)):
                    if x==j:
                        c=Rd(QQ(rest[q],2))
                        if w=='p' and o=='p': acc(q2,-c,r)
                        else: q3=q2[:]; q3[ix[w,o]]+=1; acc(q3,c,r)
    return {k:v for k,v in out.items() if v}
def build2a(kind='p'):
    from objs import geo,tokens,numer
    V,m2=geo('2a'); T={(l[0],l[1],l[3],l[4],l[5]):c for l,c in numer(kind,tokens('2a'),V,m2)}
    R,s00,s01,s11,p0,p1,y0,y1=ring('s00,s01,s11,p0,p1,y0,y1',Rd.to_domain())
    K0=s00-2*y0*p0-y0**2; K1=s11-2*y1*p1-y1**2; K01=s01-y1*p0-y0*p1-y0*y1; q0,q1=p0+y0,p1+y1
    D=(K0,K1,K0+2*q0,K0+K1+2*K01+2*q0+2*q1,K1+2*q1); tot=R(0); mm={(0,)*5:R(1)}
    def pr(k):
        if k in mm: return mm[k]
        i=next(i for i in range(5) if k[i]); mm[k]=pr(k[:i]+(k[i]-1,)+k[i+1:])*D[i]; return mm[k]
    for l,c in T.items(): tot+=pr(tuple(a-b for a,b in zip((1,1,2,2,2),l)))*(sum((d**i*z for i,z in enumerate(c)),Rd(0))*(-1)**(sum(l)%2))
    r=defaultdict(lambda:Rd(0))
    for e,c in tot.items():
        for n,v in wick(e[:5]).items(): r[n+(e[5],e[6])]+=Rd(c)*v
    return {k:v for k,v in r.items() if v}
if __name__=='__main__':
    G=build2a(); G={k:dict(v) for k,v in G.items()}; pickle.dump(G,open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'G2a.pkl'),'wb'))
    print(len(G)); by=defaultdict(int)
    for k in G: by[4-k[0]-k[1]-k[2]]+=1
    print(dict(by))
    for k,v in sorted(G.items()): print(k,Rd(v).as_expr().factor())
