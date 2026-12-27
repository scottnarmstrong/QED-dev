"""The t-derivatives of the basic angular averages. Writes difft.pkl."""
import sys; sys.dont_write_bytecode=True
import reduction as red1, angular_coefficients as coefs, random, pickle, sympy as sp
from reduction import *; from angular_coefficients import ratrec1, rr
from flint import nmod_poly,nmod_mat
from angular_operators import X,Y,c
S,U=sp.symbols('s t'); MAST=coefs.MAST
cand={'s':S,'t':U,'s+4':S+4,'t+4':U+4,'s+t+4':S+U+4,'s-t':S-U,'s+t':S+U,'quad':(S-U)**2+8*(S+U)+16,'s+2':S+2,'t+2':U+2}
fn=[(0,0,1),(0,0,2),(-1,0,1),(0,-1,1),(1,0,1),(0,1,1),(1,1,1)]
def theta_t(n):
    i,j,k=n; o={}
    for (di,dj,dk),q in (((0,1,0),(t+Y*fmpq(1,2))*(-j)),((0,0,1),(t+(c+Y)*fmpq(1,2))*(-k))):
        for e,co in q.terms():
            e=tuple(map(int,e)); m=(i+di-e[0],j+dj-e[1],k+dk-e[2]); d=o.setdefault(m,{}); d[e[3],e[4]]=d.get((e[3],e[4]),0)+F(int(co.p),int(co.q))
    return o
rows0=[(op,n,rel(op,*n)) for n in seeds(-2,3,5,2) for op in OPS]; rows0=[r for r in rows0 if r[2]]; TH={n:theta_t(n) for n in fn}
def at(a,b):
    rows=[{k:v for k,v in ((m,ev(d,a,b)) for m,d in r.items()) if v} for _,_,r in rows0]; piv=red1.eliminate(rows)
    return {n:red1.reduce({m:ev(d,a,b) for m,d in TH[n].items()},piv) for n in fn}
random.seed(8); s0,t0,s1,t1=[random.randrange(p) for _ in range(4)]; xs=list(range(3,43)); L=[at((s0+x*s1)%p,(t0+x*t1)%p) for x in xs]; info={}
P1=lambda e,a,b:sum(int(q.p)*pow(a,i,p)*pow(b,j,p) for (i,j),q in sp.Poly(e,S,U).terms())%p
for n in fn:
    for m in sorted(set().union(*[l[n] for l in L])):
        nu,de=ratrec1(xs,[l[n].get(m,0) for l in L]); den={}
        for nm,e in cand.items():
            PP=sp.Poly(e.subs({S:s0+S*s1,U:t0+S*t1},simultaneous=True),S); f=nmod_poly([int(q)%p for q in reversed(PP.all_coeffs())],p)
            while de.degree()>=f.degree() and (de%f).degree()<0: de=de//f; den[nm]=den.get(nm,0)+1
        assert de.degree()==0,(n,m,den,de.degree()); info[n,m]=(nu.degree(),den)
D=max(v[0] for v in info.values()); N=(D+1)*(D+2)//2; pts=[(random.randrange(p),random.randrange(p)) for _ in range(N+3)]; V=[at(*q) for q in pts]; sy={}
for (n,m),(dg,den) in info.items():
    mons=[(a,b) for a in range(dg+1) for b in range(dg+1-a)]; k_=len(mons)
    def dv(a,b):
        r=1
        for k,e in den.items(): r=r*pow(P1(cand[k],a,b),e,p)%p
        return r
    M=nmod_mat(k_,k_,[pow(a,i,p)*pow(b,j,p)%p for a,b in pts[:k_] for i,j in mons],p); sol=M.solve(nmod_mat(k_,1,[V[i][n].get(m,0)*dv(*pts[i])%p for i in range(k_)],p)); co=[rr(int(sol[i,0])) for i in range(k_)]
    e=sum(sp.Rational(q.numerator,q.denominator)*S**a*U**b for q,(a,b) in zip(co,mons) if q)
    for a,b in pts[k_:]: 
        z=sum(q.numerator*pow(q.denominator,-1,p)*pow(a,i,p)*pow(b,j,p) for q,(i,j) in zip(co,mons))%p; assert z==V[pts.index((a,b))][n].get(m,0)*dv(a,b)%p
    sy[n,m]=sp.factor(e/sp.prod([cand[k]**v for k,v in den.items()]))
pickle.dump(sy,open('difft.pkl','wb'))
for (n,m),e in sy.items(): print('t d/dt',n,' <-',m,':',e)
