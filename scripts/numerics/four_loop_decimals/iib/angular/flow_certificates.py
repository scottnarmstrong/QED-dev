"""Exact certificates for the t-derivatives of the seven averages. Writes flow.pkl."""
import sys; sys.dont_write_bytecode=True
import pickle, sympy as sp, numpy as np
from sympy import QQ
from sympy.polys.matrices import DomainMatrix
from angular_operators import rel
S,U=sp.symbols('s t'); K=QQ.frac_field(S,U); s_,t_=K(S),K(U)
MAST=[(0,0,0),(1,0,0),(0,1,0),(1,1,0),(0,0,1),(0,0,2),(-1,0,1),(0,-1,1),(1,0,1),(0,1,1),(1,1,1)]
cert=pickle.load(open('odecert.pkl','rb')); old=pickle.load(open('difft.pkl','rb'))
def fld(d): return sum((K(QQ(int(q.p),int(q.q)))*s_**a*t_**b for (a,b),q in d.items()),K(0)) if d else K(0)
def theta(n):
    # -j (t+Y/2)/B - k (t+(c+Y)/2)/C, Y=B-t, c=C-A-B : t+Y/2=(B+t)/2 ; t+(c+Y)/2=(C-A+t)/2
    i,j,k=n; o={}
    for m,q in (((i,j,k),K(QQ(-j,2))),((i,j+1,k),QQ(-j,2)*t_),((i,j,k),K(QQ(-k,2))),((i-1,j,k+1),K(QQ(k,2))),((i,j,k+1),QQ(-k,2)*t_)):
        if q: o[m]=o.get(m,K(0))+q
    return o
out={}
for n,rels in cert.items():
    cols=[{m:fld(d) for m,d in rel(op,*e).items()} for op,e in rels]+[{m:K(1)} for m in MAST]
    th=theta(n); keys=sorted(set(th).union(*cols))
    M=DomainMatrix([[c.get(k,K(0)) for c in cols]+[th.get(k,K(0))] for k in keys],(len(keys),len(cols)+1),K)
    R,piv=M.rref(); assert piv==tuple(range(len(cols))),(n,piv)
    R=R.to_Matrix(); x=[sp.factor(R[i,len(cols)]) for i in range(len(cols))]
    # verification over Q
    xs=[K.from_sympy(e) for e in x]
    for k in keys: assert sum((q*c.get(k,K(0)) for q,c in zip(xs,cols)),K(0))==th.get(k,K(0))
    co={m:e for m,e in zip(MAST,x[len(rels):]) if e!=0}
    assert set(co)=={m for (a,m) in old if a==n and old[a,m]!=0} and all(sp.simplify(co[m]-old[n,m])==0 for m in co),n
    out[n]=(rels,x[:len(rels)],co); print(n,len(rels),'exact over Q, equals ODE.txt',flush=True)
    for r,q in zip(rels,x): print('   ',r,q)
pickle.dump(out,open('flow.pkl','wb'))
x,w=np.polynomial.legendre.leggauss(100); th=(x+1)*np.pi/2; wt=w*np.pi/2
a,b,f=np.meshgrid(th,th,th,indexing='ij'); W=np.einsum('i,j,k->ijk',wt*np.sin(th)**2,wt*np.sin(th)**2,wt*np.sin(th))*2/np.pi**2
def av(n,s,t):
    p,q=s**.5,t**.5; c=2*p*q*(np.cos(a)*np.cos(b)+np.sin(a)*np.sin(b)*np.cos(f)); X=2j*p*np.cos(a); Y=2j*q*np.cos(b)
    return (W*(s+X)**float(-n[0])*(t+Y)**float(-n[1])*(s+t+c+X+Y)**float(-n[2])).sum().real
for s,t in ((1.3,4.1),(.7,6.),(5.2,1.1),(3.1,.4)):
    for n,(_,_,co) in out.items():
        h=1e-3*t; d=(8*(av(n,s,t+h)-av(n,s,t-h))-av(n,s,t+2*h)+av(n,s,t-2*h))/12/h*t
        r=sum(float(e.subs({S:s,U:t}))*av(m,s,t) for m,e in co.items()); print(s,t,n,d,r,'%.1e'%abs(d-r))
