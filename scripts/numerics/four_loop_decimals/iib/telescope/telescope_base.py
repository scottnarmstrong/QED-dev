"""Feynman-parameter form of the integrand and its reduction modulo a prime."""
import pickle, random, sys, sympy as sp
from flint import nmod_poly,nmod_mat
import os
p=int(os.environ.get("PRIME",str((1<<61)-1)))
S,U=sp.symbols('s t')
sy=pickle.load(open('../angular/difft.pkl','rb'))
F=[(0,0,1),(0,0,2),(0,-1,1),(1,0,1),(0,1,1),(1,1,1)]   # x1 x2 x3 y1 y2 z ; a(-1,0,1)=x3+(s-t)/t
# components: 0:1 1:sig 2:ell 3:sig*ell, 4..9: x_i, 10..15: x_i*sig*ell
def terms(e):
    n,d=sp.fraction(sp.together(e));return sp.Poly(n,S,U),sp.Poly(d,S,U)
def modt(P,s):
    c=[0]*(P.degree(U)+1 if P.degree(U)>=0 else 1)
    for (i,j),q in P.terms():
        q=sp.Rational(q);c[j]=(c[j]+int(q.p)*pow(int(q.q),-1,p)*pow(s,i,p))%p
    return nmod_poly(c,p)
class Rat:
    """num/den polys mod p in t"""
    __slots__=('n','d')
    def __init__(a,n,d=None):
        a.n=n;a.d=d if d is not None else nmod_poly([1],p)
        g=a.n.gcd(a.d) if a.n else a.d
        if g.degree()>0:a.n=a.n//g;a.d=a.d//g
    def __add__(a,b):return Rat(a.n*b.d+b.n*a.d,a.d*b.d)
    def __mul__(a,b):return Rat(a.n*b.n,a.d*b.d)
    def diff(a):return Rat(a.n.derivative()*a.d-a.n*a.d.derivative(),a.d*a.d)
def P(*c):return nmod_poly([x%p for x in c],p)
def system(s,sg):
    """d phi_i/dt = sum A[i][j] phi_j ; sg=sqrt(s(s+4)) mod p"""
    al=(sg-s)*pow(2*s,-1,p)%p; half=pow(2,-1,p)
    T=P(0,1);it=Rat(P(1),T);q=Rat(P(1),T*(T+4))
    A=[{} for _ in range(16)]
    def add(i,j,r):A[i][j]=A[i][j]+r if j in A[i] else r
    add(1,1,Rat(T+2)*q);add(2,1,q);add(3,3,Rat(T+2)*q);add(3,0,Rat(P(1)))
    for i,n in enumerate(F):
        for (nn,m),e in sy.items():
            if nn!=n:continue
            a,b=terms(e);r=Rat(modt(a,s),modt(b,s))*it
            out=[]
            if m in F:out.append((4+F.index(m),r))
            elif m==(-1,0,1):out+=[(6,r),(0,r*Rat(P(s,-1),T))]
            elif m==(0,0,0):out.append((0,r))
            elif m==(1,0,0):out.append((0,r*Rat(P(al))))
            else: # beta=(sig-t)/(2t)
                f=al if m==(1,1,0) else 1
                out+=[(1,r*Rat(P(half*f),T)),(0,r*Rat(P(-half*f)))]
            for j,v in out:
                add(4+i,j,v)
                # times sig*ell
                if j==0:add(10+i,3,v)
                elif j==1:add(10+i,2,v*Rat(T*(T+4)))
                else:add(10+i,j+6,v)
        add(10+i,10+i,Rat(T+2)*q);add(10+i,4+i,Rat(P(1)))
    return A
def quotient(s,sg,orders,K,comps=range(16),polS=0):
    """orders=(a,b,c,d) pole orders at 0,-4,-s-4,lambda allowed in g; returns (dim, N)"""
    T=P(0,1);lam=P((s*s+8*s+16)%p,(8-2*s)%p,1)
    D1=T**orders[0]*(T+4)**orders[1]*(T+s+4)**orders[2]*lam**orders[3]
    Den=T**(orders[0]+2)*(T+4)**(orders[1]+1)*(T+s+4)**(orders[2]+1)*lam**(orders[3]+1)*(T-s)
    A=system(s,sg);comps=list(comps);ix={c:i for i,c in enumerate(comps)}
    M=[[None]*16 for _ in range(16)]
    base=Den//D1
    rows=[]
    N=0;R=[]
    dD=D1.derivative()
    for j in comps:
        cof={}
        for i,r in A[j].items():
            x=Den*r.n;assert not (x%(D1*r.d)),(j,i,'pole order');cof[i]=x//(D1*r.d)
        dd=Den*dD;assert not dd%(D1*D1);dd=dd//(D1*D1)
        for k in range(K+1):
            tk=T**k;row={i:tk*c for i,c in cof.items()}
            own=base*tk.derivative()-tk*dd
            row[j]=row[j]+own if j in row else own
            R.append(row);N=max(N,max(q.degree() for q in row.values()))
    n=len(comps)*(N+1);mat=[]
    for row in R:
        v=[0]*n
        for i,q in row.items():
            for e in range(q.degree()+1):v[ix[i]*(N+1)+e]=int(q[e])
        mat.append(v)
    return n,N,mat,Den,A
if __name__=='__main__':
    random.seed(5)
    # choose u: s=(1-u)^2/u -> s(s+4)=((1-u^2)/u)^2
    u=random.randrange(p);iu=pow(u,-1,p);s=(1-u)**2*iu%p;sg=(1-u*u)*iu%p
    assert sg*sg%p==s*(s+4)%p
    for comps,nm in ((range(4),'elementary'),((0,1,2,3,4,5,6),'x'),((0,1,4,5,6),'x without log'),((0,1,2,3,4,5,6,10,11,12),'x and x*sig*ell'),(range(16),'all')):
        for o,K in (((1,1,1,1),12),((2,2,1,1),14),((2,2,2,2),18)):
            n,N,mat,Den,A=quotient(s,sg,o,K,comps)
            m=nmod_mat(mat,p);rk=m.rank()
            print(nm,o,'K',K,'N',N,'cols',n,'rels',len(mat),'rank',rk,'codim',n-rk,flush=True)
