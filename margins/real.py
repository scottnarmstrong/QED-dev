"""Independent real-number check (mpmath, 260 digits, d=4): size of the subtracted f3j density alpha^nu * G along rays."""
import sys,functools
from mpmath import mp,mpf,exp,log10
from uv import *
mp.dps=260
x='j'; F=setE(x); V,m2=geom(F); V_,m_,nu,T=prep(F,4); 
Tr=[]
for l,c in merged(F).items():
    v=ev(c,4)*(-1)**(sum(l)%2)
    if v: Tr.append((tuple(nu[i]-l[i] for i in range(9)),v))
L=[i for i in range(9) if nu[i]]
import sympy
gi={};k=0
for a in range(3):
    for b in range(a,3): gi[a,b]=gi[b,a]=k;k+=1
for a in range(3): gi[a,3]=gi[3,a]=k;k+=1
def form(u,v):
    o=[0]*9;c=0
    for a in range(4):
        for b in range(4):
            z=u[a]*v[b]
            if a==3 and b==3:c-=z
            else:o[gi[a,b]]+=z
    return o,c
Mx=sympy.Matrix([form(v,v)[0] for v in V]); cc=[form(v,v)[1]+m for v,m in zip(V,m2)]; Mi=Mx.inv().T
def toD(u,v):
    o,c=form(u,v); r=Mi*sympy.Matrix(o); r=[mpf(int(z.p))/int(z.q) for z in r]; return r,mpf(c)-sum(a*b for a,b in zip(r,cc))
RR=[[toD(V[i],V[j]) for j in range(9)] for i in range(9)]; YY=[toD(V[i],[0,0,0,1]) for i in range(9)]
def G(al):
    """U^{-2} E[N] and Phi at real alpha"""
    A=mp.matrix(3,3); b=[mpf(0)]*3
    for i in L:
        for p in range(3):
            b[p]+=al[i]*V[i][p]*V[i][3]
            for q in range(3): A[p,q]+=al[i]*V[i][p]*V[i][q]
    Ai=A**-1; U=mp.det(A); m=[-sum(Ai[p,q]*b[q] for q in range(3)) for p in range(3)]
    Gm=[[sum(V[i][p]*Ai[p,q]*V[j][q] for p in range(3) for q in range(3))/2 for j in range(9)] for i in range(9)]
    mu=[sum(V[i][p]*m[p] for p in range(3))+V[i][3] for i in range(9)]
    @functools.lru_cache(None)
    def E(a):
        i=next((q for q in range(9) if a[q]),None)
        if i is None: return mpf(1)
        f=list(a); f[i]-=1; f=tuple(f); Ef=E(f); r=(m2[i]-mu[i]**2+4*Gm[i][i])*Ef
        for j in range(9):
            if f[j]:
                h=list(f);h[j]-=1; s1=YY[j][1]*E(tuple(h)); s2=RR[i][j][1]*E(tuple(h))
                for l in range(9):
                    if YY[j][0][l] or RR[i][j][0][l]:
                        h[l]+=1; e=E(tuple(h)); h[l]-=1; s1+=YY[j][0][l]*e; s2+=RR[i][j][0][l]*e
                r+=2*f[j]*Gm[i][j]*(mu[i]*s1+s2)
        return r
    return sum(c*E(a) for a,c in Tr)/U**2
f=Fam('j'); e=els(f); fo=[tuple(e[c] for c in t) if t!='1' else () for t in "1 P A PA C PC AC PAC D AD CD ACD".split()]
pe=lambda Pol,ln,al:sum(c*functools.reduce(lambda a,b:a*b,[al[i]**k for i,k in zip(ln,m)],mpf(1)) for m,c in Pol.items())
def total(al,only=None):
    s=mpf(0); t=mpf(2)**-160
    for els_ in ([()] if only else fo):
        u=[sum(q.u[j] for q in els_) for j in range(9)]; be=[al[i]*t**u[i] if nu[i] else mpf(0) for i in range(9)]
        g=G(be)*functools.reduce(lambda a,b:a*b,[t**(u[i]*nu[i]) for i in L],mpf(1))
        ph=sum(pe(f.uf(b)[1],sorted(b),al)/pe(f.uf(b)[0],sorted(b),al) for b in blocks(f,els_)); dm=mpf(1)
        for b in blocks(f,els_):
            ir=[q for q in els_ if q.kind=='IR' and b<=q.set]
            if ir:
                U,_=f.uf(b);ln=sorted(b);mm_=order(U,[ir[0].u[i] for i in ln]); dm*=(pe({p:c for p,c in U.items() if sum(a*ir[0].u[i] for a,i in zip(p,ln))==mm_},ln,al)/pe(U,ln,al))**4
        s+=(-1)**len(els_)*g*exp(-ph)*dm
    return s*functools.reduce(lambda a,b:a*b,[al[i]**nu[i] for i in L])
c=[mpf(q)/7 for q in (5,9,4,6,11,8,1,1,1)]
for w in ((0,0,1,0,0,1),(0,1,1,0,1,1),(-2,0,0,-1,0,0),(-2,-2,0,-1,-1,0),(1,)*6,(-2,0,1,-1,0,1)):
    r=[]
    for s in (mpf(10)**-4,mpf(10)**-5):
        al=[mpf(0)]*9
        for i,z in zip(L,w): al[i]=c[i]*s**z
        r.append((abs(total(al,1)),abs(total(al))))
    print(w,'slope bare %.3f subtracted %.3f'%tuple(float(log10(r[0][k]/r[1][k])) for k in (0,1)),flush=True)
