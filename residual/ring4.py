"""Ring identities behind the residual to order x^3 (x=e^2), truncated polynomial arithmetic."""
from sympy.polys.rings import ring
from sympy import QQ
names=[f'F{a}_{i}{j}' for a in (1,2) for i in (1,2,3) for j in range(4-i)]
names+=[f'{c}{i}' for c in ('a','b','c','u','v','w','q','m','s') for i in (1,2,3)]
R,*g=ring(names,QQ); V=dict(zip(names,g)); O=4
class Se:   # truncated series in x with coefficients in R
    def __init__(s,c): s.c=(list(c)+[R(0)]*O)[:O]
    def __add__(a,b): b=b if isinstance(b,Se) else Se([R(b)]); return Se([x+y for x,y in zip(a.c,b.c)])
    __radd__=__add__
    def __neg__(a): return Se([-x for x in a.c])
    def __sub__(a,b): return a+(-b)
    def __mul__(a,b):
        if not isinstance(b,Se): return Se([x*b for x in a.c])
        return Se([sum((a.c[i]*b.c[k-i] for i in range(k+1)),R(0)) for k in range(O)])
    __rmul__=__mul__
    def inv(a):  # constant term 1
        r=[R(1)]
        for k in range(1,O): r.append(-sum((a.c[j]*r[k-j] for j in range(1,k+1)),R(0)))
        return Se(r)
    def pw(a,n):
        r=Se([R(1)])
        for _ in range(n): r=r*a
        return r
    def comp(a,y): return sum((y.pw(i)*a.c[i] for i in range(O)),Se([]))
x=Se([R(0),R(1)]); one=Se([R(1)])
sr=lambda n:Se([R(0)]+[V[f'{n}{i}'] for i in (1,2,3)])
f={a:{(i,j):V[f'F{a}_{i}{j}'] for i in (1,2,3) for j in range(4-i)} for a in (1,2)}
ev=lambda F,X,h:sum((X.pw(i)*h.pw(j)*F[i,j] for (i,j) in F),Se([]))
# --- 1. frozen counterterm model: vertex 1+d1, line (1+d2)kslash+(1+dm)m
d1,d2,dm=sr('a'),sr('b'),sr('c')
def ren(D1x,D1v,D2,Dm):
    X=x*((one+D1v)*(one+D2).inv()).pw(2); h=(one+Dm)*(one+D2).inv()-one
    return (one+D1x)*ev(f[2],X,h),D1x+(one+D1x)*ev(f[1],X,h),X,h
G2,G1,_,_=ren(d1,d1,d2,dm)
print('[x^2] F2 with counterterms:',G2.c[2]); print('[x^3] F2, level-1 part:',R.from_dict({e:c for e,c in G2.c[3].items() if any(e[names.index(k)] for k in ('a2','b2','c2'))}))
# on-shell: d1=d2=Z-1, 1PI charge condition G1=0 -> Z=1/(1+F1(x,h)), h = m(x)
M=sr('m'); a=ev(f[2],x,M)*(one+ev(f[1],x,M)).inv(); Z=(one+ev(f[1],x,M)).inv()-one; Dm=(one+M)*(one+Z)-one
H2,H1,_,_=ren(Z,Z,Z,Dm); print('frozen polynomial at on-shell data = F2h/(1+F1h):',all((p-q)==0 for p,q in zip(H2.c,a.c)),'; charge condition:',all(c==0 for c in H1.c))
print('a3 =',a.c[3])
# --- 2. K scheme: independent constants u (external vertex), v (internal vertex), w (kslash), q (mass)
u,v,w,q=map(sr,'uvwq'); X=x*((one+v)*(one+w).inv()).pw(2); h=(one+q)*(one+w).inv()-one
# K functions with a further mass insertion y: coefficients
from math import comb
def Kf(F,add):
    out={}
    for j in range(3): # coefficient of y^j
        s=sum((X.pw(i)*h.pw(k-j)*(F[i,k]*comb(k,j)) for (i,k) in F if k>=j),Se([]))
        s=(one+u)*s+(add if j==0 else Se([]))
        for i in range(1,4-j): out[i,j]=s.c[i]
    return out
K2,K1=Kf(f[2],Se([])),Kf(f[1],u)
# invert X(y)=x
y=x
for _ in range(4): y=y-(X.comp(y)-x)
assert all((p-r_)==0 for p,r_ in zip(X.comp(y).c,x.c))
mu=M-h.comp(y)    # residual mass shift
aK=ev(K2,y,mu)*(one+ev(K1,y,mu)).inv(); print('a3 from K-renormalized functions, exact identity:',all((p-r_)==0 for p,r_ in zip(aK.c,a.c)))
print('t1 =',y.c[2],' mu1 =',mu.c[1]); print('t2 =',y.c[3]); print('mu2 =',mu.c[2])
# --- 3. soft factor
s=sr('s'); print('soft series drops out:',all((p-r_)==0 for p,r_ in zip(((one+s)*ev(f[2],x,M)*((one+s)*(one+ev(f[1],x,M))).inv()).c,a.c)))
