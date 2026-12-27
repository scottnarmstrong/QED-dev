"""The system of 30 functions in the variable y (sysy)."""
import store; from sysA import *; from gauge import gauge
Y=S; one=fl.fmpz_poly([1]); u_=one-Y
sing={0:Y**2,1:one-Y+Y**2,2:2*one-2*Y+Y**2,4:(2*one-Y)**2,16:16*one-16*Y+Y**2}
class Q_:
    __slots__=('n','m')
    def __init__(z,n,m=one):
        g=n.gcd(m) if n else m; n=n//g; m=m//g
        if m.coeffs()[-1]<0: n,m=-n,-m
        z.n=n;z.m=m
    def __add__(a,b): return Q_(a.n*b.m+b.n*a.m,a.m*b.m)
    def __mul__(a,b): return Q_(a.n*b.n,a.m*b.m)
    def inv(a): return Q_(a.m,a.n)
    def d(a): return Q_(a.n.derivative()*a.m-a.n*a.m.derivative(),a.m*a.m)
def sub(p):
    e=max(p.degree(),0); r=0*one
    for k,c in enumerate(p.coeffs()): r+=int(c)*Y**(2*k)*u_**(e-k)
    return Q_(r,u_**e)
sp=Q_(Y*(2*one-Y),u_**2); fac={'y':Y,'u':u_,'1':sing[1],'2':sing[2],'2-y':2*one-Y,'16':sing[16]}
A2={k:sub(x)*sub(y).inv()*sp for k,(x,y) in A.items()}; A2[29,0]=Q_(u_)
N=30; names=f+['J']; g={}
for nm,q in fac.items():
    v={k:ordp(x.m,q) if not divmod(x.m,q)[1] else -(ordp(x.n,q) if not divmod(x.n,q)[1] else 0) for k,x in A2.items()}
    m=[0]*N
    for it in range(N+3):
        ch=False
        for (i,j),w in v.items():
            if w-m[i]+m[j]>1: m[i]=w+m[j]-1; ch=True
        if not ch: break
    assert not ch; g[nm]=m; print('gauge exponent at',nm,m)
T=[]
for i in range(N):
    t=one
    for nm,q in fac.items(): t=t*q**g[nm][i]
    T.append(Q_(t))
M={(i,j):T[i]*x*T[j].inv() for (i,j),x in A2.items()}
for i in range(N):
    x=T[i].d()*T[i].inv()
    if x.n: M[i,i]=M[i,i]+x if (i,i) in M else x
D=one
for x in M.values(): D=D*(x.m//D.gcd(x.m))
Nm={k:x.n*(D//x.m) for k,x in M.items() if x.n}
bits=lambda p:max(abs(int(c)).bit_length() for c in p.coeffs())
print('D =',D.factor()); print('entries',len(Nm),'deg D',D.degree(),'deg N',max(p.degree() for p in Nm.values()),'bits D',bits(D),'N',max(map(bits,Nm.values())))
store.dump((N,names,g,[int(c) for c in D.coeffs()],{k:[int(c) for c in p.coeffs()] for k,p in Nm.items()}),open('sysy.json','w'))
