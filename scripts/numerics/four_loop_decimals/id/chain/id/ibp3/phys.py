"""Moments of the integrand at s = 0."""
from start import *
def constants(E,zeta,pi2,ln2):
    z1=-(3-2*E)/(4*(1-2*E))
    z2=(9+45*E/2)/32+E**2*(199+(-40+64*ln2)*pi2-96*zeta)/128
    T=1/(E-1)
    V2=-(1-E)**2*(4*E-1)*(4*E-2)/(3*(3*E-1)*(3*E-2)*(2*E-1)**2)*(1+8*zeta*E**3)
    V27=-2*zeta*E**2
    D=4-2*E
    V7=(16*(D-4)**2*V27/((3*D-10)*(3*D-8))
          -4*(D-4)*V2/(2*D-7) -2*(5*D-18)*(D-2)**2/((D-3)*(3*D-10)*(3*D-8)))
    return z1,z2,T,{0:1,2:V2,7:V7}
def combine(E,n,raws,z1,z2,T):
    a,b,c=[raws[k]*T**(k+1)*(-1)**k/(4**k*(3-2*E)) for k in range(3)]
    u=-2*(n+E);v=-2*(n+2*E)
    return a,b+u*z1*a,c+v*z1*b+u*(z2+(u-1)*z1**2/2)*a
def shift(V,n):
    return type(V)([V[j+n] for j in range(V.prec-n)])
def moments(N,E,zeta,pi2,ln2,report=False):
    z1,z2,T,bd=constants(E,zeta,pi2,ln2)
    if os.getenv("RADIAL"):
        from vacuum_check import rawvac
        bd=rawvac(E,6*ctx.dps)
    if report:print('B',bd[2],bd[7])
    def compute(L):
        x,p,_=series(L,N+1,E,{j:E**2*u for j,u in bd.items()})
        return [shift(v,p+2) for v in x]
    ys=list(map(compute,[1,2,3]))
    for n in range(1,N+1):
        t=combine(E,n,[y[n+1] for y in ys],z1,z2,T)
        if report:
            print(n,[(list(y)[:k+2]) for k,y in enumerate(t)])
        yield [v[k+1]*-(-4)**n for k,v in enumerate(t)]
if __name__=='__main__':
    ctx.dps=45; ctx.cap=12
    E=Q([0,1])
    for t in moments(3,E,0,0,0,True):print('rational',t)
    E=A([0,1])
    for t in moments(8,E,arb(3).zeta(),arb.pi()**2,arb(2).log(),False):print(t)
