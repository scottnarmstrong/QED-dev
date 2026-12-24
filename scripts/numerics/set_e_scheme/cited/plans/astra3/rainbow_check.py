"""Complex-d, fixed-parameter charge rainbow. No input from project code.
C1 is the outer photon. The inner self-energy is on-shell subtracted.
Every displayed number normalized to unit charge on the tree.
"""
import numpy as np
from functools import cache

@cache
def rule(n):
    t,w=np.polynomial.legendre.leggauss(n)
    return (t+1)*27, w*27

def check(a,b,d,n):
    h=d/2
    q,r=rule(n)
    s=np.sqrt(a)*q[None,:]
    qb,rb=q,r
    if b>a:
        # Resolve the t ~ sqrt(a) boundary of the shifted outer Gaussian.
        pts=sorted({0.,*([min(54.,u*np.sqrt(a/b)) for u in (4,16,48)]),54.})
        qb=np.concatenate([l+(h-l)*q/54 for l,h in zip(pts,pts[1:])])
        rb=np.concatenate([(h-l)*r/54 for l,h in zip(pts,pts[1:])])
    t=np.sqrt(b)*qb[:,None]
    da=np.sqrt(a)*r[None,:]
    db=np.sqrt(b)*rb[:,None]
    def outer(t0):
        v=a/(a+t0)
        y=np.exp(-t0**2/(a+t0))*(a+t0)**(-h)
        H=2*t0*v*y
        return y,H,H*(1+v)+v*y
    x=t/(b+t)
    delta=b*x
    Yb=(b+t)**(-h)*np.exp(-t*x)*db
    A=(2-d)*(1-x)
    m=A+d
    w=-np.exp(-b)*2*(d-2)*b**(1-h)/d
    kappa=np.sum(Yb*(A+2*delta*m))-w
    Y,H,P=outer(s)
    Z,I,Q=outer(s+delta)
    Ja=np.sum(da*s*Y)
    Jb=np.sum(Yb*t)
    Ub=np.sum(Yb*t*x)
    g=-np.sum(da*Yb*(A*Q + m*((I-H)-2*s*(Q-P))))+w*np.sum(da*P)
    C=-4*Ja*kappa
    D=16*np.sum(da*Yb*s*(t*Z+s*(Z-Y)))
    N=16*Ja*(-Jb+2*Ub)
    W=(a*b)**(1-h)
    err=(g-C-D+N)/W
    # Alternative dropping U in C(D) but retaining all exact denominators.
    wrong=err-32*Ja*Ub/W
    return abs(err)*np.sqrt(max(a,b)), abs(wrong), abs(g/W),abs(D/W)

if __name__=='__main__':
    for d in [4.,3.65+.15j,4.32-.12j]:
        print('d =',d)
        print('a b |R/W| sqrt(max)  wrong |R/W|  |g/W|  |D/W|  node change (scaled R)')
        for a,b in [(1.,1.),(1e2,1.),(1e4,1.),(1e6,1.),(1e2,1e2),(1e4,1e4),(1e6,1e6),
                    (1e4,1e2),(1e6,1e3),(1.,1e6),(1e2,1e4),(1e3,1e6)]:
            x=check(a,b,d,108)
            y=check(a,b,d,158)
            err=abs(x[0]-y[0])
            print('%g %g'% (a,b), *('%.9g' % z for z in y), '%.2g'%err)
            assert err < 1.e-6
            assert y[0]<200
