"""Two-soft edge at d=4. Direct scalar Gaussian quadrature, no trace code."""
from math import factorial, sqrt
from functools import cache
import numpy as np
from mpmath import mp

mp.dps=35

def moments(a):
    a=mp.mpf(a)
    def one(t, kind):
        B=t*mp.sqrt(a)
        V=a+B
        x=B/V
        bracket=[1, x, (1-x)**2-a*x*(2/V+2*x-x*x)][kind]
        return bracket*t*a/V**2*mp.exp(-B*x)
    return tuple(mp.quad(lambda t:one(t,i),[0,1,3,9,mp.inf]) for i in range(3))

@cache
def rule(n):
    x,w=np.polynomial.legendre.leggauss(n)
    return (x+1)*28,w*28

def atom(i,j,k,a1,a2,n):
    # Return a1*a2 times the density for D1^-i D2^-j D12^-k.
    # A zero power means no electron integration in that coordinate.
    x,w=rule(n)
    th=sqrt(a2/a1)
    tau=1/sqrt(a2)
    points=[]
    weights=[]
    for axis,m in enumerate((i,j,k)):
        shape=[1,1,1]
        shape[axis]=n
        points.append(x.reshape(shape) if m else 0.)
        weights.append((w*x**(m-1)/factorial(m-1)).reshape(shape) if m else 1.)
    r,s,t=points
    A=1+th*tau*(r+th*t)
    C=1+tau*(s+t)
    O=th*tau*t
    det=A*C-O*O
    u,v=r+th*t,s+t
    phi=(C*u*u+A*v*v-2*O*u*v)/det
    factor=th**(2-i)
    return factor*float(np.sum(weights[0]*weights[1]*weights[2]*np.exp(-phi)/det**2))

def both(a1,a2,n):
    # L153 with the mass rows, still using the exact electron denominators.
    powers={(2,1,1):2,(1,1,2):2,(1,2,1):2,(3,0,1):2,(0,3,1):2,
            (2,0,2):1,(0,2,2):1,(3,1,0):-2,(1,3,0):-2}
    return sum(weight*atom(*key,a1,a2,n) for key,weight in powers.items())

if __name__=='__main__':
    print('J, U, lifted h overlap, lifted - (-J+U)')
    for a in (1,2,10,100):
        J,U,h=moments(a)
        print(a,*(mp.nstr(q,18) for q in (J,U,h,h+J-U)))
    a2=1
    J,U,_=map(float,moments(a2))
    print('a1     a1*(B-J1J2) [two rules]       a1*(B-homogeneous)    a1*corrected difference')
    for a1 in (1,1e2,1e4,1e6,1e8):
        j,u,_=map(float,moments(a1))
        vals=[both(a1,a2,n)/a2 for n in (78,106)]
        d1,d2=(v-a1*j*J for v in vals)
        print('%8g   % .11f % .11f     % .11f    % .11f'%(a1,d1,d2,vals[1]-.25/a2,d2-2*a1*(j*U+u*J)))
    print('limits    % .11f % .11f     % .11f    0'%(U,U,(J+2*U-1/(2*a2))/2))
