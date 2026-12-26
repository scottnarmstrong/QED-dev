#!/usr/bin/env python3
"""Rational proposals for the two-mass-kernel quadrature.

The input is QED.Chain.setCLambda and QED.Chain.ksRhoU. Terms use the
same harmonic polylogarithm signs as mixed_scalar.py and same_photon.py.
All coefficient construction and quadrature are rational. Diagnostic
norms in the log may be rounded for readability.
"""
from fractions import Fraction as F
from math import comb, factorial, gcd, lcm
from collections import defaultdict
from pathlib import Path
import argparse
from decimal import Decimal, localcontext
from mixed_scalar import R
from same_photon import kappa, delta, times
from eta_constants import enclosure

# Resolution of the trial polynomials and geometric expansions.
D = 9*10**50
NA, NF, NK = 160, 160, 159
LOG = round(D * enclosure(False,0,200)[0])
PI = round(D * 12 * enclosure(True,1,200)[0])
atom_names = ['one','minus','plus','high','dilog','negLi','highLi','piSq']


def rho_times_velocity():
    u, h = R({1:F(1)}), R(1,0,1)
    d = (1-u)*h
    g = F(1,2) + d**2/3 - d**4/6
    f = d*(F(1,2)-d**2/6)
    return times({():d},{
        (): d*(F(5,8)-3*d**2/8),
        ('z',): -(F(11,16)+11*d**2/24-7*d**4/48) + 3*f,
        ('z','m'): g, ('z','p'): -2*g,
        ('p',): 4*f, ('m',): -2*f,
        ('zp',): 4*g, ('zm',): -2*g})


def lambda_times_velocity():
    u, h = R({1:F(1)}),R(1,0,1)
    L = kappa()
    for w,y in delta().items():
        L[w] -= 2*u*y
    return times({():(1-u)*h},L)


def alphabet(high):
    if high:
        return {'z':{('minus',):1}, 'm':{('high',):1}, 'p':{('L',):-1},
                'zp':{('piSq',):F(1,6), ('dilog',):-1, ('minus','L'):-1},
                'zm':{('piSq',):F(1,12), ('highLi',):-1}}
    return {'z':{('L',):1}, 'm':{('plus',):1}, 'p':{('minus',):-1},
            'zp':{('dilog',):1}, 'zm':{('negLi',):-1}}


def poly_sub(p,y):
    assert p.a==p.b==0 and all(i>=0 for i in p.p)
    z = sum(c*y**j for j,c in p.p.items())
    return [z.p.get(j,F()) for j in range(1+max(z.p,default=-1))]


def blueprint(first,high):
    u=R({1:F(1)})
    s=u/2 if not high else 1-u/2
    den = u**3 * (1+u)**3 if first else (1+u)**5
    L = lambda_times_velocity() if first else rho_times_velocity()
    alphabet_h = alphabet(high)
    A=defaultdict(R)
    for w,c in L.items():
        t={():c}
        for j in w:
            t=times(t,alphabet_h[j])
        for v,r in t.items():
            A[v] += r
    top=[{},{}]
    for w,c in sorted(A.items()):
        if not c:
            continue
        t = w.count('L')
        ids = tuple(j for j in w if j!='L')
        assert t<=1 and len(ids)<=2
        key = ids+('one',)*(2-len(ids))
        top[t][key] = poly_sub(c*den,s)
    q=poly_sub(den,s)
    ps=[q]+list(top[0].values())+list(top[1].values())
    e=lcm(*(c.denominator for p in ps for c in p))
    for p in ps:
        p[:] = [int(c*e) for c in p]
    g=gcd(*(c for p in ps for c in p))
    for p in ps:
        p[:] = [c//g for c in p]
    pole=3 if first and not high else 0
    assert q[pole]>0 and q[:pole]==[0]*pole
    return q,pole,top


def atoms(n):
    coeffs = {'one':[F(1)], 'piSq':[F(PI,D)]}
    for key,sign,d in [('minus',1,2),('plus',-1,2),('high',1,4)]:
        coeffs[key] = [F(LOG,D) if key=='high' else F(0)] + [
            F(-sign**i,i*d**i) for i in range(1,n+1)]
    for key,sign in [('dilog',1),('negLi',-1)]:
        coeffs[key]=[F(0)] + [F(sign**i,2**i*i*i) for i in range(1,n+1)]
    a=F(LOG,D)
    coeffs['highLi']=[F(0)]
    for i in range(1,n+1):
        coeffs['highLi'].append(a/(2**i*i))
        a -= F(1,2**i*i)
    return coeffs


def mul(p,q,limit=None):
    if not p or not q:
        return []
    count=len(p)+len(q)-1
    end=count if limit is None else min(count,limit)
    w=[0]*end
    for i,a in enumerate(p[:end]):
        if a:
            for j,b in enumerate(q[:end-i]):
                if b:
                    w[i+j] += a*b
    return w


def add(p,q,c=1):
    out=list(p)+[0]*max(0,len(q)-len(p))
    for j,v in enumerate(q):
        out[j] += v*c
    return out


def substitute(top,inp,limit=None):
    return [sum_polys(mul(a,mul(inp[b],inp[c],limit),limit)
             for (b,c),a in row.items()) for row in top]


def sum_polys(ps):
    r=[]
    for p in ps:
        r=add(r,p)
    return r


def div_series(p,q,r,n):
    assert p[:r]==[0]*r
    p,q=p[r:]+[0]*n,q[r:]
    b=[]
    for j in range(n):
        a = sum(c*b[j-i] for i,c in enumerate(q) if 0<i<=j)
        b.append((F(p[j])-a)/q[0])
    return b


def make_tables(verbose=True):
    in_exact=atoms(NA)
    inp={k:[round(x*D) for x in v] for k,v in in_exact.items()}
    outs={}
    for first,high,name in [(True,False,'a0'),(True,True,'a1'),(False,False,'b0'),(False,True,'b1')]:
        q,r,top=blueprint(first,high)
        f,g = [div_series(v,q,r,NF) for v in substitute(top,in_exact,NF+r)]
        p=[round((a-F(LOG,D)*b)*D) for a,b in zip(f,g)]
        t=[round(x*D) for x in g]
        outs[name]=(p,t)
        lhs0,lhs1=substitute(top,inp)
        diff0=add(lhs0,mul(q,add([x*D for x in p],t,LOG)),-1)
        diff1=add(lhs1,mul(q,[x*D for x in t]),-1)
        assert all(x==0 for d in [diff0,diff1] for x in d[:r])
        heights=[sum(abs(x) for x in d)/D**2 for d in (diff0,diff1)]
        mass=[sum(abs(c) for v in h.values() for c in v) for h in top]
        norms=[sum(abs(c) for c in a)/D for a in [p,t]]
        if verbose:
            print(name,'denominator',q,'pole',r,'sizes',mass)
            print('  residuals',heights,'norms',norms)
    return inp,outs


def trial():
    inp,_=make_tables()
    for a,p in inp.items():
        print(a,len(p),sum(map(abs,p))/D)


def hmoment(f,d,n,extra=False):
    p,q=f
    p0 = -1 if extra else 1
    p1 = 2 if extra else -1
    k = 2 if extra else 1
    return sum(p0*t*(d//(i+n+1)**k) for i,t in enumerate(p)) + sum(
               p1*t*(d//(i+n+1)**(k+1)) for i,t in enumerate(q))


def geometric(a,b,t,m):
    r=[]
    for k in range(m):
        r=add([t**k],mul([a,b],r))
    return r


def total(outs,m):
    d = lcm(*range(1,321))**3
    N = max(m+1,NF)
    assert m+N<=320
    h = {k:[hmoment(f,d,j) for j in range(N)] for k,f in outs.items()}
    def levels(f,g):
        return [f[j] + sum(comb(j,i)*(-1)**i * 2**(j-i)*g[i] for i in range(j+1)) for j in range(m+1)]
    a,b=levels(h['a0'],h['a1']), levels(h['b0'],h['b1'])
    reg=geometric(5,-2,5,m)
    smooth=geometric(4,-1,8,m)
    unit=geometric(1,-1,2,m)
    x = sum(z*sum(comb(j,i)*(a[i]*b[j-i]-h['a0'][i]*h['b0'][j-i])
                  for i in range(j+1)) for j,z in enumerate(reg))
    y = sum(z*a[j+1]*b[j] for j,z in enumerate(smooth))
    t = [hmoment((unit,[]),d,j) for j in range(NF)]
    v = [hmoment((unit,[]),d,j,True) for j in range(NF)]
    def tri(f,g):
        r=[hmoment(outs[f],d,j,True) for j in range(NF)]
        u=h[f]
        p,q=outs[g]
        return sum((p[j]*u[j]+q[j]*r[j])*t[j]+q[j]*u[j]*v[j] for j in range(NF))
    t1,t2=tri('a0','b0'),tri('b0','a0')
    c=(D*d)**2
    terms=[F(x,5**m*c),-F(y,2*8**m*c),F(t1,2**(m+1)*c),F(t2,2**(m+1)*c)]
    with localcontext() as ctx:
        ctx.prec=48
        for z in terms+[sum(terms)]:
            print(Decimal(z.numerator)/Decimal(z.denominator))
    return terms


if __name__=='__main__':
    inp,outs=make_tables()
    total(outs,NK)
