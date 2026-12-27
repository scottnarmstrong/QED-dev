"""The certificate over Q(K, L) on the support in bridge_support.json; writes bridge_certificate.pkl."""
import json
from bridge_degrees import *
from fractions import Fraction
sup=[x if isinstance(x,str) else (x[0],tuple(x[1])) if len(x)==2 else tuple(x) for x in json.load(open('bridge_support.json'))]; random.seed(21)
xs=[random.randrange(p) for _ in range(5)]; ys=[random.randrange(p) for _ in range(5)]
S={}
for i in range(5):
    for j in range(5):
        s,rk,mons=solsup(sup,xs[i],ys[j]); S[i,j]=[v*xs[i]%p*ys[j]%p for v in s]
names=mons+['c1','c2','c3']
def rat(x):
    r0,r1,t0,t1=p,x%p,0,1
    while r1*r1>p//4:
        q=r0//r1; r0,r1=r1,r0-q*r1; t0,t1=t1,t0-q*t1
    return Fraction(r1,t1)
rows=[[pow(xs[i],a,p)*pow(ys[j],b,p)%p for a in range(4) for b in range(4)] for i in range(5) for j in range(5)]
out={}
for n,name in enumerate(names):
    s,rk=solve(rows,[S[i,j][n] for i in range(5) for j in range(5)])
    assert s is not None,name
    out[name]={(a-1,b-1):rat(s[4*a+b]) for a in range(4) for b in range(4) if s[4*a+b]}
pickle.dump(out,open('bridge_certificate.pkl','wb'))
for k,v in out.items(): print(k,' + '.join(f'{c}*K^{a}*L^{b}' for (a,b),c in v.items()))
