"""Denominators of the Taylor data at s = 0."""
import json
from flint import fmpz_poly as P, fmpz
B='@W@/id/dec/'
a=json.load(open(B+'pilot/all.json')); t=json.load(open(B+'rest/taylor.json'))
key=lambda k,e:(k,tuple(e)+(0,)*(9-len(e)))
old=[c for c in a['certs'] if c['name'][0]=='de']; ix={key(c['name'][1],c['name'][2]):i for i,c in enumerate(old)}
tab={}
for m in t['masters']:
    if m['loops']==3: tab.setdefault(key(*m['label']),{})[m['V']]=m
e=P([0,1])
lcm=lambda a,b:a*b//a.gcd(b)
def prim(p):
    c=p.content(); p=p//c
    return -p if p.leading_coefficient()<0 else p
def entry(L,V,k):
    m=tab[L].get(V)
    if m is None: return P([0]),P([1])
    j=k+m['scale'][1]
    if j<0: return P([0]),P([1])
    if j>=len(m['coeff']): return None
    n,d=(P([int(x) for x in y]) for y in m['coeff'][j]); d=d*e**m['scale'][0]
    if n==0: return P([0]),P([1])
    g=n.gcd(d); n,d=n//g,d//g
    if d.leading_coefficient()<0: n,d=-n,-d
    return n,d
if __name__=='__main__':
    top=[min(12-m['scale'][1] for m in v.values()) for L,v in tab.items() if L in ix]
    print('orders available',sorted(top)); D=P([1])
    for k in range(13):
        E=[(L,V,entry(L,V,k)) for L in ix for V in ('V0','V2','V7')]; E=[(L,V,x) for L,V,x in E if x is not None]
        l=P([1])
        for *_,(n,d) in E: l=lcm(l,d)
        nx=lcm(D,l); r=nx//D; D=nx
        sz=[(n*(D//d)) for *_,(n,d) in E]
        print(k,len(E),'own max deg',max(d.degree() for *_,(n,d) in E),'lcm deg',D.degree(),'step',r.factor()[0],[(str(f),m) for f,m in r.factor()[1]],'num deg',max(x.degree() for x in sz),'bits',max(max([int(abs(c)).bit_length() for c in x.coeffs()]+[0]) for x in sz),'chars',sum(len(str(int(c)))+2 for x in sz for c in x.coeffs()),'reduced',sum(len(str(int(c)))+2 for *_,(n,d) in E for c in n.coeffs()+d.coeffs()))
    print('row sizes: deg d, deg s, bits',max(max(m[0] for m in c['q']) for c in old),max(max(m[1] for m in c['q']) for c in old), max(len(c['mast']) for c in old), max(int(m[2]).bit_length() for c in old for k in c['mast'] for m in k[2]))
