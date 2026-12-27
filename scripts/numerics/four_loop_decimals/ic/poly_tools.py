"""Exact integer polynomial products and residuals of the differential equation."""
import sys,pickle
def lit(X,s=16000):
    if X<1<<(s+400): return hex(X)
    o=[]
    while X: o.append(hex(X&((1<<s)-1))); X>>=s
    return '(join %d [%s])'%(s,',\n  '.join(o))
def code(l,bits):
    while l and l[-1]==0: l=l[:-1]
    if not l: return 'nil'
    h=1<<(bits-1); assert all(-h<=x<h for x in l),(bits,max(abs(x) for x in l).bit_length()); return '⟨%d, %s⟩'%(len(l),lit(sum((x+h)<<(bits*k) for k,x in enumerate(l))))
def mul(x,y):   # exact product of integer polynomials through one big integer
    if not x or not y: return []
    w=max(max(map(abs,x)),1).bit_length()+max(max(map(abs,y)),1).bit_length()+min(len(x),len(y)).bit_length()+3; p=lambda l:sum(c<<(w*i) for i,c in enumerate(l)); v=p(x)*p(y); n=len(x)+len(y)-1; r=[]; h=1<<(w-1); v+=sum(h<<(w*i) for i in range(n))
    for i in range(n): r.append(((v>>(w*i))&((1<<w)-1))-h)
    return r
def add(x,y,s=1): m=max(len(x),len(y)); return [(x[i] if i<len(x) else 0)+s*(y[i] if i<len(y) else 0) for i in range(m)]
dv=lambda c:[k*v for k,v in enumerate(c)][1:]
def residual(D,terms,P,i,f=()):   # terms: {col:poly}
    r=mul(D,dv(P[i]))
    for j,c in terms.items(): r=add(r,mul(c,P[j]),-1)
    return add(r,list(f),-1)
