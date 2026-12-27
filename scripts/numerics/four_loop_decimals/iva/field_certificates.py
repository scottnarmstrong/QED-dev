"""Exact certificate polynomials by interpolation modulo a prime and rational reconstruction.

usage: field_certificates.py KIND. Reads pivots_KIND.json, writes cert_KIND.json. No Lean file."""
from field_system import *
import sys,json,itertools
from fractions import Fraction
kind=sys.argv[1]; key,dens,pivn,info=json.load(open('pivots_%s.json'%kind))
pivn=[tuple(m) for m in pivn]; info=[(tuple(r[0]),r[1],r[2],r[3]) for r in info]
deg=max(d for _,d,_,_ in info)
mon=[(i,j,k) for t in range(deg+1) for i in range(t+1) for j in range(t-i+1) for k in (t-i-j,)]
n=len(mon); print(kind,'monomials',n,flush=True)
random.seed(11); pts=[tuple(random.randrange(p) for _ in range(3)) for _ in range(n+3)]
pw=lambda q:[[pow(v,e,p) for e in range(deg+1)] for v in q]
rowsM=[]; sols=[];
for q in pts:
    cols,names,rhs=system(kind,q,5); idx=[names.index(m) for m in pivn]
    R,rk,piv,_=solve([cols[j] for j in idx],rhs); assert rk==len(idx) and len(idx) not in piv
    s={m:int(R[i,len(idx)]) for i,m in enumerate(pivn)}
    a,b,c=q; De=(4*a*b-(c-a-b)**2)%p; U=(De+a*b*c)%p; f=dict(a=a,b=b,c=c,D=De,U=U)
    r=[]
    for m,_,o,_ in info:
        v=s[m]
        for k,e in o.items(): v=v*pow(f[k],e,p)%p
        r.append(v)
    sols.append(r); P=pw(q); rowsM.append([P[0][i]*P[1][j]%p*P[2][k]%p for i,j,k in mon])
print('solved',flush=True)
A=nmod_mat(n,n,[v for r in rowsM[:n] for v in r],p); B=nmod_mat(n,len(info),[v for r in sols[:n] for v in r],p)
C=A.solve(B); print('interpolated',flush=True)
def rr(v):
    r0,r1,s0,s1=p,v%p,0,1
    while r1*r1*2>p: q=r0//r1; r0,r1,s0,s1=r1,r0-q*r1,s1,s0-q*s1
    return Fraction(r1,s1)
out=[];mxn=0;mxd=1
for j,(m,_,o,_) in enumerate(info):
    T=[]
    for i,e in enumerate(mon):
        v=int(C[i,j])
        if v: q=rr(v); T.append([*e,q.numerator,q.denominator]); mxn=max(mxn,abs(q.numerator));mxd=max(mxd,q.denominator)
    for t in range(n,n+3):   # check at extra points
        assert sum(rowsM[t][mon.index((x,y,z))]*u*pow(w,-1,p) for x,y,z,u,w in T)%p==sols[t][j]
    out.append([list(m),o,T])
json.dump({'den':dens,'entries':out},open('cert_%s.json'%kind,'w'))
