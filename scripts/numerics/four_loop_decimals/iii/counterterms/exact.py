"""Exact multipliers: q * target = sum c_m master_m + sum mult_r relation_r, over Z[d,T]."""
from lap import *
from flint import fmpz_mpoly_ctx
from math import gcd
R=fmpz_mpoly_ctx.get(('d','T')); X=R.gens(); one_=R.constant(1) if hasattr(R,'constant') else X[0]**0
def pol(p): return R.from_dict({k:v for k,v in p.items() if v}) if p else one_*0
def content(vs):
    g=one_*0
    for x in vs:
        g=g.gcd(x) if g else x
        if g==1: break
    return g
def addto(v,j,x):
    y=v.get(j)
    y=x if y is None else y+x
    if y: v[j]=y
    else: v.pop(j,None)
class Elim:
    def __init__(s,M,rels,key,dorder=None):
        """modular elimination; keeps for every pivot the raw relation and the pivots used"""
        s.M,s.key,s.rels=M,key,rels; s.piv={}; s.src={}; s.full={}
        for n,(tag,r) in enumerate(rels):
            v={l:ev(q) for l,q in r.items() if not iszero(M,*l)}; v,dep=s.red({l:x for l,x in v.items() if x})
            if not v: continue
            l=max(v,key=key); x=v.pop(l); i=pow(-x,-1,p); s.piv[l]={m:y*i%p for m,y in v.items()}; s.src[l]=(n,dep)
    def red(s,v):
        dep=[]
        while True:
            c=[l for l in v if l in s.piv]
            if not c: return v,dep
            l=max(c,key=s.key); x=v.pop(l); dep.append(l)
            for m,y in s.piv[l].items():
                z=(v.get(m,0)+x*y)%p
                if z: v[m]=z
                else: v.pop(m,None)
    def norm(s,v,lam,q):
        g=content([q]+list(v.values())+list(lam.values())) if q else content(list(v.values())+list(lam.values()))
        if g and g!=1: v={j:x/g if False else divmod(x,g)[0] for j,x in v.items()}; lam={j:divmod(x,g)[0] for j,x in lam.items()}; q=divmod(q,g)[0] if q else q
        return v,lam,q
    def reduce(s,v,lam,q,dep):
        for i in dep:
            if i not in v: continue
            Rw,L,Q=s.row(i); a,b=v[i],Rw[i]; g=a.gcd(b); a=divmod(a,g)[0]; b=divmod(b,g)[0]; g2=a.gcd(Q); a2=divmod(a,g2)[0]; Q2=divmod(Q,g2)[0]; f=b*Q2
            v={j:x*f for j,x in v.items()}; q=q*f; lam={j:x*f for j,x in lam.items()}
            for j,x in Rw.items(): addto(v,j,-x*(a*Q2))
            for j,x in L.items(): addto(lam,j,x*a2)
            assert i not in v; v,lam,q=s.norm(v,lam,q)
        return v,lam,q
    def row(s,i):
        """(R,L,Q): Q R = sum L_n relation_n, leading label i"""
        if i in s.full: return s.full[i]
        n,dep=s.src[i]
        for j in dep: s.row(j)
        r={l:pol(q) for l,q in s.rels[n][1].items() if q and not iszero(s.M,*l)}
        v,lam,_=s.reduce(r,{n:-one_},one_*0,dep); g=content(v.values()); s.full[i]=({j:divmod(x,g)[0] for j,x in v.items()},{j:-x for j,x in lam.items()},g)
        assert max(v,key=s.key)==i; return s.full[i]
    def cert(s,t):
        """q t = v + sum lam_n relation_n"""
        v={l:pol(q) for l,q in t.items() if q and not iszero(s.M,*l)}; _,dep=s.red({l:ev(q) for l,q in t.items() if not iszero(s.M,*l)})
        sys.setrecursionlimit(100000); return s.reduce(v,{},one_,dep)
    def check(s,t,v,lam,q):
        o={}
        for l,x in t.items():
            if x and not iszero(s.M,*l): addto(o,l,pol(x)*q)
        for l,x in v.items(): addto(o,l,-x)
        for n,m in lam.items():
            for l,x in s.rels[n][1].items():
                if x and not iszero(s.M,*l): addto(o,l,-pol(x)*m)
        return not o
def size(xs): return sum(len(x.to_dict()) for x in xs),max((max(abs(int(c)).bit_length() for c in x.to_dict().values()) for x in xs if x),default=0),max((max(m[0] for m in x.to_dict()) for x in xs if x),default=0),max((max(m[1] for m in x.to_dict()) for x in xs if x),default=0)
def prepare(M,side,dots,num,targets_):
    _,secs,links,pm=next(s for s in SIDES if s[0]==side); key=pkey(M,pm); rl=relations(M,secs,dots,num,links)
    rl.sort(key=lambda r:(max(map(key,r[1])),len(r[1]))); return Elim(M,rl,key)
