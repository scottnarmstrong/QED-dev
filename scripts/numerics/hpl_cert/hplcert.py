"""Primitive and certificate generator for QED/Polylog/HPLCert.lean.
Words are strings over 0,1,m.  A 'comb' is {word: {basis: K}}, basis ('x',n) = x^n (n in Z),
('1',n) = (1-x)^-n, ('m',n) = (1+x)^-n, n>=1.  K = {goedel key: Fraction}."""
from fractions import Fraction as Fr
from functools import lru_cache
from math import gcd
import sympy as sp
x=sp.Symbol('x')
def kadd(a,b,c=1):
    r=dict(a)
    for k,v in b.items():
        r[k]=r.get(k,0)+c*v
        if r[k]==0: del r[k]
    return r
def bexpr(b):
    t,n=b
    return x**n if t=='x' else (1-x)**(-n) if t=='1' else (1+x)**(-n)
@lru_cache(None)
def pf(e):
    """rational function -> {basis: Fraction}"""
    e=sp.together(e); num,den=sp.fraction(e)
    num=sp.Poly(num,x); den=sp.Poly(den,x)
    r={}
    a=b=c=0; d=den
    for f,nm in ((sp.Poly(x,x),'a'),(sp.Poly(x-1,x),'b'),(sp.Poly(x+1,x),'c')):
        while True:
            q,rem=sp.div(d,f)
            if rem!=0 or d.degree()==0: break
            d=q
            if nm=='a':a+=1
            elif nm=='b':b+=1
            else:c+=1
    assert d.degree()==0,d
    ap=sp.apart(e,x)
    for t in sp.Add.make_args(sp.expand(ap) if den.degree()==0 else ap):
        n,dd=sp.fraction(sp.together(t))
        pn=sp.Poly(n,x); pd=sp.Poly(dd,x)
        if pd.degree()==0:
            for (i,),co in pn.terms():
                add(r,('x',i),Fr(int(co.p),int(co.q))/Fr(int(pd.LC().p),int(pd.LC().q)))
            continue
        assert pn.degree()==0 or all(m==(pn.degree(),) for m,_ in pn.terms()),t
        lc,fs=sp.factor_list(pd.as_expr(),x)
        assert len(fs)==1,(t,fs)
        f,m=fs[0]; f=sp.Poly(f,x); l1,l0=f.coeff_monomial(x),f.coeff_monomial(1)
        co=pn.LC()/lc/l1**m; root=-l0/l1; co=sp.Rational(co)
        c0=Fr(int(co.p),int(co.q))
        if root==0: add(r,('x',pn.degree()-m),c0)
        else:
            assert pn.degree()==0
            if root==1: add(r,('1',m),c0*(-1)**m)
            elif root==-1: add(r,('m',m),c0)
            else: raise ValueError(root)
    return r
def add(r,k,v):
    r[k]=r.get(k,0)+v
    if r[k]==0: del r[k]
KER={'0':('x',-1),'1':('1',1),'m':('m',1)}
@lru_cache(None)
def mulker(b,l): return tuple(pf(bexpr(b)*bexpr(KER[l])).items())
def integrate(D):
    """primitive of {word:{basis:K}}"""
    D={w:dict(f) for w,f in D.items()}; F={}
    def put(T,w,b,K,c=1):
        f=T.setdefault(w,{}); f[b]=kadd(f.get(b,{}),K,c)
        if not f[b]: del f[b]
    for n in range(max(map(len,D)),-1,-1):
        for w in [w for w in D if len(w)==n]:
            for b,K in list(D[w].items()):
                t,e=b
                if b in KER.values():
                    l=[k for k,v in KER.items() if v==b][0]
                    put(F,l+w,('x',0),K); continue
                # rational antiderivative
                if t=='x': Q=[(('x',e+1),Fr(1,e+1))]
                elif t=='1': Q=[(('1',e-1),Fr(1,e-1))]
                else: Q=[(('m',e-1),Fr(-1,e-1))]
                for q,c in Q:
                    put(F,w,q,K,c)
                    if w:
                        for b2,c2 in mulker(q,w[0]): put(D,w[1:],b2,K,-c*c2)
    return {w:f for w,f in F.items() if f}
def terms(F):
    """list of (K, poly, e0,e1,en, word)"""
    out=[]
    for w in sorted(F,key=lambda w:(len(w),w)):
        groups=[]
        for b,K in F[w].items():
            k0=min(K); lead=K[k0]; N={k:v/lead for k,v in K.items()}
            for g in groups:
                if g[0]==N: g[1].append((b,lead)); break
            else: groups.append([N,[(b,lead)]])
        for N,l in groups:
            e=sp.together(sum(sp.Rational(c.numerator,c.denominator)*bexpr(b) for b,c in l))
            out.append(mkterm(N,e,w))
    return out
def mkterm(N,e,w):
    num,den=sp.fraction(sp.cancel(e)); num=sp.Poly(num,x); den=sp.Poly(den,x)
    a=b=c=0
    d=den
    def strip(d,f):
        n=0
        while d.degree()>0:
            q,r=sp.div(d,f)
            if r!=0: break
            d=q;n+=1
        return d,n
    d,a=strip(d,sp.Poly(x,x)); d,b=strip(d,sp.Poly(1-x,x)); d,c=strip(d,sp.Poly(1+x,x))
    assert d.degree()==0
    num=sp.Poly(num/d.LC(),x) if d.LC()!=1 else num
    cs=[sp.Rational(t) for t in reversed(num.all_coeffs())]
    L=sp.ilcm(1,1,*[t.q for t in cs]); G=0
    for t in cs: G=gcd(G,int(t*L))
    if cs[-1]<0 and all(t<=0 for t in cs): G=-G
    p=[int(t*L)//G for t in cs]; f=Fr(G,int(L))
    return ({k:v*f for k,v in N.items()},p,a,b,c,w)
LN={'0':'zero','1':'one','m':'negOne'}
def lk(K): return '['+', '.join(f'({k}, ⟨{v.numerator}, {v.denominator-1}⟩)' for k,v in sorted(K.items()))+']'
def lw(w): return '['+', '.join(LN[l] for l in w)+']'
def lterm(t,dens=False):
    K,p,a,b,c,w=t
    ww='['+', '.join(lw(u) for u in w)+']' if dens else lw(w)
    return f'⟨{lk(K)}, {p}, {a}, {b}, {c}, {ww}⟩'
def wrap(items,ind='    '):
    s='';
    lines=[]
    for i,t in enumerate(items):
        t=t+(',' if i<len(items)-1 else ']')
        if len(ind+t)>100:
            k=t.rfind(', ',0,96); lines+= [ind+t[:k+1],ind+'  '+t[k+2:]]
        else: lines.append(ind+t)
    return '\n'.join(lines)
