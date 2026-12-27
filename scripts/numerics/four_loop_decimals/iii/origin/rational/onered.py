# one-loop on-shell reduction to J(1,2), J(3,0), J(0,3), rational functions of e=d-4 and T, expanded in e
import pickle,sympy as sp
from fractions import Fraction as Fr
from sympy.polys.fields import field
from sympy import QQ
K,e,T=field('e,T',QQ); d=e+4
O,Tg=pickle.load(open('ct2/ct.pkl','rb')); need=set()
for t in O.values():
    for (a,b) in t:
        for j in range(1-a+1): need.add((1-j,b))
print('need',sorted(need))
rows=[]
def add(r,l,c):
    if l[0]<=0 and l[1]<=0: return
    r[l]=r.get(l,K(0))+c
for a in range(-1,4):
    for b in range(0,6):
        r={};add(r,(a,b),d-2*a-b);add(r,(a+1,b),-2*a*T);add(r,(a-1,b+1),K(-b));add(r,(a,b+1),-b*T);rows.append(r)
        r={};add(r,(a+1,b-1),K(-a));add(r,(a,b),K(a));add(r,(a+1,b),a*T);add(r,(a,b),K(-b));add(r,(a-1,b+1),K(b));add(r,(a,b+1),b*(T-2));rows.append(r)
M=[(1,2),(3,0),(0,3)]
rank=lambda l:(-1,) if l in M else (max(l[0],0)+max(l[1],0)+max(0,-l[0]),l[0]>0 and l[1]>0,l)
sol={}
for it in range(3):
    for r in rows:
        r={k:v for k,v in r.items() if v}
        while any(k in sol for k in r):
            k=next(k for k in r if k in sol);c=r.pop(k)
            for g,x in sol[k].items(): r[g]=r.get(g,K(0))+c*x
            r={k:v for k,v in r.items() if v}
        if not r: continue
        k=max(r,key=rank); assert k not in M,(r,); c=r.pop(k); sol[k]={g:-x/c for g,x in r.items()}
        for g in sol:
            if k in sol[g]:
                c=sol[g].pop(k)
                for h,x in sol[k].items(): sol[g][h]=sol[g].get(h,K(0))+c*x
                sol[g]={h:x for h,x in sol[g].items() if x}
def ser(f,n=7):
    """Laurent expansion in e with coefficients rational in T as (coeffs, {pt:mult})"""
    num,den=f.numer,f.denom
    def bye(p):
        o={}
        for (i,j),c in p.terms(): o.setdefault(i,{})[j]=Fr(int(c.numerator),int(c.denominator))
        return o
    N,D=bye(num),bye(den); k0=min(D); 
    pol=lambda q:sum((sp.Rational(c.numerator,c.denominator)*sp.Symbol('T')**j for j,c in q.items()),sp.Integer(0))
    D0=sp.cancel(1/pol(D[k0])); Dl=[pol(D.get(k0+i,{})) for i in range(n)];Nl=[pol(N.get(i,{})) for i in range(n)]; o=[]
    for i in range(n): o.append(sp.cancel((Nl[i]-sum(Dl[j]*o[i-j] for j in range(1,i+1)))*D0))
    r={}
    for i,x in enumerate(o):
        if x==0: continue
        a,b=sp.fraction(sp.together(x)); a=sp.Poly(a,sp.Symbol('T'));b=sp.Poly(b,sp.Symbol('T')); de={}
        for z in (0,1,2,4,16):
            while b.degree()>0 and b.eval(z)==0: b=b.quo(sp.Poly(sp.Symbol('T')-z));de[z]=de.get(z,0)+1
        assert b.degree()==0,b; l=b.LC(); r[i-k0]=([Fr(int((c/l).p),int((c/l).q)) for c in reversed(a.all_coeffs())],de)
    return r
out={}
for l in need:
    if l in M: out[l]={l:{0:([Fr(1)],{})}}
    elif l[0]<=0 and l[1]<=0: out[l]={}
    else:
        assert l in sol and set(sol[l])<=set(M),(l,sol.get(l)); out[l]={m:ser(x) for m,x in sol[l].items()}
pickle.dump(out,open('one.pkl','wb')); print('reduced',len(out),{l:{m:min(x) for m,x in v.items()} for l,v in out.items()})
