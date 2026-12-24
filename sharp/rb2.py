"""Rainbow densities as functions of the outer loop: numerator polynomial in w_j=1/(a_j+a_ej), x_j=a_ej/(a_j+a_ej), D0=k^2, D3=(k-p)^2+1 after integrating the inner loops at fixed k (d=4).
key = (w1,x1,w2,x2,i,j) -> coefficient of w1^.. D0^i D3^j. Exponent: sum a_ej^2 w_j + b D3 + a0 D0, b=a3+sum delta_j, delta_j = a_j x_j."""
from fractions import Fraction as Q
import sys
def add(r,k,c):
    v=r.get(k,0)+c
    if v: r[k]=v
    else: r.pop(k,None)
def pm(a,b):
    r={}
    for k,v in a.items():
        for l,u in b.items(): add(r,tuple(x+y for x,y in zip(k,l)),v*u)
    return r
def pa(a,b,s=1):
    r=dict(a)
    for k,v in b.items(): add(r,k,s*v)
    return r
def ps(a,s): return {k:v*s for k,v in a.items()} if s else {}
Z=(0,)*6
def mono(c=1,**e): return {(e.get('w1',0),e.get('x1',0),e.get('w2',0),e.get('x2',0),e.get('i',0),e.get('j',0)):Q(c)}
ONE=mono(); D0=mono(i=1); D3=mono(j=1); X1=mono(x1=1); W1=mono(w1=1); X2=mono(x2=1); W2=mono(w2=1)
kk=D0; qq=pa(D3,ONE,-1); kq=ps(pa(D0,D3),Q(1,2))
# y-invariants: exponents (y1y1,y2y2,y1y2,y1k,y1q,y2k,y2q)
def line(V,m2):
    a,b1,b2,p=V; g=-p   # momentum a k + b1 l1 + b2 l2 - g p, p=k-q
    ck=ps(ONE,Q(a-g)); cq=pa(pa(ps(ONE,Q(g)),ps(X1,b1),-1),ps(X2,b2),-1); s={}
    s[(0,)*7]=pa(pa(pa(pm(pm(ck,ck),kk),pm(pm(cq,cq),qq)),ps(pm(pm(ck,cq),kq),2)),ps(ONE,m2))
    def st(i,p_):
        if p_: s[tuple(int(j==i) for j in range(7))]=p_
    st(0,ps(ONE,b1*b1)); st(1,ps(ONE,b2*b2)); st(2,ps(ONE,2*b1*b2)); st(3,ps(ck,2*b1)); st(4,ps(cq,2*b1)); st(5,ps(ck,2*b2)); st(6,ps(cq,2*b2)); return s
def ypm(a,b):
    r={}
    for k,v in a.items():
        for l,u in b.items():
            m=tuple(x+y for x,y in zip(k,l)); r[m]=pa(r.get(m,{}),pm(v,u))
    return {k:v for k,v in r.items() if v}
memo={}
DIM=4
def avg(e):
    if e in memo: return memo[e]
    if not any(e): return ONE
    a,b,c,f,g,h,l=e; e=list(e); r={}
    if a or c or f or g:       # integrate y1
        half=ps(W1,Q(1,2))
        def rec(d,co,ex=ONE):
            nonlocal r
            t=list(e)
            for i,v in d.items(): t[i]+=v
            if min(t)<0: return
            r=pa(r,pm(pm(avg(tuple(t)),ex),ps(half,co)))
        if f:    # y1.k
            rec({3:-1,0:-1,3:0} if False else {0:-1},2*a) if a else None
            if c: rec({3:-1,2:-1,5:1},c)
            if f>1: rec({3:-2},f-1,kk)
            if g: rec({3:-1,4:-1},g,kq)
        elif g:
            if a: rec({0:-1},2*a)
            if c: rec({4:-1,2:-1,6:1},c)
            if g>1: rec({4:-2},g-1,qq)
        elif c:
            if a: rec({0:-1},2*a)
            if c>1: rec({2:-2,1:1},c-1)
        else: rec({0:-1},DIM+2*(a-1))
        # note: for the a-terms y1.v * d(y1^2)^a = 2a (y1^2)^(a-1) y1.v : the factor y1.v is restored
    else:
        half=ps(W2,Q(1,2))
        def rec(d,co,ex=ONE):
            nonlocal r
            t=list(e)
            for i,v in d.items(): t[i]+=v
            r=pa(r,pm(pm(avg(tuple(t)),ex),ps(half,co)))
        if h:
            if b: rec({1:-1},2*b)
            if h>1: rec({5:-2},h-1,kk)
            if l: rec({5:-1,6:-1},l,kq)
        elif l:
            if b: rec({1:-1},2*b)
            if l>1: rec({6:-2},l-1,qq)
        else: rec({1:-1},DIM+2*(b-1))
    memo[tuple(e)]=r; return r
def inner(V,m2,T,PP):
    """T: list of (numerator powers, coefficient mod PP) -> polynomial"""
    L=[line([v[0],v[1],v[2],v[3]],m) for v,m in zip(V,m2)]; pw={}
    def P_(i,n):
        if n==0: return {(0,)*7:ONE}
        if (i,n) not in pw: pw[i,n]=ypm(P_(i,n-1),L[i])
        return pw[i,n]
    tot={}
    for n,c in T:
        c=c-PP if c>PP//2 else c; q={(0,)*7:ONE}
        for i,x in enumerate(n):
            if x: q=ypm(q,P_(i,x))
        for k,v in q.items(): tot[k]=pa(tot.get(k,{}),v,c)
    r={}
    for k,v in tot.items(): r=pa(r,pm(v,avg(k)))
    return r
def show(p): return ' + '.join(f"{v}*"+'*'.join(f'{n}^{e}' for n,e in zip(('w1','x1','w2','x2','D0','D3'),k) if e) for k,v in sorted(p.items(),key=lambda z:(z[0][4:],z[0])))
if __name__=='__main__':
    import json
    import uv; from uv import *
    PP=uv.P
    src_=open('low_m.py').read(); sys.argv=['x','b','t']; exec(src_[:src_.index('c,k=sys.argv')])
    for kd in 'tp':
        g=F2x('b',kd); V,m2,nu,T=g.pr; V=[[v[0],v[1],0 if i!=2 else 1,v[3]] for i,v in enumerate(V)]
        T=[(tuple(0 if i==2 else z for i,z in enumerate(a)),c) for a,c in T]; r=inner(V[:2]+[[0,0,0,0]]+V[3:],[0]*3+list(m2)[3:],T,PP); print(kd,'nu',nu,len(r),show(r)); 
        import pickle; pickle.dump(r,open(f'rb_f2b_{kd}.pkl','wb'))
        for ij in sorted({k[4:] for k in r}): print('  c',ij,{k[:2]:str(v) for k,v in r.items() if k[4:]==ij})
