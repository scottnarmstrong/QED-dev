"""f2b and one-loop polynomials, general d. inner: (n,m,i,j) = w^n x^m D0^i D3^j ; outer average -> (n,m; k,l) = w^n x^m r^k y^l"""
from polys import *
import rb2
R0=Rd(0)
def outer(i,j):  # <D0^i D3^j>, k=y p+z
    def mul(a,b):
        t=defaultdict(int)
        for k,v in a.items():
            for l,u in b.items(): t[tuple(p+q for p,q in zip(k,l))]+=v*u
        return t
    a={(1,0,0):1,(0,1,1):2,(0,0,2):-1}; b={(1,0,0):1,(0,1,1):2,(0,0,2):-1,(0,1,0):-2,(0,0,1):2}; t={(0,0,0):1}
    for _ in range(i): t=mul(t,a)
    for _ in range(j): t=mul(t,b)
    r=defaultdict(lambda:R0)
    for (n,l,y),v in t.items():
        for e,c in wick((n,0,0,l,0)).items(): r[(e[0],y)]+=c*v
    return {k:v for k,v in r.items() if v}
def Avg(e,DD):   # <l-moments> handled by own inner average below
    pass
# inner loop: photon1 l (D1=l^2), D4=(l+Q)^2+1, D5=(l+p)^2 (numerator only); Q=k+p, Q^2=D3-1, p^2=-1, Q.p=(D3-D0-2)/2; l=-xQ+z, <z z>=w/2
from sympy.polys.rings import ring as rg
Ri,zz,zQ,zp,x,D0,D3=rg('zz,zQ,zp,x,D0,D3',Rd.to_domain())
q2=D3-1; qp=(D3-D0-2)*QQ(1,2)
@functools.lru_cache(None)
def mean3(n,a,b):   # <zz^n zQ^a zp^b>/w^(n+(a+b)/2)
    if (a+b)%2: return Ri(0)
    if a:   # contract one zQ
        t=Ri(0); h=QQ(1,2)
        if n: t+=2*n*mean3(n-1,a,b)
        if a>1: t+=(a-1)*q2*mean3(n,a-2,b)
        if b: t+=b*qp*mean3(n,a-1,b-1)
        return t*h
    if b:
        t=Ri(0)
        if n: t+=2*n*mean3(n-1,a,b)
        if b>1: t+=(b-1)*(-1)*mean3(n,a,b-2)
        return t*QQ(1,2)
    return Ri(1) if n==0 else Ri(d+2*(n-1))*QQ(1,2)*mean3(n-1,0,0)
@functools.lru_cache(None)
def inner_(i1,i4,i5):   # -> {(n,m,i,j)}
    t=(zz-2*x*zQ+x**2*q2)**i1*(zz+2*(1-x)*zQ+(1-x)**2*q2+1)**i4*(zz-2*x*zQ+x**2*q2+2*(zp-x*qp)-1)**i5
    by=defaultdict(lambda:Ri(0))
    for e,c in t.terms(): by[e[:3]]+=Ri({(0,0,0)+e[3:]:c})
    W=defaultdict(lambda:Ri(0))
    for (n,a,b),c in by.items():
        if (a+b)%2==0: W[n+(a+b)//2]+=c*mean3(n,a,b)
    return {(n,)+e[3:]:Rd(c) for n,p in W.items() for e,c in p.terms()}
def table2b(kind='p'):
    from objs import geo,tokens,numer
    V,m2=geo('2b'); r=defaultdict(lambda:R0)
    for l,c in numer(kind,tokens('2b'),V,m2):
        ex=[1-l[0],1-l[1],3-l[3],2-l[4]]; assert min(ex)>=0 and not any(l[6:]) and not l[2] and l[5]<=0,(l,)
        C=sum((d**i*z for i,z in enumerate(c)),R0)*(-1)**(sum(l)%2)
        for (n,m,i,j),v in inner_(ex[1],ex[3],-l[5]).items(): r[(n,m,ex[0]+i,ex[2]+j)]+=C*v
    return {k:v for k,v in r.items() if v}
def table1(toks,par,kind='p'):
    from objs import geo,numer
    V,m2=geo('1'); r=defaultdict(lambda:R0)
    for l,c in numer(kind,toks,V,m2):
        assert not any(l[4:]) and not l[1] and not l[2],l
        r[(par[0]-l[0],par[1]-l[3])]+=sum((d**i*z for i,z in enumerate(c)),R0)*(-1)**(sum(l)%2)
    return {k:v for k,v in r.items() if v}
def ry(t):  # {(i,j):c}->{(k,l):c}
    r=defaultdict(lambda:R0)
    for (i,j),c in t.items():
        for k,v in outer(i,j).items(): r[k]+=c*v
    return {k:v for k,v in r.items() if v}
if __name__=='__main__':
    sh=lambda p:{k:str(v.as_expr().factor()) for k,v in sorted(p.items())}
    print('F  ',sh(ry(table1(['a0',3,'a0'],(1,2)))));  print('F parent(1,3)',sh(table1(['a0',3,'a0'],(1,3))))
    print('F11',sh(ry(table1(['a0',3,'a0'],(1,2),'t')))); 
    I=table1(['a0',3,'m',3,'a0'],(1,3)); print('Ins',sh(I)); print('Ins ry',sh(ry(I)))
    T=table2b(); print(len(T)); 
    for k,v in sorted(T.items()): print(k,v.as_expr().factor())
    print('inner keys weight',sorted({(k[0],2*k[2]+k[3]) for k in T}))
    H=defaultdict(dict)
    for k,v in T.items(): H[k[:2]][k[2:]]=v
    H={k:ry(v) for k,v in H.items()}
    for k in sorted(H): print('w^%d x^%d'%k,sh(H[k]))
    pickle.dump(({k:dict(v) for k,v in T.items()},),open('G2b.pkl','wb'))
