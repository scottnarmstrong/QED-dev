"""Start values of the two-loop words."""
from word import *
tw=json.load(open(B+'two/two.json')); c=[c for c in tw['certs'] if c['name']==['words','s']][0]
up={(4,(1,1)):(0,(1,1,1),1),(5,(1,1,1)):(3,(1,1,1,1),1),(5,(1,1,2)):(3,(1,1,1,2),1),(6,(1,1,1)):(5,(1,1,1,1),1),(7,(1,1,1,1)):(18,(1,1,1,1,1),1)}
tad=lambda: (P([1]),e*(e-1))
O={}
for k,ex,p in c['mast']:
    k3,e3,n=up[k,tuple(ex)if len(ex)<1 else tuple(x for x in ex if x)]
    O[new[ix[key(k3,e3)]]]=(ine(bys(p)),n)
qo=ine(bys(c['q'])); h=c['h']; print('h',h,'q',{j:str(x.factor()) for j,x in qo.items()},'masters',{b:(n,v(m)) for b,(m,n) in O.items()})
row={b:{j:x*(e*(e-1))**(n-1) for j,x in m.items()} for b,(m,n) in O.items()}
src=open('@W@/repo/QED/FourLoop/SetOneD/Num/StartLimitData.lean').read()
i=src.index('def oneTable'); j=src.index(':=',i); k=src.index('/--',j); T1=eval(src[j+2:k].strip().replace('![','['))
if __name__=='__main__':
    mo=min(v(m) for m in row.values()); mq=min(qo); print('orders',mo,mq)
    cof=[Dn[TOP]//Dn[k_] for k_ in range(TOP+1)]
    S=[P([0])]*13
    for m in range(13):
        x=P([0])
        for b,c_ in row.items():
            for j,y in c_.items():
                k_=m-j
                if 0<=k_<=nd[b]: x+=y*nn[b,0,k_]*cof[k_]
        S[m]=x
    print('only V0',all(nn[b,vv,k_]==0 for b in row for vv in (1,2) for k_ in range(nd[b]+1)),'orders',{b:nd[b] for b in row})
    for lam in (12,):
        U=[]
        from fractions import Fraction
        from flint import fmpz_poly,fmpq_poly
        class F_:
            def __init__(z,n,d=P([1])):
                g=n.gcd(d) if n!=0 else d; z.n=n//g; z.d=d//g
            def __add__(a,b): return F_(a.n*b.d+b.n*a.d,a.d*b.d)
            def __sub__(a,b): return F_(a.n*b.d-b.n*a.d,a.d*b.d)
            def __mul__(a,b): return F_(a.n*b.n,a.d*b.d)
        for n in range(10):
            x=F_(S[n+mq],Dn[TOP])
            for j,y in qo.items():
                if j!=mq and 0<=n-(j-mq)<n: x=x-F_(y)*U[n-(j-mq)]
            y=qo[mq]; U.append(F_(x.n,x.d*y))
        for n in range(2,10):
            a_,b_=(P(z) for z in T1[n-1]); r=U[n]*F_(b_*e*(e-1),a_); print(n,str(r.n)[:80],str(r.d)[:80])
