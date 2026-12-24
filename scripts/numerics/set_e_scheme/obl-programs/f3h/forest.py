"""All forest terms of f3h over Q[d]. object = {(m1,m2): polynomial}; block mode K: bare (delta_i kept in b, exponent e_i^2 w_i), F: e_i^2 w_i, S: a_i.
Generators A,B of ctx stand for delta1, delta2 in every object that has the two blocks integrated."""
from ins import *
de1,de2=A,B
F1=2*one+(d*d-4)*x1*h; R1=x1*(2-x1)*(2+(d-2)*x1); F2=2*one+(d*d-4)*x2*h; R2=x2*(2-x2)*(2+(d-2)*x2)
H1=w1*F1+R1; H2=w2*F2+R2; mh=lambda w,x:d*h*w+2*x-x*x
N=load('N'); swp=lambda p: ctx.from_dict({(e[0],e[3],e[4],e[1],e[2],e[5],e[6],e[8],e[7],e[9]):c for e,c in p.terms()})
IA=load('D_A'); IB=swp(IA); IAB=load('D_AB'); GA=load('G_A'); GB=swp(GA); GAB=load('G_AB')
def co(p,i,k):
    r={}
    for e,c in p.terms():
        if e[i]==k: e=list(e); e[i]=0; r[tuple(e)]=c
    return ctx.from_dict(r)
def oadd(*t):
    r={}
    for o,s in t:
        for m,p in o.items(): r[m]=r.get(m,zero)+s*p
    return {m:p for m,p in r.items() if p!=zero}
def omul(o,f): return {m:p*f for m,p in o.items()}
swo=lambda o:{(b,a):swp(p) for (a,b),p in o.items()}
def TA(o,oI):       # o: numerator objects with mode1 = K; oI the insertion objects (free of block 1)
    r={}
    for (m,b),p in o.items(): r=oadd((r,1),({('S',b):w1*co(p,1,1)},1))
    for (m,b),p in oI.items(): r=oadd((r,1),({('S',b):-w1*F1*p},1),({('F',b):H1*p},1))
    return r
def TB(o,oI): return swo(TA(swo(o),swo(oI)))
O=lambda p:{('K','K'):p}
T1=O(N); TAo=TA(O(N),O(IA)); TBo=TB(O(N),O(IB)); BI=TB(O(IA),O(IAB)); AI=TA(O(IB),O(IAB)); TABo=TB(TAo,AI)
def red_(p):         # normal form: w_i delta_i = x_i (1-x_i)
    r=zero
    for e,c in p.terms():
        e=list(map(int,e)); m=ctx.constant(c)
        for wi,di,x in ((1,7,x1),(3,8,x2)):
            k=min(e[wi],e[di]); e[wi]-=k; e[di]-=k; m*=(x*(1-x))**k
        r+=m*ctx.from_dict({tuple(e):1})
    return r
cw=lambda e:2*e[5]+e[6]
def cut(p,J,w=cw): return ctx.from_dict({e:c for e,c in p.terms() if w(e)<=J})
def TC(o,J=2):
    r={}
    for (a,b),p in o.items():
        dl=(de1 if a=='K' else zero)+(de2 if b=='K' else zero); q=zero; f=fmpq(1); m=one
        for n in range(J+1): q+=cut(p,J-n)*m*f; m*=-dl*D3; f/=(n+1)
        k=('F' if a=='K' else a,'F' if b=='K' else b); r=oadd((r,1),({k:red_(q)},1))
    return r
UV={'1':(1,T1),'A':(-1,TAo),'B':(-1,TBo),'AB':(1,TABo)}
sh=lambda p,n=4000: str(p.factor() if False else p)[:n]
if __name__=='__main__':
    c0,c1=co(co(N,1,1),2,0),co(co(N,1,1),2,1); assert co(N,1,1)==c0+c1*x1
    print('Ins_A = M/2 + cG:',4*(d-1)*(d+2)*IA==2*((d+2)*c0+4*c1)+(d+2)*(d-2)**2*GA, ' IB from the mirrored word:',swp(IB)==load('D_A2'))
    cc=co(IB,1,1); c0,c1=co(cc,2,0),co(cc,2,1); print('Ins_AB from I_B:',cc==c0+c1*x1,4*(d-1)*(d+2)*IAB==2*((d+2)*c0+4*c1)+(d+2)*(d-2)**2*load('D1'))
    print('AB = BA',oadd((TABo,1),(TA(TBo,BI),-1))=={})
    U=oadd(*[(o,s) for s,o in UV.values()])
    for k in range(3): print('C weight',k,{f:{m:len(q) for m,p in TC(o,k).items() for q in [ctx.from_dict({e:c for e,c in p.terms() if cw(e)==k})]} for f,(s,o) in UV.items()})
    C=oadd(*[(TC(o),s) for s,o in UV.values()]); print('sum C: classes',{m:(sorted({(int(e[5]),int(e[6])) for e,_ in p.terms()}),len(p)) for m,p in C.items()})
    K=C[('F','F')]; print('one polynomial rule:',C[('S','F')]==-co(K,1,1)*w1,C[('F','S')]==-co(K,3,1)*w2,C[('S','S')]==co(co(K,1,1),3,1)*w1*w2,'sym',swp(K)==K)
    print('K monomials',len({tuple(e)[1:] for e,_ in K.terms()})); K4=at(K,d=4); print('K at 4 /768:',len(K4),str(K4*fmpq(1,768)))
    q,r=divmod(N,d-2); print('N/(d-2)',r==0); q,r=divmod(K,(d-2)); print('K/(d-2)',r==0); print('content N',N.content() if hasattr(N,'content') else '')
