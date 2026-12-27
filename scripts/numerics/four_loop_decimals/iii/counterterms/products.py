"""The counterterms by the 14 products: Q ctVal = sum P_pi pi, exact. Also the canonical masters (equalities by changes of the momenta)."""
from certificates import *
CAN={(1,(0,0,3,3,0)):(1,(0,0,3,0,3)),(1,(0,0,0,3,3)):(1,(0,0,3,0,3)),(1,(3,0,0,3,0)):(1,(3,0,0,0,3)),(1,(1,0,2,3,0)):(1,(1,0,2,0,3)),(0,(0,0,3,3,0)):(0,(0,0,3,0,3))}
O=pickle.load(open(STORE/'certificates.pkl','rb'))
class Fx:
    """fraction with polynomial numerator and denominator"""
    def __init__(s,n,d_=one_): g=n.gcd(d_) if n else d_; s.n=divmod(n,g)[0]; s.d=divmod(d_,g)[0]
    def __add__(s,o): return Fx(s.n*o.d+o.n*s.d,s.d*o.d)
    def __mul__(s,o): return Fx(s.n*o.n,s.d*o.d)
def frac(name):
    """factor by the canonical masters"""
    c=O[name]; q=pol(c['q']); o={}
    for l,x in c['v'].items():
        nm='L%d_%s'%(l[0],''.join(map(str,l[1])))
        if nm in O and nm!=name:
            for m,y in frac(nm).items(): o[m]=o.get(m,Fx(one_*0))+Fx(pol(x),q)*y
        else: l=CAN.get(l,l); o[l]=o.get(l,Fx(one_*0))+Fx(pol(x),q)
    return {m:x for m,x in o.items() if x.n}
TERMS=[(-32,'S0',('V1p',)),(-8,'V0t',('V0p',)),(-8,'V0p',('V0t',)),(-32,'V1p',('S0',)),(16,'S0','S1','V1p'),(16,'S0','S0','V2p'),(4,'V0t','S0','V1p'),(1,'V0t','V0t','V0p'),(4,'S0','V1t','V0p')]
TT0=(0,(0,0,3,0,3)); J=(1,(0,3)); J0=(0,(0,3))
def canon(k,a,b):
    """product of the one-loop label a (sector k) and the two-loop label b, as sector and powers of prob"""
    sec=25 if k==1 else 26; n=[a[0],b[0],b[1],a[1],b[2],b[3],b[4],0,0]; r=(sec,tuple(n))
    m={(26,(0,3,0,3,0,0,3,0,0)):(25,(3,0,0,0,3,0,3,0,0)),(26,(0,1,0,3,2,0,3,0,0)):(25,(1,0,0,2,3,0,3,0,0)),(26,(0,0,0,3,3,0,3,0,0)):(25,(0,0,0,3,3,0,3,0,0)),(26,(0,0,0,3,2,2,1,0,0)):(25,(0,0,0,3,2,2,1,0,0))}
    return m.get(r,r)
def total():
    tot={}; F={n:frac(n) for n in O if n[0]!='L'}; prods=[]
    for t in TERMS:
        o={}
        def ad(l,x): o[l]=o.get(l,Fx(one_*0))+x
        if isinstance(t[2],tuple):
            x,w=t[1],t[2][0]
            for a,u in F['M1'+x].items():
                for b,v in F['N'+w].items(): ad(canon(1,a[1],b[1]),u*v)
            for a,u in F['N1'+x].items():
                for b,v in F['M'+w].items(): ad(canon(0,a[1],b[1]),u*v)
        else:
            for i in (1,2,3):
                r=[t[j] for j in (1,2,3) if j!=i]; z=F['N1'+r[0]][J0]*F['N1'+r[1]][J0]
                for a,u in F['M1'+t[i]].items(): ad(canon(1,a[1],TT0[1]),u*z)
        prods.append(o)
        for l,x in o.items(): tot[l]=tot.get(l,Fx(one_*0))+Fx(one_*t[0])*x
    return F,prods,tot
if __name__=='__main__':
    F,prods,tot=total(); Q=one_
    for x in tot.values(): Q=divmod(Q*x.d,Q.gcd(x.d))[0]
    print('Q',Q.factor()); P={l:divmod(x.n*Q,x.d)[0] for l,x in tot.items() if x.n}
    for l,x in sorted(P.items()): print(l,size([x]))
    pickle.dump((Q.to_dict(),{l:x.to_dict() for l,x in P.items()}),open(STORE/'products.pkl','wb'))
    for u,o in zip(TERMS,prods):
        q=one_
        for x in o.values(): q=divmod(q*x.d,q.gcd(x.d))[0]
        print(u,q.factor())
