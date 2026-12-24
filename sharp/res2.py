"""Residual of route K at two loops, both schemes, from products of one-loop block integrals."""
import mpmath as mp, sympy as sp
from tr import fit
from two_k import Term,load,UFblock,SC2b,SC2a,Den,merged,SC1p,SC1t,dS
mp.mp.dps=40
def Bt(a,b): return mp.gamma(a)*mp.gamma(b)/mp.gamma(a+b)
def blk_dr(p,qs,c,dv):
    q=sum(qs)+len(qs)-1; f=mp.mpf(1)
    for k in qs: f*=mp.gamma(k+1)
    f/=mp.gamma(q+1); s=p+q+2-c-dv/2
    return f*mp.gamma(s)*Bt(p+1,q+1-2*s)
memo={}
def blk_md(p,qs,c,reg):
    key=(p,tuple(sorted(qs)),c,reg)
    if key in memo: return memo[key]
    l2,L2=reg; q=sum(qs)+len(qs)-1; f=mp.mpf(1)
    for k in qs: f*=mp.gamma(k+1)
    f/=mp.gamma(q+1); s=p+q+2-c-2; assert s==int(s); s=int(s)
    def g(y):
        x=1/(1+mp.exp(-y)); xc=1/(1+mp.exp(y)); a=x*x+l2*xc; b=x*x+L2*xc
        h=mp.log(b/a) if s==0 else mp.gamma(s)*(a**-s-b**-s) if s>0 else (b*mp.log(b)-a*mp.log(a) if s==-1 else 1/mp.mpf(0))
        return xc**(p+1)*x**(q+1)*h
    r=f*mp.quad(g,[-80,-40,-25,-18,-14,-10,-7,-4,-2,0,2,5,10,20,30,40,60]); memo[key]=r; return r
def face(T,ev,dv):
    x=T.x;tot=mp.mpf(0)
    B=T.blocks
    for e,c in T.N.items():
        t=mp.mpf(int(c.numerator))/int(c.denominator)*dv**e[0]
        if t==0: continue
        a=[e[1+i]+x.nu[i]-1 if i in x.L else 0 for i in range(len(e)-1)]
        for j,b in enumerate(B):
            g=[i for i in b if i<2][0]; k=T.k if T.soft==j else 0
            # powers of U per block: U_lead = product of (lead) block U's ; for the soft block the lead is alpha_g
            soft=T.soft==j
            if soft: t*=ev(a[g]+k-0,[a[i] for i in b if i>=2],k,x.mm,True)
            else: t*=ev(a[g],[a[i] for i in b if i>=2],0,x.mm,False)
        tot+=t
    return tot/x.g
def EV_dr(dv):
    # soft block: U_lead=alpha_g^(..): alpha_g^(p+k - mm - d/2) (V)^-k
    def ev(p,qs,k,mm,soft):
        if not soft: return blk_dr(p,qs,mm,dv)
        # integral g^(p-mm-d/2) e^q V^-k exp(-e^2/V)
        P_=p-mm-dv/2; q=sum(qs); assert len(qs)==1; s=P_+q+2-k
        return mp.gamma(s)*Bt(P_+1,q+1-2*s)
    return ev
def EV_md(reg):
    def ev(p,qs,k,mm,soft):
        if not soft: return blk_md(p,qs,mm,reg)
        P_=p-mm-2; return blk_md(P_,qs,k-2,reg)
    return ev
def one(x,ev_dv):  # one-loop piece integral
    pass
def onel(nm,x,ev,dv):
    tot=mp.mpf(0)
    for e,c in x.N.items():
        t=mp.mpf(int(c.numerator))/int(c.denominator)*dv**e[0]
        tot+=t*ev(e[1]+x.nu[0]-1,[e[2]+x.nu[1]-1],0,x.mm,False)
    return tot/x.g
ks={}
for n in range(3,8):
    ok,S,_,_=fit('1a','S',0,n,'F1aS0',pad=2,fac=pow(2,-1,__import__('tr').p)); assert ok
    for l,v in S.items(): ks.setdefault(l,{})[n]=v
SC1S={l:sp.interpolate([(n,v.get(n,0)) for n in range(3,8)],dS) for l,v in ks.items()}
P1=Den('1a',merged('1a','F1aV0p',SC1p)); Tt=Den('1a',merged('1a','F1aV0t',SC1t)); S1=Den('1a',merged('1a','F1aS0',SC1S)); P1m=Den('1a',merged('1a','F1aV1p',{}))
def oneloop(ev,dv):
    n=8*(dv-1)*(dv-2)
    return dict(F2=onel('',P1,ev,dv)/n,F1=onel('',Tt,ev,dv)/8,m1=onel('',S1,ev,dv)/2,F2m=-onel('',P1m,ev,dv)/n)
if __name__=='__main__':
    print('scaleless S0',SC1S)
    for ep in ('1e-6','1e-12'):
        dv=4-2*mp.mpf(ep); q=oneloop(EV_dr(dv),dv); print('DR eps',ep,{k:mp.nstr(v*1,12) for k,v in q.items()},'eps*:',mp.nstr(q['F1']*mp.mpf(ep),10))
    for l,L in ((1e-3,1e3),(1e-5,1e5),(1e-7,1e6)):
        q=oneloop(EV_md((mp.mpf(l)**2,mp.mpf(L)**2)),4); print('model',l,L,{k:mp.nstr(v,12) for k,v in q.items()})
