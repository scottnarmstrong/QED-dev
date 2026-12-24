"""Item 5/19: the bare terms '1' of densities.txt ARE the lifted Gaussian means of my own numerators, d symbolic, exact.
Mean by parameter derivatives: <prod D_e^n_e> = (-1)^n d_alpha^n [U^{-d/2}e^{-E}]/(U^{-d/2}e^{-E}); f2b: D5 through an auxiliary parameter a5 -> 0."""
from num2l import *; from dparse import *
A=fmpq_mpoly_ctx.get(['a0','a1','a3','a4','a5','d'],Ordering.degrevlex); a0,a1,a3,a4,a5,dd=A.gens(); one=A.constant(1); al=[a0,a1,a3,a4,a5]
U=(a0+a3+a4)*(a1+a4+a5)-a4*a4
Fn=(a3+a4)*(a3*(a1+a4+a5)+a4*a1)+(a4+a5)*(a5*(a0+a3+a4)+a4*a0)
def mean(N):
    """returns (P,k): mean = P/U^k"""
    cache={}
    def W(n):
        if n==(0,)*5: return one,0
        if n in cache: return cache[n]
        i=next(j for j in range(5) if n[j]); m=list(n); m[i]-=1; P,k=W(tuple(m))
        # -(d(P/U^k) + P/U^k*(-d/2 U'/U - (F'U-FU')/U^2))
        dU=U.derivative(i); dF=Fn.derivative(i); dP=P.derivative(i)
        r=-(dP*U*U-P*dU*U*k)+P*(dd*fmpq(1,2)*dU*U+dF*U-Fn*dU); k+=2
        while k:
            q,s=divmod(r,U)
            if s!=0: break
            r=q;k-=1
        cache[n]=(r,k); return cache[n]
    T={}
    for e,c in N.to_dict().items(): T.setdefault(tuple(map(int,e[1:])),A.constant(0)); T[tuple(map(int,e[1:]))]+=dd**int(e[0])*c
    parts=[(W(n),c) for n,c in T.items()]; k=max(x[0][1] for x in parts); r=A.constant(0)
    for (P,j),c in parts: r+=P*c*U**(k-j)
    return r,k
def z5(P): return P.compose(a0,a1,a3,a4,A.constant(0),dd,ctx=A)
if __name__=='__main__':
    D=parse()
    for (fn,g),k,nu in((('j2','f2a'),'t',(1,1,2,2,2)),(('j2','f2b'),'t',(1,1,3,2,0)),(('y2','f2a'),'S',(1,1,1,1,1)),(('y2','f2b'),'S',(1,1,2,2,0))):
        hi,N=common(numer(g[1:],k)); 
        for i in range(5): N=N*[K0,K1,D3,D4,D5][i]**(nu[i]-hi[i])
        P,j=mean(N); t=D[fn,g][0]; assert t['name']=='1'
        env=dict(a0=a0,a1=a1,a3=a3,a4=a4,a5=a5,fmpq=fmpq); b=g=='f2b'; fx=z5 if b else (lambda x:x); P=fx(P); U_=fx(U)
        num={};den={}
        for v,s in t['vars'].items(): n_,d_=ex(s).rsplit('/',1); num[v]=eval(n_,env)*one; den[v]=eval(d_,env)*one
        assert eval(ex(t['U']),env)==U_ ; En,Ed=ex(t['E']).rsplit('/',1); assert eval(En,env)*U_==fx(Fn)*eval(Ed,env)
        B=fmpq_mpoly_ctx.get(['r00','r01','r11','y0','y1','K1','d'],Ordering.degrevlex); M=eval(ex(t['M']),dict(zip(['r00','r01','r11','y0','y1','K1','d'],B.gens()),fmpq=fmpq))
        # common denominator U^a V^b
        V=a1+a4; S=A.constant(0); vs=['r00','r01','r11','y0','y1','K1']; ty=lambda v:('U' if den[v]==U_ else 'V') if v in den else None
        ex_=[[int(x) for x in e] for e in M.to_dict()]; ku=max(sum(e[i] for i,v in enumerate(vs) if ty(v)=='U') for e in ex_); kv=max(sum(e[i] for i,v in enumerate(vs) if ty(v)=='V') for e in ex_)
        pw={v:[one] for v in num}
        for e,c in M.to_dict().items():
            e=[int(x) for x in e]; m=dd**e[6]*c; u=ku;w=kv
            for i,v in enumerate(vs):
                if e[i]:
                    m=m*num[v]**e[i]
                    if ty(v)=='U':u-=e[i]
                    else: w-=e[i]
            S+=m*U_**u*V**w
        lhs=S*U_**j; rhs=P*U_**ku*V**kv
        print(fn,g,'terms',len(M),'identical with my mean:',lhs==rhs,' ratio -1:',lhs==-rhs,flush=True)
