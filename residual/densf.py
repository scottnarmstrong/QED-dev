"""f2a density by Gaussian moments (denominator U^order), lead parts, d symbolic; faster than differentiation with division."""
from two_k import *
import time
def build(nm,name,sc,keep_d=True):
    T=merged(nm,name,sc); V,m2,z,nl=geom(nm); NV=len(V); nu=[max(0,max(l[i] for l in T)) for i in range(NV)]; L=[i for i in range(NV) if nu[i]]
    R,*g=ring(['d']+[f'a{i}' for i in range(NV)],QQ); D=g[0]; al=[g[1+i] if i in L else R(0) for i in range(NV)]
    A=[[sum((al[i]*V[i][p]*V[i][q] for i in range(NV)),R(0)) for q in range(nl)] for p in range(nl)]; b=[sum((al[i]*V[i][p]*V[i][nl] for i in range(NV)),R(0)) for p in range(nl)]
    c=sum((al[i]*(m2[i]-V[i][nl]**2) for i in range(NV)),R(0)); U=A[0][0]*A[1][1]-A[0][1]**2
    adj=[[A[1][1],-A[0][1]],[-A[0][1],A[0][0]]]; F=c*U+sum(adj[p][q]*b[p]*b[q] for p in range(2) for q in range(2))
    # U*mean: mu_i=(v_p U - v.adj b)/U ; Gram g_ij = v adj v/(2U)
    M=[V[i][nl]*U-sum(V[i][p]*adj[p][q]*b[q] for p in range(2) for q in range(2)) for i in range(NV)]
    G=[[sum(V[i][p]*adj[p][q]*V[j][q] for p in range(2) for q in range(2)) for j in range(NV)] for i in range(NV)]   # 2U*g
    # generating function: E prod D^k via  W(beta)=exp: use log-derivatives: D cumulants. kappa_1=U^-1.., cumulant recursion E[prod]=sum over blocks
    # cumulants of D_i=(l_i)^2+m2: kappa(S)= 2^{n-1}(n-1)!sym[ d/n tr(g..g)... ] ; connected chains
    from itertools import permutations
    kap={}
    def kappa(S):   # numerator over U^{n} : tr part U^{-n}, chain part U^{-(n+1)} -> put over U^{n+1}
        S=tuple(sorted(S))
        if S in kap: return kap[S]
        n=len(S); tr=R(0); ch=R(0)
        f,rest=S[0],S[1:]
        from collections import Counter
        for p,mu in Counter(permutations(rest)).items():
            c0=(f,)+p; t=R(mu)
            for x,y in zip(c0,c0[1:]+(f,)): t*=G[x][y]
            tr+=t
        for p,mu in Counter(permutations(S)).items():
            t=R(mu)
            for x,y in zip(p,p[1:]): t*=G[x][y]
            ch+=t*M[p[0]]*M[p[-1]]
        # E exp(-s D): log = -d/2 log det - ...;  kappa_n(l^2)= (d/2) 2^n g..g cyc(n-1)! ordered/... with g=G/(2U)
        r=(D/2*tr*U*1 - ch)      # factors 2^n/(2U)^n =1/U^n ; chain: n! orderings each, p^2=-1, 2^{n-1}*... g^{n-1}M M/U^2 -> 1/U^{n+1}
        if n==1: r+=m2[f]*U**2
        kap[S]=r; return r
    memo={}
    def E(k):
        if not any(k): return R(1),0
        if k in memo: return memo[k]
        i=next(i for i in range(NV) if k[i]); q=list(k); q[i]-=1; res=R(0); n=sum(k); parts=[]
        import math
        for sub in itertools.product(*[range(x+1) for x in q]):
            S=(i,)+sum(((j,)*x for j,x in enumerate(sub)),()); co=1
            for x,y in zip(q,sub): co*=math.comb(x,y)
            Pn,m=E(tuple(x-y for x,y in zip(q,sub))); parts.append((co*Pn*kappa(S),m+len(S)+1))
        mm=max(m for _,m in parts); res=sum((P_*U**(mm-m) for P_,m in parts),R(0))
        while mm>0:
            a_,r_=divmod(res,U)
            if r_: break
            res=a_;mm-=1
        memo[k]=(res,mm); return memo[k]
    parts=[]
    for l,f in sorted(T.items(),key=lambda t:-sum(t[0])):
        Pn,m=E(tuple(nu[i]-l[i] for i in range(NV))); cf=R(0)
        for (e,),co in sp.Poly(f,dS).terms(): cf+=D**e*QQ(co.p,co.q)
        parts.append((Pn*cf*(-1)**(sum(l)%2),m))
    mm=max(m for _,m in parts); N=sum((P_*U**(mm-m) for P_,m in parts),R(0))
    while mm>0:
        a_,r_=divmod(N,U)
        if r_: break
        N=a_;mm-=1
    x=object.__new__(Den); g_=1
    for i in L: g_*=int(sp.factorial(nu[i]-1))
    x.R,x.N,x.U,x.F,x.mm,x.g,x.nu,x.L=R,N,U,F,mm,g_,nu,L; return x
if __name__=='__main__':
    t=time.time(); y=build('2b','F2bV0p',SC2b); b=load('2b','F2bV0p',SC2b); print('f2b check',y.mm,b.mm,y.N==b.N if y.mm==b.mm else (y.N*b.U**(b.mm-y.mm)==b.N if b.mm>y.mm else y.N==b.N*b.U**(y.mm-b.mm)),round(time.time()-t,1),flush=True)
    t=time.time(); x=build('2a','F2aV0p',SC2a); print('f2a',x.nu,x.mm,len(x.N),round(time.time()-t,1))
    q=[{k:(int(v.numerator),int(v.denominator)) for k,v in Pn.items()} for Pn in (x.N,x.U,x.F)]
    pickle.dump(dict(NV=len(x.nu),P=q,r=(x.mm,x.g,x.nu,x.L)),open('den_F2aV0p.pkl','wb'))
