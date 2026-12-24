"""Leading (critical, margin 0) coefficient of a merged two-loop density along a UV block, with d symbolic, by truncated expansion."""
from two_k import *
import math,time
from itertools import permutations
from collections import Counter
def leadface(nm,T,blk,window=0):
    V,m2,z,nl=geom(nm); NV=len(V); nu=[max(0,max(l[i] for l in T)) for i in range(NV)]; L=[i for i in range(NV) if nu[i]]
    R,*g=ring(['d']+[f'a{i}' for i in range(NV)],QQ); D=g[0]; al=[g[1+i] if i in L else R(0) for i in range(NV)]
    tdeg=lambda e:sum(e[1+i] for i in blk)
    def tr_(P,mx): return R.from_dict({e:c for e,c in P.items() if tdeg(e)<=mx})
    A=[[sum((al[i]*V[i][p]*V[i][q] for i in range(NV)),R(0)) for q in range(nl)] for p in range(nl)]; b=[sum((al[i]*V[i][p]*V[i][nl] for i in range(NV)),R(0)) for p in range(nl)]
    c=sum((al[i]*(m2[i]-V[i][nl]**2) for i in range(NV)),R(0)); U=A[0][0]*A[1][1]-A[0][1]**2
    adj=[[A[1][1],-A[0][1]],[-A[0][1],A[0][0]]]
    M=[V[i][nl]*U-sum(V[i][p]*adj[p][q]*b[q] for p in range(2) for q in range(2)) for i in range(NV)]
    G=[[sum(V[i][p]*adj[p][q]*V[j][q] for p in range(2) for q in range(2)) for j in range(NV)] for i in range(NV)]
    md=lambda P:min((tdeg(e) for e in P),default=99)
    nat=[md(G[i][i])-1 for i in range(NV)]     # t-order of D_i : 0 rest, -1 block (U ~ t)
    ocrit=-sum(nu[i] for i in blk)+2
    ks=[tuple(nu[i]-l[i] for i in range(NV)) for l in T]
    W=max(ocrit-sum(n*k for n,k in zip(nat,q)) for q in ks); assert W>=0
    # every truncated quantity keeps orders natural..natural+W
    Um=md(U); kap={}
    def mul(P,Q,mx): 
        return tr_(P*Q,mx)
    def kappa(S):
        S=tuple(sorted(S))
        if S in kap: return kap[S]
        n=len(S); mx=(n+1)+sum(nat[i] for i in S)+W; tr=R(0); ch=R(0); f,rest=S[0],S[1:]
        for p,mu in Counter(permutations(rest)).items():
            c0=(f,)+p; t=R(mu)
            for x,y in zip(c0,c0[1:]+(f,)): t=mul(t,G[x][y],mx)
            tr+=t
        for p,mu in Counter(permutations(S)).items():
            t=R(mu)
            for x,y in zip(p,p[1:]): t=mul(t,G[x][y],mx)
            t=mul(t,M[p[0]],mx);ch+=mul(t,M[p[-1]],mx)
        r=tr_(D/2*tr*U-ch,mx)
        if n==1: r=tr_(r+m2[f]*U**2,mx)
        kap[S]=r; return r
    memo={}; UP=[R(1)]
    for _ in range(40): UP.append(UP[-1]*U)
    def E(k):   # numerator over U^(2n)  (n=|k|), uniform denominators
        if not any(k): return R(1)
        if k in memo: return memo[k]
        i=next(i for i in range(NV) if k[i]); q=list(k); q[i]-=1; n=sum(k); mx=2*n+sum(a*b for a,b in zip(nat,k))+W; res=R(0)
        for sub in itertools.product(*[range(x+1) for x in q]):
            S=(i,)+sum(((j,)*x for j,x in enumerate(sub)),()); co=1
            for x,y in zip(q,sub): co*=math.comb(x,y)
            Pn=E(tuple(x-y for x,y in zip(q,sub))); t=mul(Pn,kappa(S),mx)
            res+=mul(co*t,tr_(UP[len(S)-1],99),mx)      # pad  m = 2(n-|S|)+|S|+1  -> 2n
        memo[k]=res; return res
    n=max(sum(q) for q in ks); N=R(0)
    for (l,f),k in zip(T.items(),ks):
        cf=R(0)
        for (e,),co in sp.Poly(f,dS).terms(): cf+=D**e*QQ(co.p,co.q)
        s=sum(k); N+=mul(E(k)*cf*(-1)**(sum(l)%2),UP[2*(n-s)],2*n+ocrit)
    N=tr_(N,2*n+ocrit); low=min(tdeg(e) for e in N)
    Ul=lead(U,[{i:1 for i in blk}]); mm=2*n
    out=(low-2*n-ocrit)
    while mm>0:
        a_,r_=divmod(N,Ul)
        if r_: break
        N=a_;mm-=1
    x=object.__new__(Den); g_=1
    for i in L: g_*=int(sp.factorial(nu[i]-1))
    x.R,x.N,x.U,x.F,x.mm,x.g,x.nu,x.L=R,N,Ul,None,mm,g_,nu,L; return x,out
if __name__=='__main__':
    t=time.time(); x,o=leadface('2b',merged('2b','F2bV0p',SC2b),(1,3)); b=load('2b','F2bV0p',SC2b); q=lead(b.N,[{1:1,3:1}]); ul=lead(b.U,[{1:1,3:1}])
    print('f2b A check: excess',o,'mm',x.mm,'equal',x.N*ul**(b.mm-x.mm)==q,round(time.time()-t,1),flush=True)
    for blk in ((1,3,4),(0,2,3)):
        t=time.time(); x,o=leadface('2a',merged('2a','F2aV0p',SC2a),blk); print('f2a',blk,'nu',x.nu,'excess',o,'mm',x.mm,'terms',len(x.N),round(time.time()-t,1),flush=True)
        q=[{k:(int(v.numerator),int(v.denominator)) for k,v in Pn.items()} for Pn in (x.N,x.U)]
        pickle.dump((q,x.mm,x.g,x.nu,x.L),open('lead2a_%d.pkl'%blk[1],'wb'))
