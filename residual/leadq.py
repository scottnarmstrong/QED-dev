"""As leadp.py, with the one-step moment recursion (no permutations)."""
from two_k import *
import time
def leadface(nm,T,blk,dval=None):
    V,m2,z,nl=geom(nm); NV=len(V); nu=[max(0,max(l[i] for l in T)) for i in range(NV)]; L=[i for i in range(NV) if nu[i]]
    R,*g=ring(['d']+[f'a{i}' for i in range(NV)],QQ); D=g[0] if dval is None else R(dval); al=[g[1+i] if i in L else R(0) for i in range(NV)]
    tdeg=lambda e:sum(e[1+i] for i in blk)
    cut=lambda P,mx:R.from_dict({e:c for e,c in P.items() if tdeg(e)<=mx})
    A=[[sum((al[i]*V[i][p]*V[i][q] for i in range(NV)),R(0)) for q in range(2)] for p in range(2)]; b=[sum((al[i]*V[i][p]*V[i][2] for i in range(NV)),R(0)) for p in range(2)]
    U=A[0][0]*A[1][1]-A[0][1]**2; adj=[[A[1][1],-A[0][1]],[-A[0][1],A[0][0]]]
    M=[V[i][2]*U-sum(V[i][p]*adj[p][q]*b[q] for p in range(2) for q in range(2)) for i in range(NV)]          # mu_i U
    G=[[QQ(1,2)*sum((V[i][p]*adj[p][q]*V[j][q] for p in range(2) for q in range(2)),R(0)) for j in range(NV)] for i in range(NV)]  # G U
    inv_=[(0,0),(0,1),(1,1),(0,2),(1,2)]
    def form(u,v): return [u[p]*v[q]+(u[q]*v[p] if p!=q else 0) for p,q in inv_],-u[2]*v[2]
    Mx=sp.Matrix([form(v,v)[0] for v in V]).inv().T; cc=[form(v,v)[1]+m for v,m in zip(V,m2)]
    def toD(u,v):
        o,c=form(u,v); r=list(Mx*sp.Matrix(o)); return [QQ(int(x.p),int(x.q)) for x in r],QQ(c)-sum(QQ(int(x.p),int(x.q))*y for x,y in zip(r,cc))
    RR=[[toD(V[i],V[j]) for j in range(NV)] for i in range(NV)]; YY=[toD(V[i],[0,0,1]) for i in range(NV)]
    md=lambda P:min((tdeg(e) for e in P),default=99)
    oG=[[md(G[i][j])-1 for j in range(NV)] for i in range(NV)]; oM=[md(x)-1 for x in M]
    ocrit=-sum(nu[i] for i in blk)+2; ks=[tuple(nu[i]-l[i] for i in range(NV)) for l in T]
    need={}
    def step(k):
        i=max((q for q in range(NV) if k[q]),key=lambda q:(q not in blk,-q)); f=list(k); f[i]-=1; f=tuple(f)
        ch=[(f,min(0,2*oM[i],oG[i][i]),None)]
        for j in range(NV):
            if f[j]:
                h=list(f); h[j]-=1; h=tuple(h)
                ch.append((h,oG[i][j]+min(0,oM[i]),(j,None)))
                for l in range(NV):
                    if YY[j][0][l] or RR[i][j][0][l]: q=list(h); q[l]+=1; ch.append((tuple(q),oG[i][j]+min(0,oM[i]),(j,l)))
        return i,f,ch
    lev={}
    for k in ks: need[k]=max(need.get(k,-99),ocrit)
    for n in range(max(map(sum,ks)),0,-1):
        for k in [q for q in need if sum(q)==n]:
            for c,o,_ in step(k)[2]: need[c]=max(need.get(c,-99),need[k]-o)
    val={}
    for k in sorted(need,key=sum):
        n=sum(k)
        if n==0: val[k]=R(1); continue
        mx=2*n+need[k]; i,f,_=step(k); r=cut(val[f]*cut((m2[i]*U**2-M[i]**2+D*G[i][i]*U),mx+3),mx)
        # val[f] over U^(2n-2)
        for j in range(NV):
            if f[j]:
                h=list(f); h[j]-=1; h0=tuple(h); s1=val[h0]*YY[j][1]*U**2; s2=val[h0]*RR[i][j][1]*U**2
                for l in range(NV):
                    if YY[j][0][l] or RR[i][j][0][l]:
                        q=list(h0); q[l]+=1; e=val[tuple(q)]; s1+=e*YY[j][0][l]; s2+=e*RR[i][j][0][l]
                # s1,s2 over U^(2n-2);  G/U * (M/U s1 + s2)
                r+=cut(2*f[j]*G[i][j]*(cut(M[i]*s1,mx)+cut(U*s2,mx)),mx)
        val[k]=cut(r,mx)
    n=max(map(sum,ks)); N=R(0)
    for (l,f),k in zip(T.items(),ks):
        cf=R(0)
        for (e,),co in sp.Poly(f,dS).terms(): cf+=D**e*QQ(co.p,co.q)
        s=sum(k); N+=cut(val[k]*cf*(-1)**(sum(l)%2)*U**(2*(n-s)),2*n+ocrit) if s<n else val[k]*cf*(-1)**(sum(l)%2)
    N=cut(N,2*n+ocrit); out=md(N)-2*n-ocrit; Ul=lead(U,[{i:1 for i in blk}]); mm=2*n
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
