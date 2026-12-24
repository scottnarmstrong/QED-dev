"""Direct 4-dimensional quadrature of the subtracted crossed family f2a at d=4 (floats, moment recursion)."""
import numpy as np, sympy as sp, math, sys, time
from rfull import P_,Q_,SC2a,merged,dS
from two_int import de,num
from tr import geom
T=merged('2a','F2aV0p',SC2a); V,m2,z,nl=geom('2a'); NV=5; nu=[1,1,2,2,2]
lab=[(tuple(nu[i]-l[i] for i in range(5)),float(f.subs(dS,4) if hasattr(f,'subs') else f)*(-1)**(sum(l)%2)) for l,f in T.items()]; lab=[q for q in lab if q[1]]
inv_=[(0,0),(0,1),(1,1),(0,2),(1,2)]
def form(u,v): return [u[p]*v[q]+(u[q]*v[p] if p!=q else 0) for p,q in inv_],-u[2]*v[2]
Mx=sp.Matrix([form(v,v)[0] for v in V]).inv().T; cc=[(form(v,v)[1],m) for v,m in zip(V,m2)]
def toD(u,v):
    o,c=form(u,v); r=[float(x) for x in Mx*sp.Matrix(o)]; return r,c-sum(x*(y+w) for x,(y,w) in zip(r,cc))
RR=[[toD(V[i],V[j]) for j in range(5)] for i in range(5)]; YY=[toD(V[i],[0,0,1]) for i in range(5)]
def dens(al):
    A=[[sum(al[i]*V[i][p]*V[i][q] for i in range(5)) for q in range(2)] for p in range(2)]; b=[sum(al[i]*V[i][p]*V[i][2] for i in range(5)) for p in range(2)]
    a=al; U=a[0]*a[1]+a[0]*(a[3]+a[4])+a[1]*(a[2]+a[3])+a[2]*a[3]+a[2]*a[4]+a[3]*a[4]
    ad=[[A[1][1],-A[0][1]],[-A[0][1],A[0][0]]]
    mu=[V[i][2]-sum(V[i][p]*ad[p][q]*b[q] for p in range(2) for q in range(2))/U for i in range(5)]
    G=[[sum(V[i][p]*ad[p][q]*V[j][q] for p in range(2) for q in range(2))/(2*U) for j in range(5)] for i in range(5)]
    memo={}
    def E(k):   # dict j-> array ; j = power of y (mass/p^2 insertions)
        if not any(k): return {0:np.ones_like(U)}
        if k in memo: return memo[k]
        i=next(i for i in range(5) if k[i]); f=list(k); f[i]-=1; f=tuple(f); r={}
        def add(j,x): r[j]=r[j]+x if j in r else x
        for j,x in E(f).items(): add(j+1,(m2[i]-mu[i]**2)*x); add(j,4*G[i][i]*x)
        for j in range(5):
            if f[j]:
                h=list(f); h[j]-=1; h=tuple(h); c=2*f[j]*G[i][j]
                for q,x in E(h).items(): add(q+1,c*(mu[i]*YY[j][1]+RR[i][j][1])*x)
                for l in range(5):
                    w=mu[i]*YY[j][0][l]+RR[i][j][0][l]
                    if YY[j][0][l] or RR[i][j][0][l]:
                        g=list(h); g[l]+=1
                        for q,x in E(tuple(g)).items(): add(q,c*w*x)
        memo[k]=r; return r
    by={}
    for k,c in lab:
        n=sum(k)
        for j,x in E(k).items():
            q=sum(nu)-4-(n-j); by[q]=by[q]+c*x if q in by else c*x
    Phi=sum(al[i]*(m2[i]-V[i][2]**2) for i in range(5))+sum(ad[p][q]*b[p]*b[q] for p in range(2) for q in range(2))/U
    return {q:x*U**-2.0 for q,x in by.items()},Phi
def split(t):
    r={}
    for e,c in t.N.items():
        q=sum(e[1:])+sum(nu)-2*(2+t.x.mm); r.setdefault(q,{})[e]=c
    return {q:t.N.ring.from_dict(v) for q,v in r.items()}
sP,sQ=split(P_),split(Q_)
def total(al):
    by,Phi=dens(al); s=0; h0=0
    def acc(by,Phi,sg):
        nonlocal s,h0
        for q,x in by.items():
            if q<0: h0=np.maximum(h0,abs(x)*0); continue
            if q==0: s=s-sg*x*np.log(Phi)
            else: s=s+sg*x*math.gamma(q)*Phi**-q
    acc(by,Phi,1); neg=[q for q in by if q<0]
    for t,sp_,(B,C) in ((P_,sP,((1,3,4),(0,2))),(Q_,sQ,((0,2,3),(1,4)))):
        f=lambda b:(sum(al[i] for i in b if i>1))**2/sum(al[i] for i in b)
        ul=sum(al[i] for i in B)*sum(al[i] for i in C)
        acc({q:num(p,al)*ul**(-2.0-t.x.mm) for q,p in sp_.items()},f(B)+f(C),-1)
    return s*al[2]*al[3]*al[4],by.get(-1,0*Phi),by.get(0,0*Phi)
if __name__=='__main__':
    # check density against lead: skip; QMC with projective simplex sampling in logs
    from scipy.stats import qmc
    tot=[]; t0=time.time()
    for seed in range(32):
        u=qmc.Sobol(4,seed=seed).random_base2(17); g=lambda v:np.clip(v,1e-9,1-1e-9)
        # x_i = positive variables alpha_i = exp(L tanh-type): logistic map with heavy tails; projective gauge alpha_3=1
        w=np.log(g(u)/(1-g(u)))*1.6; al3=np.ones(len(u)); al=[np.exp(w[:,0]),np.exp(w[:,1]),np.exp(w[:,2]),al3,np.exp(w[:,3])]
        jac=np.prod([al[0],al[1],al[2],al[4]],axis=0)*np.prod(1.6/(g(u)*(1-g(u))),axis=1)
        s,n1,n0=total(al); x=s*jac; x=np.where(np.isfinite(x),x,0); tot.append(x.mean()/48)
    print('J_a QMC',np.mean(tot),'+-',np.std(tot)/np.sqrt(len(tot)),'max |x|',abs(x).max()/48,'q=-1 part rel',np.nanmax(abs(n1)*jac),'(expected 7.82667113)',round(time.time()-t0,1))
