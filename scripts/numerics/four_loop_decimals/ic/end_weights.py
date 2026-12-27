"""Weights of the last panel (numerical optimisation); writes end_weights_S.pkl."""
import sys
from path_lists import *
from panel_rates import step,shift,norm1
import numpy as np,pickle
from scipy.optimize import minimize
n=20; w5=np.array(pickle.load(open('panel_weights.pkl','rb'))[4],float); b=1/64
L=max(len(c) for r in G_ for c in r); d1=(d_+[0]*max(0,L-len(d_)))[1:]; G=G_; d0=d1[0]
lin=lambda u,v,l,k:[u*(l[i] if i<len(l) else 0)+v*(k[i] if i<len(k) else 0) for i in range(max(len(l),len(k)))]
RD=[d0*c for c in d1]; RN=[[lin(d0,-(G[i][j][0] if G[i][j] else 0),G[i][j][1:],d1[1:]) if G[i][j] else [0]*len(d1[1:]) for j in range(n)] for i in range(n)]
R0=np.array([[G[i][j][0]/d0 if G[i][j] else 0. for j in range(n)] for i in range(n)])
def mats(s):
    m=128*s; o=[]
    for k in range(s):
        A=2*k+1; sd=shift(A,1,m,RD); ld=abs(sd[0])-norm1(sd[1:]); M=np.zeros((n,n))
        for i in range(n):
            for j in range(n):
                if any(RN[i][j]): M[i,j]=m**(len(RD)-len(RN[i][j]))*norm1(shift(A,1,m,RN[i][j]))/ld
        o.append(M)
    return np.array(o)
if __name__=='__main__':
    for s in (1,2,4,8):
        M=mats(s); Ab=np.abs(R0); dg=np.diag(R0); lhs=Ab.copy(); rhs=.5+dg+np.abs(dg)
        def f(u,B):
            W=np.exp(u[None,:]-u[:,None]); R=np.einsum('pij,ij->pi',M,W)*b; mx=R.max(); e=np.exp(B*(R-mx)); Z=e.sum(); La=mx+np.log(Z)/B; pr=e/Z
            dR=np.einsum('pi,pij,ij->ij',pr,M,W)*b; g=(dR.sum(0)-dR.sum(1))*(1+1/La); t=La+np.log(2*La)
            q=np.log(w5)-u; mx=q.max(); e=np.exp(B*(q-mx)); Z=e.sum(); t+=mx+np.log(Z)/B; g-=e/Z
            v=np.exp(u[15])+9.87*np.exp(u[16]); t+=np.log(v); g[15]+=np.exp(u[15])/v; g[16]+=9.87*np.exp(u[16])/v
            H=(lhs*W); c=H.sum(1)-rhs*.98; p=np.maximum(c,0); t+=300*(p**2).sum(); K=600*p[:,None]*H; g+=K.sum(0)-K.sum(1)
            return t,g
        best=None
        for sd in range(6):
            u=np.log(w5)+np.random.default_rng(sd).normal(0,1,n)*(sd>0)
            for B in (1,4,16,60,200): u=minimize(f,u,args=(B,),jac=True,method='L-BFGS-B',options=dict(maxiter=3000,maxfun=6000)).x
            t=f(u,200)[0]
            if best is None or t<best[0]: best=(t,u)
        t,u=best; w=np.maximum(1,np.round(np.exp(u-u.min())*64)); La=max((M@w/w[None,:].T.T).max() for M in [m for m in M])*b
        La=max((Mk@w/w).max() for Mk in M)*b; rat=(w5/w).max(); ok=all((lhs[i]@w)<=rhs[i]*w[i] for i in range(n))
        loss=rat*(1+2*La*np.exp(La))*(w[15]+9.87*w[16]); f5=2**-160.0
        print('s',s,'Lambda b %.2f'%La,'ratio %.3g'%rat,'h6',ok,'V+pi^2W error at p=200: %.2e'%(loss*f5),'loss against x=63/64: %.3g'%(loss/(w5[15]+9.87*w5[16])),[int(v) for v in w],flush=True)
        pickle.dump(([int(v) for v in w],s),open('end_weights_%d.pkl'%s,'wb'))
