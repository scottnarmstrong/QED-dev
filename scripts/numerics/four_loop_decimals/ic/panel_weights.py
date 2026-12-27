"""Weights of the regular panels (numerical optimisation).  Usage: panel_weights.py 2; writes panel_weights.pkl."""
import sys
from panel_rates import *
import numpy as np
from scipy.optimize import minimize
S=int(sys.argv[1]) if len(sys.argv)>1 else 4; PN=[]
for k in range(1,6): m=2**(k+2)*S; H=1; PN.append((m-m//2**k,H,m,S))
RA=[rates(*q) for q in PN]; lens=[2*H*s/m for A,H,m,s in PN]; nP=5; n=20
Ms=[]
for r in RA:
    a=[]
    for ld,T in r:
        M=np.zeros((n,n))
        for (i,j),v in T.items(): M[i,j]=v/ld
        a.append(M)
    Ms.append(np.array(a))
FL=np.log(2.0**-12)
def f(z):   # smooth maxima with sharpness b
    u=z[:-0 or None].reshape(nP,n); tot=0; g=np.zeros_like(u)
    for k in range(nP):
        W=np.exp(u[k][None,:]-u[k][:,None]); R=np.einsum('pij,ij->pi',Ms[k],W)*lens[k]; b=B; mx=R.max(); e=np.exp(b*(R-mx)); Z=e.sum(); tot+=mx+np.log(Z)/b; pr=e/Z
        dR=np.einsum('pi,pij,ij->ij',pr,Ms[k],W)*lens[k]; g[k]+=dR.sum(0)-dR.sum(1)
        if k+1<nP:
            q=u[k]-u[k+1]; mx=q.max(); e=np.exp(b*(q-mx)); Z=e.sum(); tot+=mx+np.log(Z)/b; g[k]+=e/Z; g[k+1]-=e/Z
    # last weight of V relative to the maximum, start: weights not below the floor
    q=u-u.max(1,keepdims=True); 
    
    mx=u[-1].max(); e=np.exp(b*(u[-1]-mx)); Z=e.sum(); tot+=mx+np.log(Z)/b; g[-1]+=e/Z   # size of the last weights
    mx=(-u[0]).max(); e=np.exp(b*(-u[0]-mx)); Z=e.sum(); tot+=mx+np.log(Z)/b; g[0]-=e/Z   # against the smallest first weight
    return tot, g
c0=np.log(np.maximum(2.0**-10,np.array([.004,.004,.004,.004,.004,.25,.085,.07,.85,.75,.15,.68,.22,.33,.18,1,.004,.004,.004,.004]))); z=np.tile(c0,nP)
for B in (2,8,30,100): z=minimize(f,z,jac=True,method='L-BFGS-B',bounds=[(-8.3,0.0)]*(nP*n),options=dict(maxiter=4000,maxfun=8000)).x
u=z.reshape(nP,n); w=np.maximum(1,np.round(np.exp(u-u.min())*8)).astype(object)
ex=[]
for k in range(nP):
    W=[float(v) for v in w[k]]; ex.append(max((M@np.array(W)/np.array(W)).max() for M in Ms[k])*lens[k])
cv=[max(float(w[k][i])/float(w[k+1][i]) for i in range(n)) for k in range(nP-1)]
print('exponents',[round(e,2) for e in ex],'sum',round(sum(ex),2),'conversion',[round(c,2) for c in cv],'total log2',round((sum(ex)+sum(np.log(cv)))/np.log(2),1)); print('functions',CO)
for k in range(nP): print([int(v) for v in w[k]])
print('total with sizes',round((sum(ex)+sum(np.log(cv))+np.log(float(max(w[-1]))/float(min(w[0]))))/np.log(2),1)); pickle.dump([[int(v) for v in r] for r in w],open(f'panel_weights.pkl','wb'))
