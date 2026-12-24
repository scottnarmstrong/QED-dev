from ccoef import *
import numpy as np
f=sys.argv[1]; n=int(sys.argv[2]); c,F,es=setup(f); T=ops(f); dv=float(sys.argv[3]); a1,a2=.7,1.3
t,wg=np.polynomial.legendre.leggauss(n); t=(t+1)/2; wg=wg/2; g=(t/(1-t))**2; wj=wg*2*t/(1-t)**3
def ev(P,v):
    s=0.; pw={}
    for e,co in P.to_dict().items():
        e=tuple(map(int,e)); m=float(co)*dv**e[11]
        for i in (5,6,7,8,9,10):
            if e[i]:
                if (i,e[i]) not in pw: pw[i,e[i]]=v[i]**e[i]
                m=m*pw[i,e[i]]
        s=s+m
    return s
if f=='j': a4,a5=np.meshgrid(g,g,indexing='ij'); W_=wj[:,None]*wj[None,:]; a6=0*a4
else: a4,a5,a6=np.meshgrid(g,g,g,indexing='ij'); W_=wj[:,None,None]*wj[None,:,None]*wj[None,None,:]
V=a2+a5+a6; rr=a5/V; qq=(a5+a6)/V; Wt=a1+a4+a5*(1-rr); yy=(a4+a5*(1-qq))/Wt; v={5:qq,6:yy,7:qq,8:rr,9:.5/Wt,10:.5/V}
pre=a4**(es[4]-1)*a5*(a6 if f=='i' else 1)*(V*Wt)**(-dv/2)*np.exp(-V*qq**2-Wt*yy**2)*W_
I_=lambda P:float(np.sum(ev(P,v)*pre)); ic,iF=I_(c),I_(F); print(f,n,'c',ic,'F2',iF,'ratio',ic/iF)
for e in es:
    for P in (I,y,u*w): Z=T(e,es[e],P); print('  total derivative line',e,I_(Z),'size',float(np.sum(abs(ev(Z,v))*pre)))
