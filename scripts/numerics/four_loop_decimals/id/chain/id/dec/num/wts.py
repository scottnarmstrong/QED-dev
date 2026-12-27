"""Integer weights of the panels; arguments: S, bits."""
import store
import sys; from pbase import *; import numpy as np; from scipy.linalg import expm
S,bits=map(int,sys.argv[1:3]); d=pad(Dl,Nl); out={}; NP=len(PANELS)
def sup(k):
    A,H,m=geo(*PANELS[k],S); M=np.zeros((n,n))
    for l,T in rates(A,H,m,S,Nl,d):
        assert l>0,k
        for (i,j),v in T.items(): M[i,j]=max(M[i,j],v/l)
    return M
le=[float(b-a) for a,b in PANELS]; Ms=[sup(k) for k in range(NP)]; X=[expm(M*l) for M,l in zip(Ms,le)]
wf=np.array([1.0]*n); wf=np.array([abs(float(x)) for x in store.load(open('w_256.json','r'))]); psi={NP:wf}
for k in range(NP-1,-1,-1): psi[k]=psi[k+1]@X[k]
E=np.ones(n); print('majorant of the whole effect on L, start error 1 for all: 2^%.1f'%np.log2(psi[0]@E))
def solve(K,E):
    w=E.copy()
    for _ in range(40):
        w=w+K@w; K=K@K
        if K.max()<1e-30: break
    return w
for k in range(NP):
    M=Ms[k]; ro=max(abs(np.linalg.eigvals(M))); best=None
    for c in range(1,60):
        la=(c-.004)/le[k]
        if la<=ro*1.0001: continue
        w=solve(M/la,E); t=3.**c*w; s=psi[k+1]@t
        if best is None or s<best[0]: best=(s,la,w,t,c)
    s,la,w,t,c=best; out[k]=(w,la); print('panel',k,*PANELS[k],'c',c,'error max 2^%.1f median 2^%.1f'%(np.log2(t.max()),np.log2(np.median(t))),'effect on L 2^%.1f'%np.log2(s),'range of w 2^%.1f'%np.log2(w.max()/w.min()),flush=True); E=t
store.dump({k:[max(1,int(round(x*2**bits))) for x in w/w.min()] for k,(w,la) in out.items()},open('weights.json','w'))
