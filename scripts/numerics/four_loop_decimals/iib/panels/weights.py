"""Integer weights of the functions on every panel.  usage: weights.py PIECES BITS E0 E1 write"""
import sys;from base import *;import numpy as np;from scipy.linalg import expm
S,bits,e0,e1=map(int,sys.argv[1:5]) if len(sys.argv)>4 else (8,4,30,12);d=pad(Dl,Nl);dE=pad(El,Cl);ks=PANELS.index(START);out={}
def sup(k,N,d,nc):
    A,H,m=geo(*PANELS[k],S);M=np.zeros((n,nc))
    for l,T in rates(A,H,m,S,N,d):
        assert l>0
        for (i,j),v in T.items():M[i,j]=max(M[i,j],v/l)
    return M
le=[float(b-a) for a,b in PANELS];Ms=[sup(k,Nl,d,n) for k in range(14)];Ks=[sup(k,Cl,dE,2).sum(1)*le[k] for k in range(14)];X=[expm(M*l) for M,l in zip(Ms,le)]
psi={}                                     # psi[k].E bounds the effect of an error E at the start of panel k on the panels from k on
for seq in (range(0,ks),range(13,ks,-1)):
    s=np.zeros(n)
    for k in seq:s=(s+Ks[k])@X[k];psi[k]=s
psi[ks]=(psi[ks-1]+psi[ks+1]+Ks[ks])@X[ks]
def solve(K,E):
    w=E.copy()                             # (1+K)(1+K^2)(1+K^4)... E, only positive terms
    for _ in range(40):
        w=w+K@w;K=K@K
        if K.max()<1e-30:break
    return w
def go(k,E,nxt):
    M=Ms[k];ro=max(abs(np.linalg.eigvals(M)));best=None
    for c in range(1,40):                  # rate times length just below a natural number c; `panel_passage` bounds exp by 3^c
        la=(c-.004)/le[k]
        if la<=ro*1.0001:continue
        w=solve(M/la,E);t=3.**c*w;s=(nxt+Ks[k])@t
        if best is None or s<best[0]:best=(s,la,w,t)
    s,la,w,t=best;out[k]=(w,la);print('panel',k,*PANELS[k],'exponent %.2f'%(la*le[k]),'error max 2^%.1f'%np.log2(t.max()),'median 2^%.1f'%np.log2(np.median(t)),'effect here 2^%.1f'%np.log2(Ks[k]@t),'range of the weights 2^%.1f'%np.log2(w.max()/w.min()),flush=True);return t
E=np.ones(n);E[0]=2.**-e0;E[1]=2.**-e1;print('S',S,'start: componentwise majorant for the whole effect 2^%.1f'%np.log2(psi[ks]@E))
t=go(ks,E,psi[ks-1]+psi[ks+1]);Z=np.zeros(n)
for seq in (range(ks-1,-1,-1),range(ks+1,14)):
    E=t;seq=list(seq)
    for a,k in enumerate(seq):E=go(k,E,psi[seq[a+1]] if a+1<len(seq) else Z)
if 'write' in sys.argv:pickle.dump({k:[max(1,int(round(x*2**bits))) for x in w/w.min()] for k,(w,la) in out.items()},open('weights.pkl','wb'))
