"""Items 19, 20: every monomial of every term of j2, y2 (densities.txt) is absolutely integrable by itself
 mode R: with prod a_i/(1+a_i) e^{-lambda^2 a_i} (d=4)            mode Q: with prod min(a_i,1/a_i)^5, d in [4-1/3,4+1/3].
Box certificate: m(v)=nu.v+sum(orders)-(d/2)ord U + N*(-min(0,ord E pieces)) + weight > 0 on EVERY line cut out by the arrangement of all (n-1)-subsets of normals (a superset of the rays of the fan on which m is linear)."""
import sys,itertools,numpy as np
from dparse import *
from flint import fmpq_mpoly_ctx,Ordering,fmpq
A=fmpq_mpoly_ctx.get(['a0','a1','a3','a4','a5'],Ordering.degrevlex); env=dict(zip(['a0','a1','a3','a4','a5'],A.gens()),fmpq=fmpq)
B=fmpq_mpoly_ctx.get(['r00','r01','r11','y0','y1','K1','d'],Ordering.degrevlex); VN=['r00','r01','r11','y0','y1','K1']
def monos(s,ix):
    P=eval(ex(s),env)*A.constant(1); assert all(c>0 for c in P.to_dict().values()) or len(P)==1; return [tuple(int(e[i]) for i in ix) for e in P.to_dict()]
def nd(s): x=ex(s).rsplit('/',1); return s.rsplit('/',1)
def lines(N,n):
    N=np.array(sorted(N),dtype=np.int64); S=np.zeros((0,n),dtype=np.int64); it=itertools.combinations(range(len(N)),n-1); tot=0
    while True:
        C=np.fromiter(itertools.chain.from_iterable(itertools.islice(it,1500000)),dtype=np.int32).reshape(-1,n-1)
        if not len(C): break
        X=N[C]; tot+=len(C); M=[]
        for j in range(n): M.append((-1)**j*np.rint(np.linalg.det(np.delete(X,j,axis=2).astype(float))).astype(np.int64))
        W=np.stack(M,1); W=W[np.any(W!=0,axis=1)]; W=W//np.gcd.reduce(W,axis=1)[:,None]; sg=np.sign(W[np.arange(len(W)),np.argmax(W!=0,axis=1)]); S=np.unique(np.concatenate([S,W*sg[:,None]]),axis=0)
    return np.concatenate([S,-S]),tot
def prim(v):
    g=int(np.gcd.reduce(v)); 
    if not g: return None
    v=tuple(int(x)//g for x in v); k=next(x for x in v if x); return v if k>0 else tuple(-x for x in v)
def run(key):
    T=parse()[key]; ix=[0,1,2,3]+([4] if 'a5' in T[0]['nu'] else []); n=len(ix); NN={tuple(int(i==j) for i in range(n)) for j in range(n)}; TT=[]
    for t in T:
        us=[monos(u,ix) for u in t['U'].split(';')]; vs={}; 
        for v,s in t['vars'].items(): a,b=nd(s); vs[v]=(monos(a,ix),monos(b,ix))
        es=[(monos('a0',ix),[(0,)*n]),(monos('a1',ix),[(0,)*n])] if t['E']=='(a0 + a1)' else []
        if not es:
            for s in split(t['E']):
                s=s.strip(); a,b=nd(s) if '/' in s else (s,'1'); es.append((monos(a,ix),monos(b,ix)))
        M=eval(ex(t['M']),dict(zip(VN+['d'],B.gens()),fmpq=fmpq)); mo=np.array(sorted({tuple(int(z) for z in e[:6]) for e in M.to_dict()}))
        TT.append((t['name'],[t['nu'][k] for k in ['a0','a1','a3','a4','a5'] if k in t['nu']],us,vs,es,mo))
        for P in us+[x for ab in vs.values() for x in ab]+[x for ab in es for x in ab]+[a+b for a,b in es]:
            for x,y in itertools.combinations(P,2): 
                p=prim(np.array(x)-np.array(y)); 
                if p: NN.add(p)
    R,tot=lines(NN,n); Rf=R.astype(np.int64); l1=np.abs(Rf).sum(1); od=lambda P:np.min(Rf@np.array(P).T,axis=1); res={}
    print(key,'hyperplanes',len(NN),'subsets',tot,'directions tested',len(R),flush=True)
    for mode,ds in(('R',(4.,)),('Q',(4-1/3,4+1/3)),('none (control)',(4.,))):
        best={}
        for nm,nu,us,vs,es,mo in TT:
            base=(Rf@np.array(nu)).astype(float); u=sum(od(P) for P in us); ov={v:od(a)-od(b) for v,(a,b) in vs.items()}
            ph=Rf[:,:2]
            w=np.where(ph>0,ph,50*-ph).sum(1) if mode=='R' else 5*np.abs(ph).sum(1) if mode=='Q' else 0
            damp=sum(np.maximum(0,od(b)-od(a)) for a,b in es)*50
            for d in ds:
                b0=base-d/2*u+w+damp; mn=np.full(len(R),np.inf)
                for m in mo: mn=np.minimum(mn,sum((ov[VN[i]]*int(m[i]) for i in range(6) if m[i]),0*b0))
                q=(b0+mn)/l1; k=int(np.argmin(q)); 
                if nm not in best or q[k]<best[nm][0]: best[nm]=(round(float(q[k]),4),tuple(R[k].tolist()))
        print('  mode',mode,'smallest margin',min(x[0] for x in best.values()),{k:v[0] for k,v in best.items()},flush=True)
if __name__=='__main__':
    for k in(('j2','f2b'),('y2','f2b'),('y2','f2a'),('j2','f2a')): run(k)
