"""Rays of the common fan from sampled maximal cones (no bound on entries): dual-cone facets via Qhull, rationalised exactly."""
from final_fo import FO; from run2 import *
from scipy.spatial import ConvexHull
from fractions import Fraction
def conerays(polys,n,N,seed=0,tmax=45):
    rng=np.random.default_rng(seed); Es=[np.array(sorted(p),dtype=float) for p in polys]; out={}; k=0; t0=time.time(); cones=set()
    while k<N and time.time()-t0<tmax:
        w=rng.normal(size=n)*rng.choice([.3,1,3],size=n); w-=w.mean(); k+=1; D=[];sig=[]
        for e in Es:
            v=e@w; i=int(v.argmin()); sig.append(i); d=np.delete(e-e[i],i,0); D.append(d)
        if tuple(sig) in cones: continue
        cones.add(tuple(sig)); D=np.unique(np.vstack(D),axis=0); q=D/(D@w)[:,None]; q=q[:, :]  # points on hyperplane w.x=1, sum x=0
        # orthonormal basis of {x: sum=0, w.x=0}
        B=np.linalg.svd(np.vstack([np.ones(n),w]))[2][2:]; pts=np.unique((q@B.T).round(12),axis=0)
        try: h=ConvexHull(pts,qhull_options='Qt')
        except Exception: continue
        for a in np.unique(h.equations.round(9),axis=0):   # a.y + b <= 0 -> ray w' = -(B^T a) - b * w/|w|^2
            r=-(B.T@a[:-1])-a[-1]*w; r=r-r.min(); r/=r.max()
            for Dn in range(1,61):
                z=r*Dn
                if abs(z-z.round()).max()<1e-5: break
            else: continue
            z=tuple(int(x) for x in z.round()); out[z]=out.get(z,0)+1
    return out,len(cones)
def isray(polys,w):
    n=len(w); R=[]
    for p in polys:
        E=np.array(sorted(p)); v=E@np.array(w); T=E[v==v.min()]; R.append(T-T[0])
    return np.linalg.matrix_rank(np.vstack(R).astype(float))==n-2
if __name__=='__main__':
    for x in sys.argv[1]:
        f,e=setup(x,False) if x!='h' else setup(x,False); s=FO.get(x) or "1 A B AB D AD BD ABD E AE BE ABE C AC BC ABC DC ADC BDC ABDC EC AEC BEC ABEC"
        fo=[tuple(e[c] for c in t) if t!='1' else () for t in s.split()]; o,nc=conerays(fanpolys(f,fo),len(f.L),4000)
        ps=fanpolys(f,fo); g_=[w for w in o if isray(ps,w)]; bad=len(o)-len(g_); rk=g_; print(x,'cones',nc,'exact rays',len(g_),'rejected',bad,'max entry',max(map(max,rk)),'seen once',sum(o[w]==1 for w in g_),flush=True)
