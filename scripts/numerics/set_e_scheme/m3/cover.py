"""size of a decision tree (linear forms) that proves: every x lies in one of the simplicial cones. Greedy choice; LP in floating point (sizes only)."""
from stats import *
import time
def f1_j1(kind=None):      # one-loop F1 with sharp vertex letter A and soft letter C, lines a0,a3
    M=mean(F1_G(),False); W=a0+a3; v={'r00':(one,W),'y0':(a3,W)}; nu=dict(a0=1,a3=2)
    MA=rpow(M,lambda a,b,c,e,f:a==1); C0=C.constant(32); E=[(a3*a3,W)]
    return [T('1',1,nu,1,M,v,[W],E),T('A',-1,nu,1,MA,v,[W],[(a0,one)]),T('C',-1,nu,1,C0,v,[W],E)]
def simplicial(TS,L):
    ps,P,rays,F=fan(TS,L); RY=sorted(rays); V=np.array(RY,dtype=np.int64); c=(P@V.T).min(0); n=len(L); cones=[[i for i in range(len(RY)) if V[i]@p==c[i]] for p in P]; cones=[I for I in cones if rank([RY[i] for i in I])==n]; allc=[frozenset(c) for c in cones]
    def facets(I,m):
        s={frozenset(I)&c for c in allc}; s={x for x in s if x!=frozenset(I) and len(x)>=m-1 and rank([RY[i] for i in x])==m-1}; return [sorted(x) for x in s]
    return RY,cones,[t for c in cones for t in tri(c,RY,n,facets)]
def normals(t,RY):
    r=[]
    for j in range(len(t)):
        h=nullvec([RY[i] for i in t if i!=t[j]]); s=sum(a*b for a,b in zip(h,RY[t[j]])); r.append(tuple(h if s>0 else [-x for x in h]))
    return r
def inter(H,n):
    A=np.array(H,dtype=float); A/=np.linalg.norm(A,axis=1)[:,None]; r=linprog([0]*n+[-1],A_ub=np.hstack([-A,np.ones((len(A),1))]),b_ub=np.zeros(len(A)),bounds=[(-1,1)]*n+[(None,1)],method='highs'); return r.status==0 and -r.fun>1e-7
def tree(TS,L,limit=60):
    RY,cones,S=simplicial(TS,L); n=len(L); N={t:normals(t,RY) for t in S}; V=np.array(RY); Hs=sorted({max(h,tuple(-x for x in h)) for t in S for h in N[t]}); t0=time.time(); st=collections.Counter()
    SG={h:np.sign(V@np.array(h)) for h in Hs}
    def go(H,cs,dep):
        if time.time()-t0>limit: st['timeout']=1; return
        st['depth']=max(st['depth'],dep)
        if len(cs)==1: st['leaf']+=1; return cs[0]
        best=None
        cand={max(h,tuple(-x for x in h)) for t in cs for h in N[t]}
        used={max(h,tuple(-x for x in h)) for h in H}
        for h in cand-used:
            s=SG[h]; l=r=0
            for t in cs:
                q=[s[i] for i in t]; l+=max(q)>0; r+=min(q)<0
            sc=(l*np.log(l+1)+r*np.log(r+1)) if l<len(cs) or r<len(cs) else None
            if sc is not None and (best is None or sc<best[0]): best=(sc,h)
        h=best[1]; st['node']+=1; nd=[h]
        for sg in (1,-1):
            g_=tuple(sg*x for x in h); H2=H+[g_]; c2=[t for t in cs if max(sg*SG[h][i] for i in t)>0 and inter(H2+N[t],n)]; 
            nd.append(go(H2,c2,dep+1) if c2 else None)
        return nd
    tr_=go([],S,0); rnd=random.Random(5); miss=0
    for _ in range(20000):
        x=[rnd.gauss(0,1) for _ in range(n)]; q=tr_
        while isinstance(q,list): q=q[1] if sum(a*b for a,b in zip(q[0],x))>0 else q[2]
        miss+=q is None or min(sum(a*b for a,b in zip(h,x)) for h in N[q])<-1e-12
    st['missed points']=miss
    return len(RY),len(cones),len(S),len(Hs),dict(st)
if __name__=='__main__':
    TSj=f1_j1(); from quad import prep,dens_scale,LD; xs=np.arange(-40,40,.1).astype(LD); z_=LD(0); import quad; _b=quad.bydeg; quad.bydeg=lambda z,Sn:_b(z,Sn+2); S_=dens_scale(prep(TSj),[np.ones_like(xs),z_,np.exp(xs),z_,z_])[0]; print('j1 value',float(np.nansum(S_)*.1/8))
    # integrate() wants AN order
    print('j1',tree(TSj,['a0','a3'])); RYj=simplicial(TSj,['a0','a3'])
    for v in RYj[0]:
        w=[v[0],0,v[1]]; b,info=ray(TSj,w); print('   ray',v,'fail' if b else 'ok',[(z['name'],[o for _,o,_ in ray([z],w)[0]]) for z in TSj if ray([z],w)[0]])
    import multiprocessing; mp=multiprocessing.get_context('fork')
    J=[('y2 f2b',f2b,'S',4),('j2 f2b',f2b,'t',4),('y2 f2a',f2a,'S',5),('j2 f2a',f2a,'t',5)]
    def go(a): return a[0],tree(a[1](a[2]),AN[:a[3]],400)
    ps_=[]; 
    for a in J: p=mp.Process(target=lambda a=a:print(go(a),flush=True)); p.start(); ps_.append(p)
    [p.join() for p in ps_]
