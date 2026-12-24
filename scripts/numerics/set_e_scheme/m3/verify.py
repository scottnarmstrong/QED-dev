"""(1) exact completeness of the fan: polytope Q={<v,x>>=c_v} has all vertices in the point set; (2) kappa=max |ord prod U|, radius; (3) critical rays per cone; (4) sup test"""
import sys,json,random,itertools; from cert import *
import mpmath as mp
from scipy.optimize import linprog
def complete(P,rays):
    V=np.array(list(rays),dtype=np.int64); n=V.shape[1]; c=(P@V.T).min(0); S={tuple(p) for p in P.tolist()}; seen=set(); idx=np.array(list(itertools.combinations(range(len(V)),n)),dtype=np.int32)
    for q in np.array_split(idx,max(1,len(idx)//200000)):
        A=V[q].astype(float); de=np.linalg.det(A); ok=abs(de)>.5; q=q[ok]; x=np.linalg.solve(A[ok],c[q].astype(float)[...,None])[...,0]
        f=((x@V.T.astype(float))>=c-1e-6).all(1)
        for y in np.unique(np.round(x[f],7),axis=0): seen.add(tuple(y))
    bad=[y for y in seen if tuple(int(round(z)) for z in y) not in S or max(abs(z-round(z)) for z in y)>1e-5]
    r=linprog(np.zeros(len(V)),A_eq=V.T,b_eq=np.zeros(n),bounds=[(1,None)]*len(V)); return len(seen)==len(S) and not bad and r.status==0
def fev(P,al,dd):
    s=mp.mpf(0)
    for e,c in P.to_dict().items():
        t=mp.mpf(int(c.p))/int(c.q)
        for i in range(5):
            if e[i]: t*=al[i]**int(e[i])
        s+=t*dd**int(e[5])
    return s
def dens(ts,al,dd):
    S=mp.mpf(0)
    for z in ts:
        E=sum(fev(a,al,dd)/fev(b,al,dd) for a,b in z['E'])
        if mp.re(E)>3000: continue
        w=mp.mpc(1)*z['sign']*(mp.mpf(1)/2 if z['c']!=1 else 1)
        for n,k in z['nu'].items(): w*=al[AN.index(n)]**k
        for U in z['Us']: w*=mp.exp(-dd/2*mp.log(fev(U,al,dd)))
        v={n:fev(a,al,dd)/fev(b,al,dd) for n,(a,b) in z['v'].items()}; s=mp.mpf(0)
        for e,p in groupM(z,None).items():
            t=fev(p,al,dd)
            for i,k in enumerate(e):
                if k: t*=v.get(VN[i],mp.mpf(0))**k
            s+=t
        S+=w*mp.exp(-E)*s
    return S
def sup(a):
    seed,rad,dd,drop=a; rnd=random.Random(seed); mp.mp.dps=60+int(6*rad); best=(0,None); dd=mp.mpc(*dd)
    for _ in range(12):
        c=rnd.choice(MIX); w=[rnd.expovariate(1) if rnd.random()<.75 else 0 for _ in c]; s=sum(w) or 1; w=[x_*rad/s for x_ in w]
        x_=[sum(w[i]*RY[c[i]][j] for i in range(len(c))) for j in range(len(LL))]
        r=linprog([-1]*len(c),A_eq=np.array([RY[i] for i in c]).T,b_eq=x_,bounds=[(0,None)]*len(c)); m=-r.fun
        al=[mp.mpf(0)]*5
        for j in range(len(LL)): al[j]=mp.exp(-mp.mpf(x_[j]+rnd.uniform(-.7,.7)))
        g_=abs(dens([z for z in TS if z['name']!=drop],al,dd)); 
        if g_==0: continue
        q=float(mp.log(g_)+ (1-abs(dd-4)*KA/2)*m)      # log of g prod(alpha) / bound
        if q>best[0] or best[1] is None: best=(q,[round(y,2) for y in x_])
    return a,best
if __name__=='__main__':
    import multiprocessing; ctx=multiprocessing.get_context('fork'); out={}
    for nf,k in (('f2b','t'),('f2a','t'),('f2b','S'),('f2a','S')):
        f=globals()[nf]; LL=AN[:4] if nf=='f2b' else AN[:5]; TS=f(k); ps,P,rays,F=fan(TS,LL); RY=list(rays)
        crit=set(); KA=0
        for i,v in enumerate(RY):
            b,info=ray(TS,v); assert not b
            if any(isinstance(q,int) and q<=0 for _,q in info): crit.add(i)
            fl={n for n,q in info if q=='flat'}; w=list(v)+[0]*(6-len(v)); KA=max([KA]+[abs(sum(wsplit(U,w)[0] for U in z['Us'])) for z in TS if z['name'] not in fl])
        cones=[[i for i in range(len(RY)) if p in rays[RY[i]]] for p in range(len(P))]
        MIX=[c for c in cones if any(RY[i][0]*RY[j][1]<0 for i in c for j in c)]
        nc=[sum(i in crit for i in c) for c in cones]
        print(nf,k,'complete(exact)',complete(P,rays),'kappa',KA,'cones',len(cones),'non-simplicial',sum(len(c)>len(LL) for c in cones),'mixed cones',len(MIX),'critical rays',len(crit),'max critical per cone',max(nc),'hist',{j:nc.count(j) for j in sorted(set(nc))},flush=True)
        print('   critical:',[RY[i] for i in sorted(crit,key=lambda i:RY[i])])
        out[nf+k]=dict(lines=LL,rays=RY,critical=[RY[i] for i in crit],kappa=KA,cones=cones)
        with ctx.Pool(12) as p:
            for dd in ((4,0),(4.05,.05),(3.93,-.05)):
                print('   d',dd,'max log(|g|prod a/bound) by radius',{R0:round(max(b[0] for _,b in p.map(sup,[(s,R0,dd,None) for s in range(24)])),2) for R0 in (4,8,16,32)},flush=True)
            dr='D' if k=='t' else 'A' if nf=='f2a' else 'AF'; print('   control without',dr,{R0:round(max(b[0] for _,b in p.map(sup,[(s,R0,(4,0),dr) for s in range(24)])),2) for R0 in (4,8,16,32)},flush=True)
    json.dump(out,open('../rays.json','w'))
