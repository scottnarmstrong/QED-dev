"""Two-loop route K check: subtracted integral at d=4, residual in DR and in the (mg,Lambda) model."""
from dens import *
import numpy as np, mpmath as mp, sys, time, pickle, os
mp.mp.dps=40
SC2a={(0,1,0,2,0):-4*d**2*(d-2)**2,(1,0,0,2,0):-4*d**2*(d-2)**2,(0,1,2,0,0):-8*d*(d-2)**2,(1,0,0,0,2):-8*d*(d-2)**2,
 (1,1,0,0,1):16*d*(d-2)**2,(1,1,1,0,0):16*d*(d-2)**2,(1,1,0,0,2):48*(d-2)**2,(1,1,2,0,0):48*(d-2)**2}
def load(nm,name,sc):
    f=f'den_{name}.pkl'
    if os.path.exists(f):
        from sympy.polys.rings import ring as rg; dat=pickle.load(open(f,'rb')); 
        x=object.__new__(Den); NV=dat['NV']; R=rg(['d']+[f'a{i}' for i in range(NV)],QQ)[0]
        x.R=R; x.N,x.U,x.F=[R.from_dict({k:QQ(*v) for k,v in q.items()}) for q in dat['P']]; x.mm,x.g,x.nu,x.L=dat['r']; return x
    x=Den(nm,merged(nm,name,sc))
    q=[{k:(int(v.numerator),int(v.denominator)) for k,v in Pn.items()} for Pn in (x.N,x.U,x.F)]
    pickle.dump(dict(NV=len(x.nu),P=q,r=(x.mm,x.g,x.nu,x.L)),open(f,'wb')); return x
def UFblock(x,b):
    """U,F of the block b (lines) : leading part as the block is UV-scaled -> factor; computed directly for one-loop blocks (photon g, electrons es)"""
    g=[i for i in b if i<2]; es=[i for i in b if i>=2]; assert len(g)==1
    a=x.R.gens[1:]; Se=sum((a[i] for i in es),x.R(0)); return a[g[0]]+Se,Se**2
class Term:
    def __init__(s,x,sign,us,blocks,soft=None,k=4):
        """blocks: None (bare) or list of (lines) one-loop; soft: block index carrying damping (lead U/U)^k"""
        s.sign=sign;s.N=lead(x.N,us);s.U=lead(x.U,us);s.blocks=blocks;s.soft=soft;s.k=k;s.x=x
        if blocks is not None:
            pr=x.R(1)
            for b in blocks: pr*=UFblock(x,b)[0]
            if soft is None: assert pr==s.U,(pr,s.U)
            s.soft_lead=None
    def atoms(s):
        """list of (coef(d) sympy, [ (block, powers a_g,a_e, power of V (excluding d/2) ) ])"""
        pass
def num(P,al,dv=4):
    r=0
    pw=[[None]*40 for _ in al]
    for i,x in enumerate(al):
        if x is None: continue
        q=np.ones_like(al[1] if al[1] is not None else x)
        for k in range(40): pw[i][k]=q; q=q*x
    G={}
    for e,c in P.items():
        key=e[1:]; G[key]=G.get(key,0)+c*dv**e[0]
    for e,c in G.items():
        if c==0: continue
        t=float(c)
        for i,k in enumerate(e):
            if k: t=t*pw[i][k]
        r=r+t
    return r
def setup():
    b=load('2b','F2bV0p',SC2b); a=load('2a','F2aV0p',SC2a)
    uA={1:1,3:1}; uD={0:-2,2:-1}
    fb=[Term(b,1,[],None),Term(b,-1,[uA],[(1,3),(0,2)]),Term(b,-1,[uD],[(1,3),(0,2)],soft=1),Term(b,1,[uA,uD],[(1,3),(0,2)],soft=1)]
    fa=[Term(a,1,[],None),Term(a,-1,[{1:1,3:1,4:1}],[(1,3,4),(0,2)]),Term(a,-1,[{0:1,2:1,3:1}],[(0,2,3),(1,4)])]
    return a,b,fa,fb
if __name__=='__main__':
    t=time.time(); a,b,fa,fb=setup(); print('a nu',a.nu,'mm',a.mm,len(a.N),'F',a.F,'|b',b.nu,b.mm,len(b.N),round(time.time()-t))
    for nm,x,fo in (('b',b,fb),('a',a,fa)):
        for T in fo: 
            q=T.N.ring.from_dict({k:v for k,v in T.N.items()}); at4={}
            for e,c in T.N.items(): at4[e[1:]]=at4.get(e[1:],0)+c*4**e[0]
            print(nm,T.sign,len(T.N),'at d=4',sum(1 for v in at4.values() if v),'U',T.U)
