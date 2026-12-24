import sys,os,pickle,time
sys.path.insert(0,'../gx')
from en import *
fd=pickle.load(open('fam_g.pkl','rb'))['f']; F=Fam(fd)
w=[0,1,1,0,1,1,1,0,0]; u=[0]*9
E,U0=F.EN(u,w)
import en
# sizes of a chain of Rt nodes along a target
a=max(F.T,key=lambda z:sum(z[0]))[0]; print('target',a)
iU=Inv(U0); print('U0 lead',iU.L, 'n0',iU.n0)
t0=time.time()
Rt=E.t  # Sum terms
# rebuild chain
chain=[]; x=a
while any(x): chain.append(x); x=F.par(x)[1]
print('chain',chain[::-1])
E2,_=F.EN(u,w)
X=[t for k,t in E2.t]
for k,(cf,S_) in enumerate(E2.t):
    if F.T[k][0]==a: tgt=S_.A; break
# walk Rt objects: Sum([(1,Prod(Y,Rt_p)),(-1,Der(Rt_p))])
objs=[]; o=tgt
while isinstance(o,Sum): objs.append(o); o=o.t[1][1].A
objs=objs[::-1]
for d_,o in enumerate(objs):
    lo=o.lo(0); t1=time.time(); x=o.co(0,lo); x1=o.co(0,lo+1)
    print('depth',d_+1,'lo',lo,'terms',len(x),len(x1),'deg',x.total_degree() if x!=0 else None,round(time.time()-t1,2),'s',flush=True)
