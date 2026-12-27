import sys
arg=sys.argv[1:]; sys.argv=['x','0','0']
exec(open('fuchs.py').read().split("if __name__")[0])
import numpy as np, time
from collections import Counter
p=2147483629
def tomod(s,L):
    R=np.zeros((4,len(L),len(L)),dtype=object); ZK=(0,1,3,4)
    for a,i in enumerate(L):
        for b,j in enumerate(L):
            x=s.A[i].get(j)
            if x:
                for t,k in enumerate(ZK): r=res(x,k); R[t,a,b]=int(r.p)*pow(int(r.q),-1,p)%p
    return R.astype(np.int64)
def ratp(a):
    r0,r1,t0,t1=p,a,0,1
    while r1*r1*2>p: w=r0//r1; r0,r1,t0,t1=r1,r0-w*r1,t1,t0-w*t1
    return (r1,t1) if t1>0 else (-r1,-t1)
def cost(R): nz=(R!=0); return 3*int(nz.any(0).sum())+int(nz.sum())
def op(R,i,j,c): # F_i += c F_j
    R=R.copy(); R[:,i,:]=(R[:,i,:]+c*R[:,j,:])%p; R[:,:,j]=(R[:,:,j]-c*R[:,:,i])%p; return R
def inv_arr(a): 
    o=np.ones_like(a); b=a.copy(); e=p-2
    while e:
        if e&1:o=o*b%p
        b=b*b%p; e>>=1
    return o
def sparsify(R,ok,maxit=2000,verbose=True):
    n=R.shape[1]; ops=[]; cur=cost(R); it=0
    while it<maxit:
        it+=1; best=None; IV=np.where(R!=0,inv_arr(R),0)
        for i in range(n):
            for j in range(n):
                if i==j or not ok[i][j]: continue
                a=(-R[:,i,:]*IV[:,j,:])%p; b=(R[:,:,j]*IV[:,:,i])%p
                cnt=Counter(a[a!=0].tolist()); cnt.update(b[b!=0].tolist())
                for c,m in cnt.most_common(4):
                    if m<2: break
                    S=op(R,i,j,c); d=cost(S)-cur
                    if d<0 and (best is None or d<best[0]): best=(d,i,j,c)
        if best is None: break
        d,i,j,c=best; R=op(R,i,j,c); cur+=d; ops.append((i,j,c))
    return R,ops,cur
if __name__=='__main__':
    P=[()]+pickle.load(open('bal.pkl','rb'))[:12]
    for n in map(int,arg):
        s,bl,log=run((fmpq(0),H),(fmpq(0),-H),path=P[n]); assert not log; L=[x for c in bl for x in c]; R=tomod(s,L); t=time.time()
        reach=[[True]*len(L) for _ in L]
        reach=np.array(R.any(0)|np.eye(len(L),dtype=bool)); 
        for _ in range(7): reach=(reach.astype(int)@reach.astype(int))>0
        lv=reach.sum(1); ok=[[bool(reach[i,j]) or lv[j]<=lv[i] and not reach[j,i] for j in range(len(L))] for i in range(len(L))]
        print(n,'start entries',int(R.any(0).sum()),'residues',int((R!=0).sum())); R2,ops,c=sparsify(R,ok); print('  after',len(ops),'steps: entries',int(R2.any(0).sum()),'residues',int((R2!=0).sum()),time.time()-t,flush=True)
        print('  factors',Counter(str(ratp(c)) for _,_,c in ops).most_common(12)); pickle.dump((n,P[n],L,ops),open('sp_%d.pkl'%n,'wb'))
