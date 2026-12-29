"""nosq2.py: off the shell: rank modulo h of all labels without square (w/all.res), and which further squares the path basis needs besides those of the target"""
import sys,numpy as np; q=65521
a=np.fromfile('w/all.res',dtype=np.int64); n,m=int(a[0]),int(a[1]); a=a[2+m:].reshape(n,m+1); pos={int(x):i for i,x in enumerate(a[:,0])}; C=a[:,1:].astype(np.float64)
ix={}; 
for f in ('w/pref.d.ix','w/c0.d.ix','w/c2.d.ix'):
    for l in open(f): t=l.split(); ix[int(t[0])]=t
B=[l.split() for l in open('w/Btri2.ix')]
def rank(order):
    R=np.zeros((0,m)); piv=[]; keep=[]
    for s in range(0,len(order),400):
        blk=order[s:s+400]; X=C[[pos[i] for i in blk]].copy()
        if piv: X=np.mod(X-np.mod(X[:,piv]@R,q),q)
        for i,x in enumerate(blk):
            nz=np.nonzero(X[i])[0]
            if not len(nz): continue
            p=int(nz[0]); r=np.mod(X[i]*pow(int(X[i,p]),-1,q),q)
            if i+1<len(blk): X[i+1:]=np.mod(X[i+1:]-np.outer(X[i+1:,p],r),q)
            if piv: R=np.mod(R-np.outer(R[:,p],r),q)
            R=np.vstack([R,r]); piv.append(p); keep.append(x)
        if len(piv)==m: break
    return keep
ns=[int(t[0]) for t in B if t[4]!='Q']; oth=[i for i,t in ix.items() if t[4]!='Q' and i in pos]; k=rank(ns+sorted(oth,key=lambda i:(int(ix[i][1]),i))); print('without squares',len(k),'of',m)
T=[int(t[0]) for t in B if t[4]=='Q' and t[0][:2]=='70']; k2=rank(ns+T+sorted(oth,key=lambda i:(int(ix[i][1]),i))); S=set(ns+T); print('with the squares of the target:',len(k2),'; squares kept',sum(i in set(T) for i in k2),'; new',[ix[i][:8] for i in k2 if i not in S])
