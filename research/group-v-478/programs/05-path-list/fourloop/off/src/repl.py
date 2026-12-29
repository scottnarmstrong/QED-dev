"""repl.py: 700211 lies modulo h in the span of labels with fewer lines and other functions of its level. Which labels can take its place: on the shell (coordinate of 700211 not zero, ../w/all31b.cm) and off the shell (not in V(<lines) + the other functions of the 283 of the level)"""
import sys,numpy as np,collections; q=65521; sys.argv=['x','w/all.res','65521']
a=np.fromfile('w/all.res',dtype=np.int64); n,m=int(a[0]),int(a[1]); a=a[2+m:].reshape(n,m+1); pos={int(x):i for i,x in enumerate(a[:,0])}; C=a[:,1:].astype(np.float64)
rd=lambda f:[l.split() for l in open(f)]; key=lambda t:(t[2],t[3],t[4],t[6],t[7] if t[4]!='0' else '1'); BT=rd('w/Btri.ix'); pre=rd('w/pref.d.ix')
def invm(M):
    M=np.hstack([M.copy(),np.eye(len(M))])
    for c in range(len(M)):
        p=c+int(np.nonzero(M[c:,c])[0][0]); M[[c,p]]=M[[p,c]]; M[c]=np.mod(M[c]*pow(int(M[c,c]),-1,q),q); f=M[:,c].copy(); f[c]=0; k=np.nonzero(f)[0]; M[k]=np.mod(M[k]-np.outer(f[k],M[c]),q)
    return M[:,len(M):]
I=invm(np.array([C[pos[int(t[0])]] for t in BT])); co=lambda i:np.mod(C[pos[i]]@I,q)
r=co(700211); nz=np.nonzero(r)[0]; print('700211 =',len(nz),'functions, by lines',sorted(collections.Counter(int(BT[j][1]) for j in nz).items()),'of the 283:',[(BT[j][0],BT[j][1],BT[j][2]+':'+BT[j][3]) for j in nz if BT[j][0][:2]=='70'])
print('others',[(BT[j][0],BT[j][1],BT[j][2]+':'+BT[j][3],BT[j][8]) for j in nz if BT[j][0][:2]!='70'][-12:])
sys.path.insert(0,'../src'); from greedy import load
rk,at,M=load('../w/all31b.cm'); ix={}
import os
no=dict(l.split() for l in open('../w/F.d.no')); pw={x[0]:x for x in rd('../w/pw.ix')}
for x in rd('../w/B.ix'): ix[int(x[0])]=x
for a_,b_ in no.items(): ix[int(a_)]=pw[b_]
on={key(x[:7]+[x[7] if len(x)>7 else '1']):i for i,x in ix.items() if i in at}; pick=[int(l) for l in open('../basis/set1w.ord')]
def inv2(M_): return invm(M_.astype(np.float64))
J=inv2(M[[at[p] for p in pick]]); c211=J[:,210]   # coordinate of function 211
cand=[t for f in ('w/c0.d.ix','w/c2.d.ix') for t in rd(f) if t[8]=='1' and key(t) in on and int(t[0]) in pos]; print('labels with both images',len(cand))
rh={}
for f in ('../w/rh.B','../w/rh.F'):
    for l in open(f): x=l.split(); rh[int(x[0])]=tuple(map(int,x[1:]))
# level quotient: coordinates in Btri of functions that are neither of fewer lines nor of the 283
out=[]
for L in (7,8,9,10,11):
    free=[j for j,t in enumerate(BT) if int(t[1])>=L and not (int(t[1])==L and t[0][:2]=='70')]
    X=[t for t in cand if int(t[1])==L]; o=[float(M[at[on[key(t)]]].astype(np.float64)@c211%q) for t in X]; Y=[t for t,v in zip(X,o) if v]; Z=np.mod(np.array([C[pos[int(t[0])]] for t in Y])@I,q) if Y else np.zeros((0,m)); ok=[t for t,z in zip(Y,Z) if np.any(z[free])]
    print('lines',L,'labels',len(X),'possible on the shell',len(Y),'and off the shell',len(ok)); out+=[(rh[on[key(t)]][4]>0,rh[on[key(t)]][2],sum(max(0,int(y)) for y in t[6].split(',')),t) for t in ok]
out.sort(key=lambda x:x[:3]); print('row height of 700211',rh[pick[210]])
for x in out[:14]: print(x[1],x[2],' '.join(x[3]),rh[on[key(x[3])]],on[key(x[3])])
print('Q labels are not in this list')
