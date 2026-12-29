"""choose1.py RES q OUT PREF.ix IX...: a set of labels belongs to a basis of the module iff its coordinates are independent modulo q. Greedy: first the labels of PREF.ix in their order, then the others (cheap ones first).
Prints the labels of PREF that depend on earlier ones, with the earlier labels in the relation, and the labels that were taken in addition"""
import sys,numpy as np
a=np.fromfile(sys.argv[1],dtype=np.int64); q=int(sys.argv[2]); n,m=int(a[0]),int(a[1]); a=a[2+m:].reshape(n,m+1); ids=a[:,0].tolist(); C=a[:,1:]; pos={x:i for i,x in enumerate(ids)}
rd=lambda f:[l.split() for l in open(f)]; pre=rd(sys.argv[4]); ix={int(t[0]):t for f in sys.argv[4:] for t in rd(f)}; cost={'0':0,'C':1,'Q':2,'G':3}
first=[int(t[0]) for t in pre]; miss=[x for x in first if x not in pos]; print('labels',n,'functions',m,'preferred',len(first),'without value',miss); ps=set(first)
order=[pos[x] for x in first if x in pos]+sorted((i for i in range(n) if ids[i] in ix and ids[i] not in ps),key=lambda i:(cost[ix[ids[i]][4]]+(0 if ix[ids[i]][8]=='1' else .5),int(ix[ids[i]][5]),-int(ix[ids[i]][1]),ids[i]))
M=C[order].T.copy()%q; piv=[]; r=0; fall=[]; np0=len(first)-len(miss)
for c in range(len(order)):
    nz=np.nonzero(M[r:,c])[0]
    if len(nz)==0:
        if c<np0: fall.append((ids[order[c]],[ids[order[piv[k]]] for k in np.nonzero(M[:r,c])[0]]))
        continue
    p=r+nz[0]; M[[r,p]]=M[[p,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,q)%q; f=M[:,c].copy(); f[r]=0; k=np.nonzero(f)[0]; M[k]=(M[k]-f[k,None]*M[r])%q; piv.append(c); r+=1
    if r==m: break
if r==m: 
    for c in range(piv[-1]+1,np0): fall.append((ids[order[c]],['basis full']))
print('basis',r,'of',m,'; preferred labels that stay',sum(c<np0 for c in piv),'fall out',len(fall))
for x,d in fall: print('FALL',x,' '.join(ix[x][1:8]),'| depends on',*d)
with open(sys.argv[3],'w') as o:
    for c in piv: print(*ix[ids[order[c]]],file=o)
