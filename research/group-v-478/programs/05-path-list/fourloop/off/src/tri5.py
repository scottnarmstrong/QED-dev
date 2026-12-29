"""tri5.py: can 109033 (and 1016922) leave the path basis?  First all other functions of w/Btri4.ix; which labels lie outside their span modulo h (those can replace it): by lines, kind, k at infinity, free of p.  -> w/repl5.pkl"""
import numpy as np,collections,pickle,sys
q=65521; a=np.fromfile('w/all.res',dtype=np.int64); n,m=int(a[0]),int(a[1]); a=a[2+m:].reshape(n,m+1); ids=[int(x) for x in a[:,0]]; pos={x:i for i,x in enumerate(ids)}; C=a[:,1:].astype(np.float64)
ix={}
for f in ('w/pref.d.ix','w/c0.d.ix','w/c2.d.ix'):
    for l in open(f): t=l.split(); ix[int(t[0])]=t
g={}
for f in ('w/grow78.txt','w/grow9.txt','w/grow10.txt','w/grow11.txt'):
    for l in open(f):
        t=l.split()
        if len(t)>8 and t[1].isdigit() and t[2]=='lines': g[int(t[0])]=(int(t[t.index('k')+1]),'FREE' in t)
B=[int(l.split()[0]) for l in open('w/Btri4.ix')]
def elim(rows):
    R=np.zeros((0,m)); piv=[]
    X0=C[[pos[i] for i in rows]]
    for s in range(0,len(rows),300):
        X=X0[s:s+300].copy()
        if piv: X=np.mod(X-np.mod(X[:,piv]@R,q),q)
        for i in range(len(X)):
            nz=np.nonzero(X[i])[0]
            if not len(nz): print('dependent',rows[s+i]); continue
            p=int(nz[0]); r=np.mod(X[i]*pow(int(X[i,p]),-1,q),q)
            if i+1<len(X): X[i+1:]=np.mod(X[i+1:]-np.outer(X[i+1:,p],r),q)
            if piv: R=np.mod(R-np.outer(R[:,p],r),q)
            R=np.vstack([R,r]); piv.append(p)
    return R,piv
out={}
for rem in ([109033],[1016922],[109033,1016922]):
    R,piv=elim([b for b in B if b not in rem]); free=[c for c in range(m) if c not in set(piv)]; res=np.zeros((n,len(free)))
    for s in range(0,n,2000): X=C[s:s+2000]; res[s:s+2000]=np.mod(X[:,free]-np.mod(X[:,piv]@R[:,free],q),q)
    out[tuple(rem)]=res; nz=[ids[i] for i in range(n) if res[i].any()]; print('removed',rem,'rank of the rest',len(piv),'; labels outside the span',len(nz))
    v=[i for i in nz if i in ix and i not in rem]; print('  without index',len(nz)-len(v)-sum(r in nz for r in rem)); good=[i for i in v if g.get(i,(0,True))[0]>=1 and not g[i][1] and ix[i][4]!='Q']
    print('  by lines, kind:',sorted(collections.Counter((ix[i][1],ix[i][4],'free of p' if g.get(i,(9,None))[1] else 'k=%s'%min(g.get(i,('?',0))[0],1)) for i in v).items()))
    good.sort(key=lambda i:(int(ix[i][1]),ix[i][-1]!='1',ix[i][4],int(ix[i][5]),i)); print('  depends on p, k>=1, no square:',len(good))
    for i in good[:14]: print('    ',i,' '.join(ix[i][1:]),'k',g[i][0],res[pos[i]].astype(int).tolist())
pickle.dump((ids,out),open('w/repl5.pkl','wb'))
