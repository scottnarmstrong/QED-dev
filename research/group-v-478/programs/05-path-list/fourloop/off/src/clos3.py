"""clos3.py RES BASIS.ix IXALL: matrix of the derivatives at d=4 (one z, modulo q) in the basis with few lines first (BASIS.ix); IXALL = BASIS + function 700211 as last line. Entries, blocks (strongly connected), closed systems; the same when 700211 takes the place of a function on which it depends (= set1w unchanged)"""
import sys,numpy as np,collections; q=65521; sys.setrecursionlimit(20000)
a=np.fromfile(sys.argv[1],dtype=np.int64); n,m=int(a[0]),int(a[1]); bid=[int(x) for x in a[2:2+m]]; a=a[2+m:].reshape(n,m+1); ids={int(x):i for i,x in enumerate(a[:,0])}
T=[l.split() for l in open(sys.argv[2])]; TA=[l.split() for l in open(sys.argv[3])]; ix=[int(t[0]) for t in T]; assert set(bid)==set(ix); col={b:j for j,b in enumerate(bid)}; perm=[col[b] for b in ix]; row=lambda i:a[ids[i],1:][perm]
assert [int(t[0]) for t in TA[:m]]==ix; A=np.array([row(500000+i) for i in range(m)]); f=row(int(TA[m][0])); Df=row(500000+m); np.save('w/Atri.npy',A)
lin=[int(t[1]) for t in T]; sect=[t[2]+':'+t[3] for t in T]
def scc(A):
    m=len(A); G=[[int(j) for j in np.nonzero(A[i])[0] if j!=i] for i in range(m)]; idx={};low={};st=[];on=set();comp=[];k=[0]
    def dfs(v):
        idx[v]=low[v]=k[0];k[0]+=1;st.append(v);on.add(v)
        for w in G[v]:
            if w not in idx: dfs(w);low[v]=min(low[v],low[w])
            elif w in on: low[v]=min(low[v],idx[w])
        if low[v]==idx[v]:
            c=[]
            while True:
                w=st.pop();on.discard(w);c.append(w)
                if w==v: break
            comp.append(c)
    for v in range(m):
        if v not in idx: dfs(v)
    return comp
def closure(A,S):
    S=set(S)
    while True:
        U=S|{int(j) for i in S for j in np.nonzero(A[i])[0]}
        if U==S: return S
        S=U
def rep(name,A,names,start):
    c=scc(A); s=sorted(collections.Counter(map(len,c)).items()); cl=closure(A,start); print('%s: entries %d ; blocks %d, sizes %s, largest %d ; closed system of the 283: %d ; entries in it %d ; mean per row %.1f'%(name,int((A!=0).sum()),len(c),s,s[-1][0],len(cl),int((A[sorted(cl)]!=0).sum()),(A[sorted(cl)]!=0).sum()/len(cl)),flush=True); return c,cl
S0=[i for i,x in enumerate(ix) if 700000<x<700999]; pl=ix.index(109398); print('of the 283 in the basis',len(S0),'; place of 6:1^11',pl)
c,cl=rep('few lines first, no. 211 exchanged',A,ix,S0+[pl]); big=max(c,key=len); print('  largest block',[(ix[i],lin[i],sect[i]) for i in big][:14]); print('  functions outside the closed system by lines',sorted(collections.Counter(lin[i] for i in range(m) if i not in cl).items()))
open('w/closed_tri.txt','w').write('\n'.join(str(ix[i]) for i in sorted(cl))+'\n')
nz=[int(j) for j in np.nonzero(f)[0]]; print('no. 211 depends on',len(nz),'functions, lines',sorted(collections.Counter(lin[j] for j in nz).items()))
C=[j for j in nz if ix[j]<700000]; best=[]
for k in sorted(C,key=lambda j:(-lin[j],j))[:40]:
    iv=pow(int(f[k]),-1,q); B=np.vstack([A[:k],Df[None],A[k+1:]]).copy(); ck=B[:,k].copy(); g=(-f*iv)%q; g[k]=iv; B[:,k]=0; B=(B+np.outer(ck,g))%q; s=scc(B); best.append((max(map(len,s)),int((B!=0).sum()),k))
    if len(best)==1: B0=B
best.sort(); print('set1w unchanged, 700211 in place of one of its functions (40 with most lines tried): (largest block, entries, function)',[(x,y,ix[k],lin[k],sect[k]) for x,y,k in best[:5]],'worst',best[-1][:2])
k=best[0][2]; iv=pow(int(f[k]),-1,q); B=np.vstack([A[:k],Df[None],A[k+1:]]).copy(); ck=B[:,k].copy(); g=(-f*iv)%q; g[k]=iv; B[:,k]=0; B=(B+np.outer(ck,g))%q; rep('set1w unchanged, best place',B,None,S0+[k])
