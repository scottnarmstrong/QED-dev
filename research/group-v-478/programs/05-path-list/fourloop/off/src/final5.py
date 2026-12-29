"""final5.py: the final path basis: w/Btri4.ix with 109033 -> X and 1016922 -> 108303; matrix of the derivatives modulo h in this basis from w/d1.res, w/d7.res, w/all.res; blocks, closed systems. X = argument; writes w/Bpath.ix, w/Apath.npy, w/closed_path.txt when a second argument is given"""
import sys; sys.path.insert(0,'src'); from exb import *
X=int(sys.argv[1]); d7=np.fromfile('w/d7.res',dtype=np.int64); b7=[int(x) for x in d7[2:2+m]]; d7=d7[2+m:].reshape(-1,m+1); D7={int(x):r for r,x in enumerate(d7[:,0])}; p7=[b7.index(b) for b in B]
new7=[l.split() for l in open('w/new7.ix')]; f7={int(t[0]):(d7[D7[int(t[0])],1:][p7]%q,d7[D7[600000+i],1:][p7]%q) for i,t in enumerate(new7)}
bad=sum((crd(C[pos[i]])!=v[0]).any() for i,v in f7.items()); print('new functions',len(f7),'; coordinates different from the earlier run',bad)
N4=[l.split() for l in open('w/Btri4.ix')]; N=[ix[X] if t[0]=='109033' else ix[108303] if t[0]=='1016922' else t for t in N4]; N.sort(key=lambda t:int(t[1])); ids5=[int(t[0]) for t in N]; assert len(set(ids5))==884
F=np.zeros((m,m),dtype=np.int64); DF=F.copy(); src=collections.Counter()
for r,i in enumerate(ids5):
    if i in B: k=B.index(i); F[r,k]=1; DF[r]=A[k]; src['old']+=1
    elif i in f7: F[r],DF[r]=f7[i]; src['step 7']+=1
    else:
        d,mis=deriv(i); assert d is not None; F[r]=crd(C[pos[i]]); DF[r]=crd(d); src['known labels']+=1
print('sources of the derivatives',dict(src)); Fi=inv(F); A5=mul(DF,Fi); assert (mul(A5,F)==DF).all()
lin=[int(t[1]) for t in N]; c=scc(A5); S5=[r for r,i in enumerate(ids5) if 700000<i<700999 or i==109398]; assert len(S5)==283; cl=closure(A5,S5)
print('X',X,'entries',int((A5!=0).sum()),'blocks',len(c),sorted(collections.Counter(map(len,c)).items()),'closed system',len(cl),'with',int((A5[sorted(cl)]!=0).sum()),'entries'); big=max(c,key=len); print('  largest block',[(ids5[i],lin[i],N[i][2]+':'+N[i][3]) for i in big])
print('  new functions in the closed system',[i for r,i in enumerate(ids5) if r in cl and i not in B],'; squares',sum(t[4]=='Q' for t in N),'; free of p in the closed system: see FAR-END; kinds',dict(collections.Counter(t[4] for t in N)),'lines',sorted(collections.Counter(lin).items()))
if len(sys.argv)>2:
    np.save('w/Apath.npy',A5); out=[]
    for t in N:
        t=list(t)
        if t[0]=='1036816': t[7]='.'.join(reversed(t[7].split('.')))
        out.append(' '.join(t))
    open('w/Bpath.ix','w').write('\n'.join(out)+'\n'); open('w/closed_path.txt','w').write('\n'.join(str(ids5[r]) for r in sorted(cl))+'\n')
