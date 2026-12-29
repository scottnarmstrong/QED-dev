"""exb.py: exchange of 109033 (and 1016922) in the basis w/Btri.ix for candidates whose derivative is known from w/all.res: blocks, entries, closed system of the target"""
import sys; sys.path.insert(0,'src'); from dercheck import *; import re
exec(open('src/clos3.py').read().split("def rep(")[0].split("def scc")[1].join(["def scc",""])) if False else None
s=open('src/clos3.py').read(); sys.setrecursionlimit(20000); exec("def scc"+s.split("def scc")[1].split("def rep(")[0])
bb=[int(x) for x in np.fromfile('w/d1.res',dtype=np.int64)[2:2+m]]; T=[l.split() for l in open('w/Btri.ix')]; B=[int(t[0]) for t in T]; A=np.load('w/Atri.npy'); perm=None
M=C[[pos[b] for b in B]]%q
def inv(M):
    n=len(M); A=np.concatenate([M.copy(),np.eye(n,dtype=np.int64)],axis=1)
    for c in range(n):
        p=c+int(np.nonzero(A[c:,c])[0][0])
        if p!=c: A[[c,p]]=A[[p,c]]
        A[c]=A[c]*pow(int(A[c,c]),-1,q)%q; f=A[:,c].copy(); f[c]=0; A=(A-np.outer(f,A[c]))%q
    return A[:,n:]
Mi=inv(M); mul=lambda X,Y: np.mod(X.astype(np.float64)@Y.astype(np.float64),q).astype(np.int64); assert (mul(M,Mi)==np.eye(m)).all(); np.save('w/Mi.npy',Mi)
crd=lambda v: mul(np.atleast_2d(v),Mi)[0]
S0=[i for i,x in enumerate(B) if 700000<x<700999]+[B.index(109398)]
def ex(A,k,f,Df):
    iv=pow(int(f[k]),-1,q); B1=A.copy(); B1[k]=Df; ck=B1[:,k].copy(); g=(-f*iv)%q; g[k]=iv; B1[:,k]=0; return (B1+np.outer(ck,g))%q
def rep(A):
    c=scc(A); cl=closure(A,S0); return 'largest blocks %s entries %d closed %d with %d entries'%(sorted(map(len,c))[-3:],(A!=0).sum(),len(cl),(A[sorted(cl)]!=0).sum()),cl
if __name__=='__main__':
    print('Btri',rep(A)[0]); k9=B.index(109033); cl=rep(A)[1]; r=[i for i in range(m) if A[i,k9] and i!=k9]; print('functions whose derivative contains 109033',len(r),collections.Counter(T[i][1] for i in r),'in the closed system',sum(i in cl for i in r),'; row of 109033',[(B[j],int(A[k9,j])) for j in np.nonzero(A[k9])[0]])
    for old,new in ((109033,(111707,109737,110030,111779,112025,112365)),(1016922,(108303,108304,110005,108777,108952,110070,112365))):
        k=B.index(old)
        for i in new:
            f=crd(C[pos[i]]); d,mis=deriv(i)
            if d is None or not f[k]: print(old,i,'not possible',len(mis),f[k]); continue
            print(old,'->',i,ix[i][1],ix[i][2]+':'+ix[i][3],'depends on',int((f!=0).sum()),'functions, lines',sorted(collections.Counter(int(T[j][1]) for j in np.nonzero(f)[0]).items()),rep(ex(A,k,f,crd(d)))[0],flush=True)
