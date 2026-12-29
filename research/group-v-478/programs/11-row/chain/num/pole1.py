"""pole1.py: at z = 0+ (354 functions): combinations of the 9 annihilated solutions of np_354_0+.pkl that are annihilated also by the adjoint solutions with a pole of order 1 -> row/np_354_pole1.pkl (matrix), and class with poles up to 1 -> row/zc1_354.pkl"""
from cfg import *
import sys,pickle,time; sys.path[:0]=['src','row']; from blk import *; from nphead import *; t0=time.time(); ix=pickle.load(open('row/clo.pkl','rb'))[0]; n=len(ix); E=sub_(ix); D=pickle.load(open('row/np_%s_0+.pkl'%NB,'rb'))['F']['keep']
Z=pickle.load(open('row/zc_%s.pkl'%NB,'rb')); A=Local(adjoint(E),n,0); A.sol=[(fmpq(*sg),{m:[mat(x) for x in xs] for m,xs in g.items()},P,KS) for sg,g,P,KS in Z['A']]; F=Local(E,n,0); F.keep=[(fmpq(*sg),{m:[mat(x) for x in xs] for m,xs in g.items()},w,KS) for sg,g,w,KS in D]; HF=heads(F,3)
out={}
for p in (1,):
    w=A.select(lambda i,k,l:k<-p,0); print('class with pole up to',p,w,'%.0f s'%(time.time()-t0),flush=True)
HA=heads(A,3); X={}
for sg in HF:
    if HF[sg][1]: N,_=kernel(pairing(HA,HF,sg),None); X[str(sg)]=S(N); print(sg,'of',HF[sg][1],'left',N.ncols())
pickle.dump(X,open('row/np_%s_pole1.pkl'%NB,'wb'))
for (sg,gg,wa,KS),(sg2,g,P,_) in zip(A.keep,A.sol):
    r=sum(x.nrows() for xs in g.values() for x in xs); big=fmpq_mat(r,P+wa); r=0
    for m in g:
        for l,x in enumerate(g[m]):
            y=gg[m][l]
            for i in range(n):
                for j in range(P):
                    if x[i,j]!=0: big[r,j]=x[i,j]
                for j in range(wa):
                    if y[i,j]!=0: big[r,P+j]=y[i,j]
                r+=1
    R,rk=big.rref(); assert rk==P; out[(int(sg.p),int(sg.q))]=dict(hom=S(fmpq_mat(P,wa,[R[i,P+j] for i in range(P) for j in range(wa)])),part=S(fmpq_mat(P,1)))
Z['res'][1]=out; pickle.dump(Z,open('row/zc1_%s.pkl'%NB,'wb')); print('%.0f s'%(time.time()-t0))
