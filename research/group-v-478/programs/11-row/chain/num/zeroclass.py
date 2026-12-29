"""zeroclass.py SUB 0+|0- OUT: all adjoint solutions at z = 0 (exact to order 6) and the class without pole, in the form of endclass.py"""
from cfg import *
import sys,pickle,time; sys.path[:0]=['src','row']; from blk import *; from nphead import *; t0=time.time(); sub,PT,OUT=sys.argv[1:4]; ix=pickle.load(open('row/clo.pkl','rb'))[0 if sub==NB else 1]; n=len(ix); E,pt=place(sub_(ix),PT); A=Local(adjoint(E),n,pt); A.exact(6); out={}
print('exponents',A.ex,'%.0f s'%(time.time()-t0),flush=True); w=A.select(lambda i,k,l:k<0,0)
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
pickle.dump(dict(ix=ix,A=[((int(sg.p),int(sg.q)),{m:[S(x) for x in xs] for m,xs in g.items()},P,KS) for sg,g,P,KS in A.sol],res={0:out}),open(OUT,'wb')); print('class',w,'%.0f s'%(time.time()-t0))
