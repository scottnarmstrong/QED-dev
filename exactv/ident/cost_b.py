"""f3b: cost model of cost.py (one f3h check = 0.2576 M steps)"""
import cost; from cost import *; import lnum_b,itertools,random,resource; from lnum_b import bLine,bExt,bNuL,bNuR,labels,load_b
from degd_f import info,fromP
from flint import fmpz_mat
def st(f): CNT.clear(); r=f(); s=CNT['cell']+CNT['merge']; CNT.clear(); return r,s
T,S,DL=labels(); T=T+S; ID=[[1,0,0],[0,1,0],[0,0,1]]; random.seed(5)
def basis(B,w):
    Mi=fmpz_mat(B).inv(); I=[[int(Mi[i,j]) for j in range(3)] for i in range(3)]; r=[]
    for v,e in zip(bLine,bExt): u=[sum(v[i]*I[i][j] for i in range(3)) for j in range(3)]; r.append(den(u,e,sum(a*b for a,b in zip(u,w))))
    return r
ORD=[[5,4,6,3,7,8,1,2,0]]+[random.sample(range(9),9) for _ in range(14)]
def study(nm,labs,nu,D,full):
    vo=min((st(lambda:expand(labs,nu,D,v,5))[1],v) for v in ORD)[1]; R,a=st(lambda:expand(labs,nu,D,vo)); _,a5=st(lambda:expand(labs,nu,D,vo,5)); per=[]
    for j in range(max(len(c) for t,c in labs)): L=[(t,[c[j]]) for t,c in labs if len(c)>j and c[j]]; per.append(st(lambda:expand(L,nu,D,vo))[1])
    info('integrand '+nm,R); print('   expansion: d symbolic',a,'per power of d',per,'sum',sum(per),'| one d',a5); G={}
    for m,v in R.items(): G.setdefault(grade(m),{})[m]=v
    big=sorted(G.values(),key=len)[-6:]; vm=min((sum(st(lambda:mean(p,v))[1] for p in big),v) for v in [[8,7,5,2,6,4,1,3,0]]+[random.sample(range(9),9) for _ in range(40)])[1]; Q={}; s=[];s5=[];deg=[]
    for k,p in G.items(): q,x=st(lambda:mean(p,vm)); Q.update(q); s.append(x); s5.append(st(lambda:mean(fixd(p,5),vm,5))[1]); deg.append(max([m[9] for m in q] or [0]))
    info('mean '+nm,Q); all5=st(lambda:mean(fixd(R,5),vm,5))[1]; bins=[]; cap=max(max(s),150000)
    for x in sorted(s,reverse=True):
        for b in bins:
            if b[0]+x<=cap: b[0]+=x; break
        else: bins.append([x])
    print('   mean by multidegree: components',len(s),'steps',sum(s),'largest',max(s),'checks',len(bins),'of at most',cap,'| one d: by multidegree',sum(s5),'all at once',all5,'| degrees',min(deg),'to',max(deg),flush=True); return Q
if __name__=='__main__':
    N,DEL,E3=load_b(); Q=study('Lean basis k1,k2,k3',T,bNuL,basis(ID,(0,0,0)),1); print('   mean = bNum coefficient by coefficient:',Q==fromP(N))
    Q=study('data basis k1,k2,p-k2-k3 (line 6)',T,bNuL,basis([[1,0,0],[0,1,0],[0,1,1]],(0,0,1)),1)
    study('basis k1,k2,k2+k3 without shift',T,bNuL,basis([[1,0,0],[0,1,0],[0,1,1]],(0,0,0)),1)
    study('bDel, Lean basis',DL,bNuR,basis(ID,(0,0,0)),1)
    # substitution of block variables, digits z,w,p,q,y,u,x = 0..6
    E=lambda *i:tuple(sum(j==k for j in i) for k in range(10)); z,w,p,q,y,u,x=range(7)
    sh=[{E(q):1,E(y,z):-1},{E(z):1},{E(x):1,E(x,z):-1},{E(p):1,E(y,y,w):1},{E(y,w):-1},{E(y,x,w):1},{E(w):1},{E(x,w):-1},{E(u):1,E(x,x,w):1}]
    for nm,P in (('bNum',N),('bDel',DEL),('E[D3 D4 D5]',E3)):
        n0=fromP(P); r=min(((lambda t:(t[1],len(t[0]),v))(st(lambda:subst(n0,sh,v))) for v in [random.sample(range(9),9) for _ in range(12)])); print('bBlk',nm,len(n0),'->',r[1],'terms, steps',r[0])
    info('bNum',fromP(N)); info('bDel',fromP(DEL)); info('E345',fromP(E3))
    print('MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20)
