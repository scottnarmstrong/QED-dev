"""an.py FILE.. : r_i = G_i' - sum_j A_ij G_j at every log t in the files. G = M^w F, G' = -M^(w-1) D, M = -1/t (p^2 = -1). Errors: samples of different functions independent, F and D of one function with their covariance"""
import sys,pickle,math,collections; import numpy as np; from fractions import Fraction as Fr
V=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/')
P=[l.split() for l in open(V+'fourloop/basis/path884.ix')]; ln={t[0]:i for i,t in enumerate(P)}; cl=[l.split()[0] for l in open(V+'fourloop/basis/path884.closed')]; W={t[0]:8-sum(map(int,t[6].split(',')))+{'0':0,'C':1,'Q':2}[t[4]] for t in P}
A=pickle.load(open(V+'chain/path/mat/MATRIX884.pkl','rb')); pos={ln[c]:a for a,c in enumerate(cl)}
def mat(M):
    X=np.zeros((857,857)); f=lambda c:sum(Fr(x)*M**k for k,x in enumerate(c))
    for (i,j),(n,d) in A.items():
        if i in pos: X[pos[i],pos[j]]=float(f(n)/f(d))
    return X
def load(files):
    D=collections.defaultdict(lambda:[0,0.,0.,0.,0.,0.])
    for f in files:
        for l in open(f):
            t=l.split(); n=int(t[2]); F,d,vf,vd,cv=map(float,t[3:8]); r=D[t[1],t[0]]; r[0]+=n; r[1]+=n*F; r[2]+=n*d; r[3]+=n*n*vf; r[4]+=n*n*vd; r[5]+=n*n*cv; assert t[10]=='0'
    return {k:(r[0],r[1]/r[0],r[2]/r[0],r[3]/r[0]**2,r[4]/r[0]**2,r[5]/r[0]**2) for k,r in D.items()}
def resid(D,T,X=None):
    M=-1/math.exp(float(T)) if not isinstance(T,Fr) else T; Mq=Fr(M).limit_denominator(10**6); X=mat(Mq) if X is None else X; w=np.array([W[c] for c in cl]); Z=np.array([D[T,c] for c in cl]); m=float(M)
    G=m**w*Z[:,1]; H=-m**(w-1)*Z[:,2]; vG=m**(2*w)*Z[:,3]; vH=m**(2*w-2)*Z[:,4]; cv=-m**(2.*w-1)*Z[:,5] if False else -(m**w)*(m**(w-1))*Z[:,5]
    a=np.diag(X); r=H-X@G; v=(X**2)@vG+vH-2*a*cv; return X,G,H,vG,vH,r,np.sqrt(np.maximum(v,0))
if __name__=='__main__':
    D=load(sys.argv[1:]); Ts=sorted({k[0] for k in D},key=float)
    for T in Ts:
        X,G,H,vG,vH,r,s=resid(D,T); rel=s/abs(H); q=np.sort(rel); mx=np.max(abs(X*G),axis=1); ent=(abs(X*G)>4*s[:,None])&(X!=0); z=r/np.where(s>0,s,1)
        print('log t',T,'M %.4f'%(-1/math.exp(float(T))),'error/|G\'|: median %.3g, 75%% %.3g, 90%% %.3g'%tuple(q[[428,643,771]]),'rows below 2%%/5%%/10%%/25%%: %d %d %d %d'%tuple((rel<x).sum() for x in(.02,.05,.1,.25)),'entries seen at 4 sigma %d of %d'%(ent.sum(),(X!=0).sum()),'cancellation max/|G\'| median %.3g'%np.median(mx/abs(H)))
