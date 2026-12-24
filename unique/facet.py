# he6 definition: facet scaling relations of Newt(U+F) (Lee-Pomeransky form G(s,k)=int a^{s-1}(U+F)^{-k}) down to convergent integrals; against own IBP value of the label (dr_val.py)
import sys,os,itertools,numpy as np
from math import gamma,lgamma
from ana import *
x='2b'; n,L,U,F,_=fam(x); P=dict(U); P.update(F); R=[tuple(map(int,l.split())) for l in open('2b_unc.rays')]; R=[v for v in R if isray([list(P)],v,n)]; g={v:mn(list(P),v) for v in R}
def Lr(v,s,k,d): return dot(s,v)-(d/2+k)*g[v]
H=float(sys.argv[1]) if len(sys.argv)>1 else .5
ul=np.arange(-48,48.01,H); X,Y,Z=np.meshgrid(*[np.exp(ul)]*3,indexing='ij',sparse=True); al=[X,Y,Z,1.]
ev=lambda Q:sum(c*np.prod([1.])*__import__('functools').reduce(lambda u,w:u*w,[a**k for a,k in zip(al,e) if k],1.) for e,c in Q.items())
UU,FF=ev(U),ev(F); PH_=np.log(FF)-np.log(UU); lU=np.log(UU); LG=[np.log(X),np.log(Y),np.log(Z)]
def leaf(s,k,d):
    K=d/2+k; w=sum(s)-L*K   # projective: Z=Gamma(w) int U^-K (F/U)^-w ; G=Z*Gamma((L+1)K-|s|)/Gamma(K)
    I=float(np.sum(np.exp(sum(a*l for a,l in zip(s,LG))-K*lU-w*PH_)))*H**3
    return gamma(w)*I*gamma((L+1)*K-sum(s))/gamma(K)
def value(s0,k0,d,mar):
    todo={(tuple(s0),k0):1.}; res=0; leaves=0; mind=9
    while todo:
        k=min(q[1] for q in todo); nxt={}
        for (s,kk),c in todo.items():
            v=min(R,key=lambda v:Lr(v,s,kk,d)/max(map(abs,v)))
            if Lr(v,s,kk,d)>=mar: res+=c*leaf(s,kk,d); leaves+=1; continue
            D=Lr(v,s,kk,d); mind=min(mind,abs(D))
            for m,cm in P.items():
                e=dot(m,v)-g[v]
                if e: q=(tuple(a+b for a,b in zip(s,m)),kk+1); nxt[q]=nxt.get(q,0)+c*(d/2+kk)*cm*e/D
        todo=nxt
    K=d/2+k0; return res*gamma(K)/gamma((L+1)*K-sum(s0)),leaves,mind
for d in(3.9,4.1):
    for nm,s0 in(('J22',(1,1,2,2)),('J31',(1,1,3,1))):
        for mar in(.45,1.05):
            v,l,md=value(s0,0,d,mar); print('d',d,nm,'facet value',v/gamma(s0[2])/gamma(s0[3]),'leaves',l,'smallest divisor',round(md,3),flush=True)
