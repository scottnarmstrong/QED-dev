"""A basis of s-integrals on which the derivatives in K and L close (modulo a prime)."""
from kernel_relations import *
import sys
def forms(level=1):
    F={}
    one=lambda e:(('n',-1),)+e
    F['1']=[(2,3,(('s',-1),))]; F['JK']=[(2,3,(('a',-1),))]; F['JL']=[(2,3,(('b',-1),))]
    F['1/y']=[(1,1,())]; F['1/yr2']=[(1,1,(('r',-1),))]; F['s/yr2']=[(1,1,(('r',-1),('s',1)))]
    F['(n/r-1)/w']=[(1,1,(('n',1),)),(-1,3,())]
    F['1/yn']=[(1,1,(('n',-1),))]; F['1/wn']=[(1,3,(('n',-1),))]
    F['1/yq']=[(1,1,(('q',-1),))]; F['s/yq']=[(1,1,(('q',-1),('s',1)))]; F['1/wq']=[(1,3,(('q',-1),))]; F['s/wq']=[(1,3,(('q',-1),('s',1)))]
    F['l(1/r-1/n)']=[(1,2,()),(-1,0,(('n',-1),))]
    F['l/n2']=[(1,0,(('n',-2),))]; F['l/rn']=[(1,2,(('n',-1),))]
    F['l(n/r-1)']=[(1,2,(('n',1),)),(-1,0,())]
    F['l/r3']=[(1,2,(('r',-1),))]; F['ls/r3']=[(1,2,(('r',-1),('s',1)))]; F['l/r2']=[(1,0,(('r',-1),))]
    F['s2/yr2']=[(1,1,(('r',-1),('s',2)))]; F['1/yn2']=[(1,1,(('n',-2),))]; F['1/wn2']=[(1,3,(('n',-2),))]
    F['1/wr2']=[(1,3,(('r',-1),))]; F['s/wr2']=[(1,3,(('r',-1),('s',1)))]
    F['1/yq2']=[(1,1,(('q',-2),))]; F['s/yq2']=[(1,1,(('q',-2),('s',1)))]
    F['e6']=[(1,3,(('n',1),)),(-1,1,(('r',1),))]
    return F
def zero(C):
    K,L=C.K,C.L; S=K+L; i=inv(S+4); jk=(3,(('a',-1),)); jl=(3,(('b',-1),))
    return [[(1,3,(('q',-1),('s',1))),(-2*i,)+jk,(-2*i,)+jl],
      [(1,3,(('q',-1),)),(-(K+2)*i*inv(K-L),)+jk,((L+2)*i*inv(K-L),)+jl],
      [(1,1,(('n',1),)),(-1,3,()),(K*L,1,()),(-K*L*(K-L)**2,1,(('q',-1),)),(-K*L*(3*S+K*L+8),1,(('q',-1),('s',1)))]]
import kernel_relations as ker
ker.ZERO=zero
F=forms(); names=['1','JK','JL','1/y','e6','(n/r-1)/w','s/yq','l(1/r-1/n)']+[x for x in F if x not in ('1','JK','JL','1/y','e6','(n/r-1)/w','s/yq','l(1/r-1/n)')]
for v in F.values():
    for i,t in enumerate(v): v[i]=(t[0]%p,)+t[1:]
def closure(C,cs,verbose=True):
    fl=[F[n] for n in names]; b=[n for n in names if bad(C,F[n],2)]
    if b and verbose: print('not convergent',b)
    T=Tterms(C); dc=Tdc(C)
    tg=[('T',lambda pt:evalterms(C,pt,T))]; done={}
    while tg:
        out,ind,sz=reduce(C,cs,fl,[t for _,t in tg]); new=set()
        for (nm,_),o in zip(tg,out):
            done[nm]=None if o is None else {names[k]:v for k,v in o.items()}
            if o: new|={names[k] for k in o}
            if verbose: print(nm,'->',done[nm] and list(done[nm]))
        tg=[]
        for x in names:
            if x in new:
                for d in 'KL':
                    if (d,x) not in done: tg.append(((d,x),lambda pt,x=x,d=d:dterms(C,pt,F[x],d)))
    if verbose: print('independent',[names[i] for i in ind],sz)
    return done
def Tdc(C): return None
