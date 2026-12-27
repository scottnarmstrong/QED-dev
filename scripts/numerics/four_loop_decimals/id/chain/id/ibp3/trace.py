"""Dirac traces of the three-loop words: the numerator of each word as scalar products."""
from family import *
@cache
def pairs(w):
    if not w:return [(1,())]
    return [((-1)**(j-1)*sg,((w[0],w[j]),)+p) for j in range(1,len(w))
            for sg,p in pairs(w[1:j]+w[j+1:])]
def tr(w):
    """tr/4, electron propagator numerator 1-i slash."""
    r=Counter()
    for bits in it.product([0,1],repeat=len(w)):
        if sum(bits)%2:continue
        sig=(-1)**(sum(bits)//2)
        order=tuple(j for i,t in enumerate(w) for j in ([t,10+i] if bits[i] else [t]))
        for sg,P in pairs(order):
            P=list(P);n=0
            for i in set(w):
                for j,(a,b) in enumerate(P):
                    if i in (a,b):
                        P.pop(j)
                        if a==b:n+=1;break
                        x=a+b-i
                        h=next(k for k,p in enumerate(P) if i in p)
                        t,u=P[h];P[h]=(x,t+u-i)
                        break
            r[n,tuple(sorted(tuple(sorted(p)) for p in P))]+=sg*sig
    return [(c*d**n,P) for (n,P),c in r.items() if c]
def tracevec(model,report=False):
    L=model.L;out={}
    for w in words(L):
        E=route(w)
        A,(T,*_)=canon(E,L);a=model.sec[model.ids[A]]
        vec=[matvec(v,T) for m,v in E]
        e=[0]*a.N
        for (m,v),u in zip(E,vec):e[A.index((m,signed(u)))]+=1
        poly={}
        for c,P in tr(w):
            r={tuple(e):c*2**(L-len(P))}
            for i,j in P:r=mul(r,a.dot(vec[i-10],vec[j-10]))
            acc(poly,r)
        r,h=model.norm(a.k,poly)
        if report:print(w,a.k,e,'=>',len(r),h)
        assert 8%h==0
        acc(out,r,8//h)
    return out,8*(2**L)
if __name__=='__main__':
    for L in (1,2,3):
        M=Model(L)
        v,h=tracevec(M,True)
        if L<3: print(v,h)
        for a in M.S:
            print(a.k,Counter((sum(e[:a.t])-a.t,-sum(e[a.t:])) for k,e in v if k==a.k))
