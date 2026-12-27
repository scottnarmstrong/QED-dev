"""Vacuum integrals at vanishing external momentum (s = 0)."""
from reduce import *
def atzero(M,i):
    k,e=i;A=M.sec[k];L=M.L
    assert min(e)>=0
    edges=[(m,v[:-1]+(0,)) for m,v in A.A]
    b,T=canon(tuple(edges),L)
    B=M.sec[M.ids[b]]
    v=[0]*A.N
    for (m,u),n in zip(edges,e):
        j=b.index((m,signed(matvec(u,T[0]))))
        v[j]+=n
    return B.k,tuple(v)
if __name__=='__main__':
    M=Model(3,True)
    print(M.S)
    Z=Solver(M);Z.base(2)
    for a in M.S:
        print(desc((a.k,a.b)),Z.reduce({(a.k,a.b):one}))
