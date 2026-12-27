"""Weights, rates and amplification of the panels (library)."""
from sol import DD,NN,shift,BR,fmpq,math
import sys, pickle
import numpy as np
from flint import fmpq
S=int(sys.argv[1]) if len(sys.argv)>1 else 8
norm1=lambda l:sum(map(abs,l)); d=len(DD)
def geom(a,b,S):
    a=fmpq(a);b=fmpq(b);h=(b-a)/(2*S); m=math.lcm(int(a.q),int(h.q)); return int((a*m).p),int((h*m).p),m
def rates(A,H,m,s):
    o=[]
    for k in range(s):
        A1=A+H*(2*k+1); sd=shift(A1,H,m,DD); o.append((abs(sd[0])-norm1(sd[1:]),{q:m**(d-len(l))*norm1(shift(A1,H,m,l)) for q,l in NN.items()}))
    return o
def mats(a,b,S):
    A,H,m=geom(a,b,S); R=rates(A,H,m,S); M=[]
    for ld,T in R:
        assert ld>0,(a,b,S,'lead')
        Q=np.zeros((56,56))
        for (i,j),v in T.items(): Q[i,j]=v/ld
        M.append(Q)
    return M,2*H*S/m
def opt(M,n=16,seed=None):
    """weights minimising max_i,pieces (M w)_i/w_i on the first n functions: iteration on the maximum of the pieces"""
    B=np.maximum.reduce([m[:n,:n] for m in M]); 
    best=None
    for eps in (1e-3,1e-5,1e-7,1e-9):
        w=np.ones(n)
        for _ in range(20000): 
            v=B@w+eps*w.max()*0+1e-300; w=np.maximum(v/v.max(),eps)
        L=max((m[:n,:n]@w/w).max() for m in M)
        if best is None or L<best[0]*0.98: best=(L,w)
    return best
if __name__=='__main__':
    tot=0
    for a,b in BR:
        M,l=mats(a,b,S); L,w=opt(M); eig=[max(abs(np.linalg.eigvals(m[:16,:16]))) for m in M]
        wi=[max(m[16+k,:16]@w for m in M)/L for k in range(40)]
        print(f'[{a},{b}] exponent {L*l:.2f} = 2^{L*l/math.log(2):.1f}, spectral bound {max(eig)*l:.2f}, weights',[float('%.2g'%z) for z in w],'integrals (needed) %.1e..%.1e'%(min(wi),max(wi))); tot+=L*l
    print('sum',tot,'2^%.1f'%(tot/math.log(2)))
