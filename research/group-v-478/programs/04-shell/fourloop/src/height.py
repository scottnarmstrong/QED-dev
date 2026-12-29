"""height.py SOLVELOG q c [TARGET..]: SOLVELOG written by solve with FULL=1. Every coefficient is the value of a rational function of d with rational coefficients at h = c q, so it is a rational number; it is reconstructed from its q-adic digits. Prints the sizes (bits of numerator and denominator). A reconstruction counts only if at least 24 bits are to spare."""
import sys, collections
from math import isqrt, gcd
def rat(u,M):
    r0,r1,t0,t1=M,u%M,0,1; B=isqrt(M//2)
    while r1>B: q=r0//r1; r0,r1,t0,t1=r1,r0-q*r1,t1,t0-q*t1
    if t1<0: r1,t1=-r1,-t1
    return r1,t1
def rec(v,r,u,q):
    M=q**r; best=None
    # unbalanced search: smallest product over all steps
    r0,r1,t0,t1=M,u%M,0,1
    while r1:
        b=abs(r1).bit_length()+abs(t1).bit_length()
        if best is None or b<best[0]: best=(b,r1,t1)
        k=r0//r1; r0,r1,t0,t1=r1,r0-k*r1,t1,t0-k*t1
    b,n,d=best
    if d<0: n,d=-n,-d
    if b>M.bit_length()-24: return None
    return n,d
if __name__=='__main__':
    q=int(sys.argv[2]); c=int(sys.argv[3]); want=set(sys.argv[4:]); R=collections.defaultdict(list)
    for l in open(sys.argv[1]):
        t=l.split()
        if t[0]!='x' or (want and t[1] not in want) or t[3]=='999': continue
        v,r=int(t[3]),int(t[4]); x=rec(v,r,int(t[6],16)%q**r,q); R[t[1]].append((int(t[2]),v,r,x))
    for T,L in R.items():
        ok=[(k,v,x) for k,v,r,x in L if x]; D=1
        for k,v,x in ok: D=D*x[1]//gcd(D,x[1])
        s=sorted(x[0].bit_length()+x[1].bit_length() for k,v,x in ok); print('target',T,'coefficients',len(L),'reconstructed',len(ok),'bits num+den: median',s[len(s)//2] if s else None,'largest',s[-1] if s else None,'common denominator bits',D.bit_length())
        if len(want)==1:
            d=4+2*c*q; f=collections.Counter(); y=D
            for a in range(1,13):
                for b in range(-60,61):
                    z=abs(a*d-b)
                    if gcd(a,b)==1 and z>10**4:
                        while y%z==0: y//=z; f['%dd%+d'%(a,-b)]+=1
            print('   factors of the common denominator',dict(f),'rest bits',y.bit_length(),y if y.bit_length()<200 else '')
