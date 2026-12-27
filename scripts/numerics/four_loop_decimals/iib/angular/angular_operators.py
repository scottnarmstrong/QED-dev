"""The total-derivative operators for the angular averages."""
import sys; sys.dont_write_bytecode=True
from flint import fmpq_mpoly_ctx, Ordering, fmpq
ab=fmpq_mpoly_ctx.get(('A','B','C','s','t'),Ordering.lex); A,B,C,s,t=ab.gens()
X=A-s;Y=B-t;c=C-A-B
# coefficient triples (coef of f_X, f_Y, f_c, f)
z=ab.constant(0)
OPS={'R1':(2*c+X*Y,z,-(Y*c-2*t*X),z),'R2':(4*s+X*X,z,-(2*s*Y-X*c),3*X),'R3':(2*s*Y-X*c,z,4*s*t-c*c,-3*c),
     "R1'":(z,2*c+X*Y,-(X*c-2*s*Y),z),"R2'":(z,4*t+Y*Y,-(2*t*X-Y*c),3*Y),"R3'":(z,2*t*X-Y*c,4*s*t-c*c,-3*c)}
def rel(op,i,j,k):
    """R[A^-i B^-j C^-k] as {(i,j,k): poly in s,t}"""
    fX,fY,fc,f0=OPS[op]
    # f_A=-i f/A, f_B=-j f/B, f_C=-k f/C ; f_X=f_A+f_C, f_Y=f_B+f_C, f_c=f_C
    pA=fX*(-i); pB=fY*(-j); pC=(fX+fY+fc)*(-k); o={}
    for P,(di,dj,dk) in ((pA,(1,0,0)),(pB,(0,1,0)),(pC,(0,0,1)),(f0,(0,0,0))):
        for e,co in P.terms():
            e=tuple(map(int,e)); n=(i+di-e[0],j+dj-e[1],k+dk-e[2]); q=o.setdefault(n,{}); st=(e[3],e[4]); q[st]=q.get(st,0)+co
    return {n:{e:v for e,v in q.items() if v!=0} for n,q in o.items() if any(v!=0 for v in q.values())}
if __name__=='__main__':
    # numerical test: average over S^3 x S^3 for random f by Monte-Carlo-free quadrature: k1=(sqrt s) angles th1, k2: th2, phi (relative azimuth)
    import numpy as np
    x,w=np.polynomial.legendre.leggauss(60); 
    th=(x+1)*np.pi/2; wt=w*np.pi/2
    S_,T_=1.3,0.7
    a1,a2,ph=np.meshgrid(th,th,th,indexing='ij'); W=np.einsum('i,j,k->ijk',wt*np.sin(th)**2,wt*np.sin(th)**2,wt*np.sin(th))
    W=W/W.sum(); x1=np.sqrt(S_)*np.cos(a1); y1=np.sqrt(T_)*np.cos(a2)
    k1k2=np.sqrt(S_*T_)*(np.cos(a1)*np.cos(a2)+np.sin(a1)*np.sin(a2)*np.cos(ph))
    An=S_+2j*x1;Bn=T_+2j*y1;Cn=S_+T_+2*k1k2+2j*(x1+y1)
    av=lambda i,j,k: (W*An**(-i*1.0)*Bn**(-j*1.0)*Cn**(-k*1.0)).sum()
    for op in OPS:
        for n in ((1,0,0),(1,1,1),(2,1,0),(1,1,2),(0,-1,1)):
            r=rel(op,*n); terms=[sum(float(int(v.p)/int(v.q))*S_**e[0]*T_**e[1] for e,v in q.items())*av(*m) for m,q in r.items()]
            print(op,n,abs(sum(terms)),max(map(abs,terms),default=0))
