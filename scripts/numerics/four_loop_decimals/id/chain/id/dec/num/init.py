"""Exact start values at s = 0 (init)."""
import sys,store; sys.argv=['x','4','23']; src=open('local0.py').read(); exec(src[:src.index("nv=n*len(ks)")])
from fractions import Fraction as Q; from math import factorial,lcm
nv=n*len(ks)
rw=[l.split() for l in open('@W@/id/ibp3/exactmom.log') if l[0].isdigit()]
u=[]
for m,r in enumerate(rw):
    k=m+1; f0=Q((-1)**m,4**k); R,Z,P2,L2=[f0*Q(x) for x in r[1:5]]; ins=Q(4*(-1)**k*factorial(k+1)**2,factorial(2*k+3))
    q=(R-ins*Q(199,128),Z+ins*Q(3,4),P2+ins*Q(5,16),L2-ins/2); assert q[2]==q[3]==0; u.append(q[:2])
print('pi^2 and pi^2 ln2 parts vanish for all',len(u),'coefficients; u1..u4',[tuple(map(str,x)) for x in u[:4]])
con=[ix(0,k) for k in range(-lo,9)]
M=fl.nmod_mat(nv,len(rows)+len(con),[0]*(nv*(len(rows)+len(con))),p)
allr=rows+[{c:1} for c in con]
for a,r in enumerate(allr):
    for j,c in r.items(): M[j,a]=c%p
def pivots(M):
    R,rk=M.rref(); o=[]; c=0
    for r in range(rk):
        while not int(R[r,c]): c+=1
        o.append(c)
    return o
perm=list(range(len(rows),len(allr)))+list(range(len(rows))); M2=fl.nmod_mat(nv,len(allr),[M[j,a] for j in range(nv) for a in perm],p)
pe=[perm[c] for c in pivots(M2)]; assert all(a in pe for a in range(len(rows),len(allr)))
Mt=fl.nmod_mat(len(pe),nv,[allr[a].get(j,0)%p for a in pe for j in range(nv)],p); pc=pivots(Mt); assert len(pc)==len(pe); print('unknowns',nv,'rank',len(pe),flush=True)
SQ=fl.fmpz_mat(len(pe),len(pe),[allr[a].get(j,0) for a in pe for j in pc])
D=1
for a,b in u[:8]: D=lcm(D,a.denominator,b.denominator)
def rhs(cv):
    o=[]
    for a in pe:
        if a<len(rows): o.append(0)
        else:
            k=con[a-len(rows)]//n-lo; o.append(cv[k] if k>=0 else 0)
    return o
cols=[rhs([0]+[int(x[0]*D) for x in u[:8]]),rhs([0]+[int(x[1]*D) for x in u[:8]])]+[rhs([int(j==k) for j in range(9)]) for k in range(1,9)]
RH=fl.fmpz_mat(len(pe),len(cols),[cols[c][r] for r in range(len(pe)) for c in range(len(cols))])
X=SQ.solve(RH); 
val=lambda i,k,c: (lambda j: Q(int(X[pos[j],c].p),int(X[pos[j],c].q)) if j in pos else Q(0))(ix(i,k)); pos={j:a for a,j in enumerate(pc)}
good=K-9; print('orders trusted up to',good)
for k in range(1,good+1):
    a=val(0,k,0)/D,val(0,k,1)/D
    if k<=12: print('u_%d'%k,'given' if k<=8 else 'TEST',a==u[k-1])
F0={c:{(i,k):str(val(i,k,c)/(D if c<2 else 1)) for i in range(n) for k in range(-lo,good+1)} for c in range(len(cols))}
store.dump((lo,good,F0,[tuple(map(str,x)) for x in u]),open('init.json','w'))
print('lowest order per function',[min([k for k in range(-lo,good+1) if val(i,k,0) or val(i,k,1)],default=None) for i in range(n)])
