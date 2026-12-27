"""Row operations which bring the normal form of both end points into triangular shape.  Writes normal_0.pkl, normal_1.pkl."""
import pickle,sys
from fractions import Fraction as F
from flint import fmpq_mat,fmpq
import numpy as np
D_="";n=54;fq=lambda z:fmpq(F(z).numerator,F(z).denominator);fr=lambda z:F(int(z.p),int(z.q))
def rank(rows,k):return fmpq_mat(len(rows),k,[fq(z) for r in rows for z in r]).rank() if rows else 0
def leftker(M,k):
    R,rk=M.transpose().rref();piv=[next(c for c in range(k) if R[r,c]!=0) for r in range(rk)];o=[]
    for f in [c for c in range(k) if c not in piv]:
        v=[F(0)]*k;v[f]=F(1)
        for r,c in enumerate(piv):v[c]=-fr(R[r,f])
        o.append(v)
    return o
def prim(v):
    from math import lcm,gcd
    l=1
    for z in v:l=lcm(l,z.denominator)
    g=0
    for z in v:g=gcd(g,int(z*l))
    return [z*l/g for z in v]
def jordan(M,k):
    """rows Q with Q M = J Q, J_{a+1... }: chain v, vM, vM^2,... ; order: longest power first in the list so that J is strictly lower triangular"""
    vm=lambda v:[sum((v[a]*M[a][b] for a in range(k) if v[a]),F(0)) for b in range(k)]
    fm=lambda M:fmpq_mat(k,k,[fq(z) for r in M for z in r]);P=[fm([[F(int(i==j)) for j in range(k)] for i in range(k)])]
    while P[-1]!=fmpq_mat(k,k):P.append(P[-1]*fm(M))
    s=len(P)-1;K=[leftker(p,k) for p in P];chains=[]
    for h in range(s,0,-1):                              # chains of length h: complement of ker^{h-1} + (images already used in ker^h)
        have=list(K[h-1])+[c[len(c)-h] for c in chains if len(c)>h]
        cand=sorted(K[h],key=lambda v:(sum(z!=0 for z in v),max(abs(z) for z in v)))
        for v in cand:
            if rank(have+[v],k)==len(have)+1:
                have.append(v);v=prim(v);c=[v]
                for _ in range(h-1):c.append(vm(c[-1]))
                chains.append(c)
    Q=[];J=[[F(0)]*k for _ in range(k)]
    for c in chains:
        b=len(Q);h=len(c)                               # rows stored reversed: vM^{h-1},...,v ; (row a) M = row a-1
        Q+=c[::-1]
        for a in range(1,h):J[b+a][b+a-1]=F(1)
    assert len(Q)==k and rank(Q,k)==k
    return Q,J
def run(at,clear=True):
    d=pickle.load(open(D_+'S_exact_%d.pkl'%at,'rb'));ev=[F(z) for z in d['ev']];L=fmpq_mat(n,n,[fq(z) for z in d['Lam']])
    C=fmpq_mat(n,n)
    for x in sorted(set(ev)):
        I=[i for i in range(n) if ev[i]==x];k=len(I);Q,J=jordan([[fr(L[i,j]) for j in I] for i in I],k)
        for a in range(k):
            for b in range(k):C[I[a],I[b]]=fq(Q[a][b])
    L1=C*L*C.inv();ks=sorted({ev[i]-ev[j] for i in range(n) for j in range(n) if (ev[i]-ev[j]).denominator==1 and ev[i]>ev[j]})
    if clear:
        for k in ks:                                     # remove by 1+X, X of degree k : L -> L + X L_0 - L_0 X + (higher)
            for x in sorted(set(ev)):
                if x+k not in ev:continue
                R=[i for i in range(n) if ev[i]==x+k];S=[j for j in range(n) if ev[j]==x];r,s=len(R),len(S)
                N_=r*s;rows=[]                           # image of the unit X_ab , as a row over the entries (i,j), plus tag
                for a in range(r):
                    for b in range(s):
                        v=[fmpq(0)]*(2*N_)
                        for j in range(s):v[a*s+j]+=L1[S[b],S[j]]
                        for i in range(r):v[i*s+b]-=L1[R[i],R[a]]
                        v[N_+a*s+b]=fmpq(1);rows.append(v)
                T,rk=fmpq_mat(N_,2*N_,[z for v in rows for z in v]).rref();tgt=[L1[i,j] for i in R for j in S];X=[fmpq(0)]*N_
                for q in range(rk):
                    c=next(c for c in range(2*N_) if T[q,c]!=0)
                    if c>=N_:break
                    if tgt[c]!=0:
                        f=tgt[c]
                        for z in range(N_):tgt[z]-=f*T[q,z];X[z]-=f*T[q,N_+z]
                Y=fmpq_mat(n,n,[fmpq(int(i==j)) for i in range(n) for j in range(n)])
                for a in range(r):
                    for b in range(s):Y[R[a],S[b]]=X[a*s+b]
                L1=Y*L1*Y.inv();C=Y*C
    Ci=C.inv();assert L1==C*L*Ci
    ok=all(C[i,j]==0 or ((ev[i]-ev[j]).denominator==1 and ev[i]>=ev[j]) for i in range(n) for j in range(n));P=L1;m=1
    while P!=fmpq_mat(n,n):P=P*L1;m+=1
    order=sorted(range(n),key=lambda i:(ev[i],i));pos={i:a for a,i in enumerate(order)};tri=all(L1[i,j]==0 or pos[j]<pos[i] for i in range(n) for j in range(n))
    return ev,C,Ci,L1,ok,tri,m
if __name__=='__main__':
    for at,lb in ((0,10),(1,6)):
        for cl in (False,True):
            ev,C,Ci,L,ok,tri,m=run(at,cl);b=2.**-lb;f=lambda M:np.array([[abs(int(M[i,j].p)/int(M[i,j].q))*b**float(ev[i]-ev[j]) for j in range(n)] for i in range(n)])
            print('AT',at,'cleared',cl,'| filtered',ok,'strictly triangular',tri,'nilpotency',m,'| entries of L',sum(z!=0 for z in L.entries()),'entries with e_i>e_j',[(i,j,str(ev[i]-ev[j]),str(L[i,j])) for i in range(n) for j in range(n) if L[i,j]!=0 and ev[i]!=ev[j]][:14 if cl else 0],'max in y',f(L).max(),'| C: entries',sum(z!=0 for z in C.entries()),'max in y %.1e, inverse %.1e'%(f(C).max(),f(Ci).max()),'bits',max(max(abs(int(z.p)),int(z.q)).bit_length() for z in C.entries()),flush=True)
        pickle.dump(dict(at=at,ev=[str(z) for z in ev],C=[[str(fr(C[i,j])) for j in range(n)] for i in range(n)],L=[[str(fr(L[i,j])) for j in range(n)] for i in range(n)],nil=m),open(D_+'normal_%d.pkl'%at,'wb'))
