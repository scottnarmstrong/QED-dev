from polys_b import *; from afan import *
import sys
# vars a,e,b,f
v=lambda *i:tuple(sorted(tuple(int(j==k) for j in range(4)) for k in i))
a,e,b,f=0,1,2,3; T=v(a,e); Sg=v(b,f); one=(0,0,0,0); T1=tuple(sorted(T+(one,)))
# delta = a e/T ; f+delta = Fd/T ; b+f+delta = Ub/T
Fd=tuple(pa(pm(v(f),T),pm(v(a),v(e)))); Ub=tuple(pa(pm(Sg,T),pm(v(a),v(e))))
eT=(v(e),(T,)); eA=(v(a),()); fS=(v(f),(Sg,))
S1=tuple(sorted(Sg+(one,))); fD=(Fd,(T,Ub))
FAN=Fan(4,[T,Sg,T1,S1,Fd,Ub],[eT,eA,fS,fD])
N=12
def go(name,mu,den,exps,rel,ps):
    r=min(FAN.kap(mu,[(P,-(k(p) if callable(k) else k)) for P,k in den]+list(rel),exps,N) for p in ps); return r
T2b=table2b(); H=defaultdict(dict)
for k,c in T2b.items(): H[k[:2]][k[2:]]=c
D3=ry({(0,1):Rd(1)}); eta=float(sys.argv[1]) if len(sys.argv)>1 else 0; ps=(2-eta,2+eta) if eta else (2,)
P={k:ry(t) for k,t in H.items()}; cD={k:t.get((0,1),Rd(0)) for k,t in H.items()}
Qp={k:{m:c for m in set(P[k])|set(D3) if (c:=P[k].get(m,Rd(0))-cD[k]*D3.get(m,Rd(0)))} for k in P}
Ins=ry(table1(['a0',3,'m',3,'a0'],(1,3)))
res=[]
def delta(n,m,poly,nm):   # w^p e w^n x^m f^2 [Z(f+del)-Z(f)] exp(-e^2 w)
    for (k,l) in poly:
        # e^{1+m} T^{-p-n-m} * f^2 * del/(b+f+del)= a e/Ub ; Y=Fd/Ub
        for tag,Yp,extra in (('A',l,0),('B',l-1,0),('C',l+1,1)):
            if tag=='B' and l==0: continue
            r=go('',(1,2+m,0,2),[(T,lambda p:p+n+m),(Ub,1),(S1,Yp/2),(Sg,lambda p:p+k-extra)],[eT,fS],[],ps); res.append((r,nm,(n,m),(k,l),tag))
for (n,m) in P:
    if n==0:
        if cD[n,m]: delta(0,m,D3,'D0')
        for (k,l) in Qp[n,m]:   # r=T/Ub, y=Fd/Ub ; r^p w^p = Ub^-p ; exponent Fd^2/(T Ub)
            res.append((go('',(0,1+m,0,2),[(Ub,lambda p:p+k+l),(T,m)],[eT,fS,fD],[(Fd,1)]*l+[(T,1)]*k,ps),'Q0',(n,m),(k,l),''))
    else:
        delta(1,m,P[n,m],'P1')
        for (k,l) in Qp[n,m]:
            for ex in (eT,eA): res.append((go('',(0,1+m,0,2+l),[(T,lambda p:p+n+m-1),(T1,1),(Sg,lambda p:p+k+l)],[ex,fS],[],ps),'Q1',(n,m),(k,l),''))
for (k,l) in Ins:
    for m in (1,2,3): res.append((go('',(0,1+m,0,2+l),[(T,lambda p:p+m),(Sg,lambda p:p+k+l)],[eT,fS],[],ps),'rho',m,(k,l),''))
    for m in (0,1):
        for ex in (eT,eA): res.append((go('',(0,1+m,0,2+l),[(T,lambda p:p+m),(T1,1),(Sg,lambda p:p+k+l)],[ex,fS],[],ps),'fw',m,(k,l),''))
# j1 x F
for l in (1,2):
    F_=lambda p:(Sg,p+l)
    for m in (1,2): res.append((go('',(0,1+m,0,1+l),[(T,lambda p:p+m),(Sg,lambda p:p+l)],[eT,fS],[],ps),'jF',m,l,''))
    for ex in (eT,eA): res.append((go('',(0,1,0,1+l),[(T,lambda p:p),(T1,1),(Sg,lambda p:p+l)],[ex,fS],[],ps),'jF',0,l,''))
res.sort(key=lambda z:z[0]); print(len(res),'terms; min margins'); 
for z in res[:40]: print(z)
print('Q1,P1 constraint: nonpositive',sum(z[0][0]<=1e-9 for z in res))
