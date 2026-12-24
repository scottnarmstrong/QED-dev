# C letter of f3i, f3j in MOMENTUM space, pointwise in the hard loop momenta (mod p):
# soft expansion of the Lean table + completion (photon 0 soft, line 3 exact), transverse average, p.k=(K-D)/2,
# coefficient of K^-1 D^-2, against the two-loop F2 table (F2aV0p / F2bV0p + completion) at k0=0.
import sys,random; sys.path.insert(0,'../sharp')
import os; os.chdir('../sharp')
from data import setE, merged
from low import tgt
from two_k import SC2a, SC2b
import sympy as sp
from low import d as dS
P=(1<<61)-1; inv=lambda x:pow(x%P,P-2,P); rg=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
fam=sys.argv[1]
F=setE(fam); M=merged(F); Qd=F['quad']; cst=F['const']
two={'i':('F2aV0p',SC2a,{0:1,1:2,2:4,3:5,4:6}),'j':('F2bV0p',SC2b,{0:1,1:2,2:4,3:5,4:8})}[fam]
T2={}
for l,c in tgt(two[0]):
    T2[tuple(l)]=T2.get(tuple(l),0)+sum(v*dS**i for i,v in enumerate(c))
for l,f in two[1].items(): T2[l]=T2.get(l,0)+f
T2={l:sp.Poly(sp.expand(f),dS).all_coeffs()[::-1] for l,f in T2.items() if sp.expand(f)!=0}
ev=lambda c,d:sum(int(sp.Rational(v).p)*inv(int(sp.Rational(v).q))*pow(d,i,P) for i,v in enumerate(c))%P
def run(d,ctrl=None):
    s={(1,1):rg.randrange(P),(2,2):rg.randrange(P),(1,2):rg.randrange(P),(1,3):rg.randrange(P),(2,3):rg.randrange(P),(3,3):1}
    S=lambda a,b:s[(min(a,b),max(a,b))]
    A=[];lam=[]
    for i,Qm in enumerate(Qd):
        A.append((sum(Qm[a][b]*S(a,b) for a in (1,2,3) for b in (1,2,3))+cst[i])%P)
        lam.append(2*(Qm[0][1]*S(1,3)+Qm[0][2]*S(2,3)+Qm[0][3])%P)      # linear part / X after the transverse average
    assert A[0]==0 and A[3]==0 and all(A[i] for i in range(9) if i not in (0,3))
    R=0; Rm1=0
    for l,c in M.items():
        if l[0]!=1 or l[3] not in (2,3): continue
        cv=ev(c,d)
        if ctrl and l==ctrl: cv=(cv+1)%P
        H=cv
        for h in range(9):
            if h in (0,3): continue
            H=H*pow(inv(A[h]) if l[h]>0 else A[h],abs(l[h]),P)%P
        if l[3]==2: R=(R+H)%P
        else:
            Rm1=(Rm1+H)%P; R=(R+H*sum(l[h]*lam[h]*inv(A[h]) for h in range(9) if h not in (0,3))%P*inv(2))%P
    mp_=two[2]; V=0
    for l,c in T2.items():
        t=ev(c,d)
        for j,e in enumerate(l): t=t*pow(inv(A[mp_[j]]) if e>0 else A[mp_[j]],abs(e),P)%P
        V=(V+t)%P
    r=R*inv(V)%P
    return Rm1, (r if r<P//2 else r-P), r
for d in (4,rg.randrange(P),rg.randrange(P)):
    out=[run(d) for _ in range(3)]
    print(fam,'d',d if d<10 else 'random','order -1 coefficient',[o[0] for o in out],'ratio',[o[1] if abs(o[1])<10**6 else 'big' for o in out],flush=True)
ks=[l for l in M if l[0]==1 and l[3]==2]
print(fam,'control: one coefficient +1',[run(rg.randrange(P),ks[0])[1]==run(rg.randrange(P))[1]],flush=True)
