# exact (Q(d)) version of cmom.py: Laurent polynomials in the five two-loop denominators
import sys; sys.path.insert(0,'../sharp')
import os; os.chdir('../sharp')
from data import setE, merged
from low import tgt
from two_k import SC2a, SC2b
import sympy as sp
from low import d
fam=sys.argv[1]
F=setE(fam); M=merged(F); Qd=F['quad']; cst=F['const']
name,SC,mp_=({'i':('F2aV0p',SC2a,{0:1,1:2,2:4,3:5,4:6}),'j':('F2bV0p',SC2b,{0:1,1:2,2:4,3:5,4:8})})[fam]
q2,c2,_=__import__('data').family(__import__('data').R+f"ThreeLoopE/SetECertF{'2a' if fam=='i' else '2b'}Family.lean",'f2a' if fam=='i' else 'f2b')
# invariants in terms of two-loop denominators: solve linear system  D'_j = sum Q s + c
s11,s22,s12,s1p,s2p=sp.symbols('s11 s22 s12 s1p s2p'); Dp=sp.symbols('E0:5')
inv2={(0,0):s11,(1,1):s22,(0,1):s12,(0,2):s1p,(1,2):s2p,(2,2):1}
S2=lambda a,b:inv2[(min(a,b),max(a,b))]
eqs=[sp.Eq(Dp[j],sum(q2[j][a][b]*S2(a,b) for a in range(3) for b in range(3))+c2[j]) for j in range(5)]
sol=sp.solve(eqs,[s11,s22,s12,s1p,s2p],dict=True)[0]
inv3=lambda a,b:{(1,1):s11,(2,2):s22,(1,2):s12,(1,3):s1p,(2,3):s2p,(3,3):1}[(min(a,b),max(a,b))]
A=[];lam=[]
for i,Qm in enumerate(Qd):
    A.append(sp.expand((sum(Qm[a][b]*inv3(a,b) for a in (1,2,3) for b in (1,2,3))+cst[i]).subs(sol)))
    lam.append(sp.expand((2*(Qm[0][1]*s1p+Qm[0][2]*s2p+Qm[0][3])).subs(sol)))
print('hard lines at k0=0 in two-loop denominators',A); print('linear parts',lam)
cf=lambda c:sum(v*d**i for i,v in enumerate(c))
Rm1=0; R=0
for l,c in M.items():
    if l[0]!=1 or l[3] not in (2,3): continue
    H=cf(c)
    for h in range(9):
        if h in (0,3): continue
        H=H*A[h]**(-l[h])
    if l[3]==2: R+=H
    else: Rm1+=H; R+=H*sum(l[h]*lam[h]/A[h] for h in range(9) if h not in (0,3))/2
T2=0
for l,c in tgt(name): T2+=cf(c)*sp.prod([Dp[j]**(-e) for j,e in enumerate(l)])
for l,f in SC.items(): T2+=f*sp.prod([Dp[j]**(-e) for j,e in enumerate(l)])
def lp(x):
    x=sp.expand(x); out={}
    for t in sp.Add.make_args(x):
        c,m=t.as_independent(*Dp)
        pw=m.as_powers_dict(); e=tuple(int(pw.get(v,0)) for v in Dp); out[e]=sp.expand(out.get(e,0)+c)
    return {k:sp.factor(v) for k,v in out.items() if sp.expand(v)!=0}
print('order -1 coefficient, exact:',lp(Rm1))
LR=lp(R); LT=lp(T2); print('labels: soft-leading',len(LR),'two-loop table',len(LT))
top=[e for e in LT if all(x>0 for x in e[:4])]
print('ratios on labels with the 4 propagators positive:',{e:sp.factor(LR.get(e,0)/LT[e]) for e in top})
import pickle; pickle.dump((LR,LT),open('lp_%s.pkl'%fam,'wb'))
