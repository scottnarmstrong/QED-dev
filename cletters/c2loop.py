# reduced graph of the letters AC, BC of f3i: two-loop F2 table of f2b with photon 0 soft (line 2 exact), hard coefficient of K^-1 D^-2,
# against 4 x (one-loop F2 table F1aV0p + completion), at FIXED photon parameter (massive photon mu, own one-loop IBP over Q(d,mu)).
import sys,os,itertools; sys.path.insert(0,'../sharp'); os.chdir(sys.path[0])
from data import family,R
from low import tgt, d as dS
from dens import SC1p
from two_k import SC2b
import sympy as sp
from fractions import Fraction as Fr
from math import comb
q2,c2,_=family(R+'ThreeLoopE/SetECertF2bFamily.lean','f2b')
E0,E1,mu=sp.symbols('E0 E1 mu')
# invariants: s11=k1^2=E0, s1p=k1.p=(E0-E1)/2
inv=lambda a,b:{(1,1):E0,(1,2):(E0-E1)/2,(2,2):1}[(min(a,b),max(a,b))]
A=[];lam=[]
for i,Qm in enumerate(q2):
    A.append(sp.expand(sum(Qm[a][b]*inv(a,b) for a in (1,2) for b in (1,2))+c2[i])); lam.append(sp.expand(2*(Qm[0][1]*inv(1,2)+Qm[0][2])))
print('hard lines at k0=0',A,'linear parts',lam)
T={}
for l,c in tgt('F2bV0p'): T[tuple(l)]=T.get(tuple(l),0)+sum(v*dS**i for i,v in enumerate(c))
for l,f in SC2b.items(): T[l]=T.get(l,0)+f
h=0; m1=0
for l,c in T.items():
    if l[0]!=1 or l[2] not in (2,3): continue
    H=c
    for j in (1,3,4): H=H*A[j]**(-l[j])
    if l[2]==2: h+=H
    else: m1+=H; h+=H*sum(l[j]*lam[j]/A[j] for j in (1,3,4))/2
print('order -1 coefficient',sp.simplify(m1))
T1=sum(sum(v*dS**i for i,v in enumerate(c))*E0**(-l[0])*E1**(-l[1]) for l,c in tgt('F1aV0p'))+sum(f*E0**(-l[0])*E1**(-l[1]) for l,f in SC1p.items())
def lp(x):
    out={}
    for t in sp.Add.make_args(sp.expand(x)):
        c,m=t.as_independent(E0,E1); pw=m.as_powers_dict(); e=(-int(pw.get(E0,0)),-int(pw.get(E1,0))); out[e]=sp.expand(out.get(e,0)+c)
    return {k:v for k,v in out.items() if v!=0}
LH=lp(h); L1=lp(T1); print('pointwise: soft-leading',{k:sp.factor(v) for k,v in LH.items()}); print('pointwise: one-loop table',{k:sp.factor(v) for k,v in L1.items()})
# massive photon: photon factor K^{-l} -> K^{1-l}/(K-mu) = (A+mu)^{1-l}/A, A=K-mu
def massive(L):
    o={}
    for (n0,n1),c in L.items():
        m=1-n0
        for r in range(m+1): o[(1-r,n1)]=sp.expand(o.get((1-r,n1),0)+c*comb(m,r)*mu**(m-r))
    return o
# own one-loop IBP: lines A1=k^2-mu, A2=(k-p)^2-1; k^2=A1+mu, k.p=(A1+mu-A2)/2, p^2=1
def ibp(n):
    n1,n2=n; eqs=[]
    # v=k: d I - n1 <2k.k/A1> - n2 <2k.(k-p)/A2>
    #   2k.k = 2A1+2mu ; 2k.(k-p) = 2k^2-2kp = A1+mu+A2
    e={}
    def add(m,c): e[m]=sp.expand(e.get(m,0)+c)
    add((n1,n2),dS); add((n1,n2),-2*n1); add((n1+1,n2),-2*n1*mu)
    add((n1-1,n2+1),-n2); add((n1,n2+1),-n2*mu); add((n1,n2),-n2)
    eqs.append(e); e={}
    # v=p: - n1 <2p.k/A1> - n2 <2p.(k-p)/A2> ; 2p.k=A1+mu-A2 ; 2p.(k-p)=A1+mu-A2-2
    add((n1,n2),-n1); add((n1+1,n2),-n1*mu); add((n1+1,n2-1),n1)
    add((n1-1,n2+1),-n2); add((n1,n2+1),-n2*(mu-2)); add((n1,n2),n2)
    eqs.append(e); return eqs
zero=lambda m:m[0]<=0 and m[1]<=0
EQ=[]
for n1 in range(-3,4):
    for n2 in range(-3,5):
        for e in ibp((n1,n2)):
            e={k:v for k,v in e.items() if v!=0 and not zero(k)}
            if e: EQ.append(e)
key=lambda m:(int(m[0]>0)+int(m[1]>0),abs(m[0])+abs(m[1]),m)
rules={}
for e in EQ:
    e=dict(e)
    while True:
        hit=[k for k in e if k in rules]
        if not hit: break
        k=max(hit,key=key); c=e.pop(k)
        for k2,c2_ in rules[k].items(): e[k2]=sp.cancel(e.get(k2,0)+c*c2_)
        e={k:v for k,v in e.items() if v!=0}
    if not e: continue
    p=max(e,key=key); s=-1/e.pop(p); rules[p]={k:sp.cancel(s*v) for k,v in e.items()}
def red(L,memo={}):
    o={}
    def r(k):
        if k in memo: return memo[k]
        if k not in rules: memo[k]={k:1}; return memo[k]
        out={}
        for k2,c in rules[k].items():
            for k3,c3 in r(k2).items(): out[k3]=sp.cancel(out.get(k3,0)+c*c3)
        memo[k]=out; return out
    for k,c in L.items():
        if zero(k): continue
        for m,cm in r(k).items(): o[m]=sp.cancel(o.get(m,0)+c*cm)
    return {m:sp.factor(v) for m,v in o.items() if v!=0}
a=red(massive(LH)); b=red(massive(L1))
print('masters',sorted(set(a)|set(b)))
for m in sorted(set(a)|set(b)): print(' ',m,'ratio',sp.factor(a.get(m,0)/b[m]) if m in b else 'only soft side')
print('lambda 4, difference zero in Q(d,mu):',all(sp.cancel(a.get(m,0)-4*b.get(m,0))==0 for m in set(a)|set(b)))
k0=sorted(LH)[0]; LH2=dict(LH); LH2[k0]=LH2[k0]+1; a2=red(massive(LH2),{})
print('control (+1 on one coefficient) zero:',all(sp.cancel(a2.get(m,0)-4*b.get(m,0))==0 for m in set(a2)|set(b)))
