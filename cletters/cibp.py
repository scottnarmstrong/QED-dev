# DR-integrated form of the C value of f3i: hard coefficient of the soft-leading term (lp_i.pkl, from cmomx.py) against the
# two-loop F2 table F2aV0p+completion, both reduced to masters with my own IBP of drsplit/ctsym.py (Q(d), exact).
import sys,time,pickle; sys.argv=[sys.argv[0]]
sys.path.insert(0,'../drsplit')
import ctsym as C
FAM=sys.argv_fam if hasattr(sys,'argv_fam') else None
import sympy as sp
from sympy import Rational
LR,LT=pickle.load(open('lp_i.pkl','rb'))
perm=[0,1,2,4,3]          # E_j -> A_{perm[j]}
def ton(e):
    n=[0]*5
    for j,x in enumerate(e): n[perm[j]]=-x
    return tuple(n)
dS=sp.Symbol('d')
def tok(f):
    num,den=sp.fraction(sp.factor(f)); P=sp.Poly(sp.expand(num),dS); Q=sp.Poly(sp.expand(den),dS)
    g=lambda p:sum((C.K(int(Rational(c).p))/C.K(int(Rational(c).q))*C.D**m for (m,),c in p.terms()),C.K(0))
    return g(P)/g(Q)
A={ton(e):tok(v) for e,v in LR.items()}; B={ton(e):tok(v) for e,v in LT.items()}
t0=time.time()
targets={t for t in set(A)|set(B) if C.sec(t) not in C.ZS}
print('targets',len(targets),'dropped (zero sectors)',len(set(A)|set(B))-len(targets),flush=True)
S=C.seeds(targets,1,1); eqs=[]
for s in S:
    for q in C.raw(s): eqs.append((len(eqs),q))
print('seeds',len(S),'equations',len(eqs),flush=True)
R,use=C.solve(eqs,C.Mod,True)
need=set();st=[t for t in targets if t in R];seen=set()
while st:
    k=st.pop()
    if k in seen: continue
    seen.add(k)
    for u in use[k]:
        if isinstance(u,tuple): st.append(u[1])
        else: need.add(u)
    st+=[k2 for k2 in R[k] if k2 in R]
mm=C.resolver(R,C.Mod); print('needed equations',len(need),'masters mod p',sorted({k for t in targets for k in mm(t)}),round(time.time()-t0,1),flush=True)
RS,_=C.solve([e for e in eqs if e[0] in need],C.Sym,False); rs=C.resolver(RS,C.Sym); print('symbolic done',round(time.time()-t0,1),flush=True)
def red(X):
    o={}
    for t,c in X.items():
        if C.sec(t) in C.ZS: continue
        for m,cm in rs(t).items(): o[m]=o.get(m,C.K(0))+c*cm
    return {m:v for m,v in o.items() if v!=0}
a=red(A); b=red(B)
print('masters soft-leading',sorted(a)); print('masters two-loop',sorted(b))
for m in sorted(set(a)|set(b)): print(m,'ratio',sp.factor((a.get(m,C.K(0))/b[m]).as_expr()) if m in b else 'only soft side')
for lam in (4,-4,8):
    print('lambda',lam,'difference zero in Q(d):',all(a.get(m,C.K(0))-lam*b.get(m,C.K(0))==0 for m in set(a)|set(b)))
print('t',round(time.time()-t0,1))
