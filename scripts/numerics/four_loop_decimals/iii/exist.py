"""Tables, facet rows and completeness certificates for sectors of group III (all labels have values).

usage: exist.py     writes OUT/ExistA.lean .. ExistJ.lean, ExistCt.lean and OUT/Ct/Exist.lean
"""
import sys,itertools,math,re,textwrap,time
sys.dont_write_bytecode=True
import paths
import numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import linprog
SRC=paths.SRC/'Sectors.lean'
def sectors():
    t=open(SRC).read(); t=t[t.index('def prob'):]; t=t[t.index('['):t.index(']⟩\n\ntheorem')+1]
    return eval(re.sub(r'\s+',' ',t).replace('⟨','(').replace('⟩',')'))
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def cert(n,Lp,ex,U):
    e=lambda j,k=1:tuple(k if i==j else 0 for i in range(n))
    u0=[tuple([-1]*n+[Lp])]+[e(i)+(0,) for i in range(n)];V=[tuple([0]*n+[1])]+[e(i,Lp)+(1,) for i in range(n)]
    US=list(u0);steps=[];rest=[u for u in U if u not in u0]
    Z={v:frozenset(k for k,u in enumerate(US) if dot(u,v)==0) for v in V}
    while rest:
        best=min(rest,key=lambda p:(sum(dot(p,v)>0 for v in V)*sum(dot(p,v)<0 for v in V),p));rest.remove(best);p=best;W=[]
        P=[v for v in V if dot(p,v)>0];M=[v for v in V if dot(p,v)<0]
        for a in P:
            for b in M:
                c=Z[a]&Z[b]
                if len(c)<n-1 or any(v!=a and v!=b and c<=Z[v] for v in V):continue
                x,y=dot(p,a),-dot(p,b);w=[y*s+x*t for s,t in zip(a,b)];g=math.gcd(*w);W.append(tuple(t//g for t in w))
        W=sorted(set(W));US.append(p);steps.append((p,W));V=[v for v in V if dot(p,v)>=0]+W
        Z={v:frozenset(k for k,u in enumerate(US) if dot(u,v)==0) for v in V}
    T={tuple(a)+(1,) for a in ex}; assert set(V)<=T,len(set(V)-T); return u0,steps,V
def mul(p,q):
    o={}
    for a,x in p.items():
        for b,y in q.items(): c=tuple(i+j for i,j in zip(a,b)); o[c]=o.get(c,0)+x*y
    return o
def add(p,q,s=1):
    o=dict(p)
    for a,x in q.items(): o[a]=o.get(a,0)+s*x
    return {a:x for a,x in o.items() if x}
def det(n,M):
    o={}
    for s in itertools.permutations(range(n)):
        sg=(-1)**sum(s[i]>s[j] for i in range(n) for j in range(i+1,n)); t=None
        for i in range(n): t=M[i][s[i]] if t is None else mul(t,M[i][s[i]])
        o=add(o,t,sg)
    return o
def data(S):
    N,M,vs=S; L=len(vs[0][2])-1; e=lambda j:tuple(int(i==j) for i in range(N))
    for a,b,u,v in vs[:N]: assert u==v
    ent=lambda i,j:{e(h):vs[h][2][i]*vs[h][2][j] for h in range(N) if vs[h][2][i]*vs[h][2][j]}
    Q=[[ent(i,j) for j in range(L+1)] for i in range(L+1)]
    U=det(L,Q); v=det(L+1,Q); A=add(mul({e(h):vs[h][0] for h in range(N) if vs[h][0]},U),v,-1); B=mul({e(h):vs[h][1] for h in range(N) if vs[h][1]},U)
    Ph={k:(A.get(k,0),B.get(k,0)) for k in sorted(set(A)|set(B))}
    assert all(x>0 for x in U.values()) and all(x>=0 and y>=0 and x+y>0 for x,y in Ph.values())
    ex=sorted(U)+sorted(Ph); P=np.array(ex,float); R=set()
    if N==1: R={(1,-min(ex)[0]),(-1,max(ex)[0])}
    for q in [] if N==1 else np.unique(np.round(ConvexHull(P,qhull_options='Qt Q12').equations,9),axis=0):
        a=-q; n=np.abs(a[:-1]); n=n[n>1e-7].min(); a=a/n
        for k in range(1,13):
            z=a*k
            if np.abs(z-np.round(z)).max()<1e-5: break
        else: raise ValueError(q)
        z=[int(x) for x in np.round(z)]; g=math.gcd(*z); R.add(tuple(x//g for x in z))
    R=sorted(R); assert min(dot(r,x+(1,)) for r in R for x in ex)==0
    u0,st,V=cert(N,L+1,ex,R); UU=R+[u for u in u0 if u not in R]
    # weights w, h >= 1 with sum u w + u_N h >= 1 for all rows
    r=linprog([1]*(N+1),A_ub=-np.array(UU,float),b_ub=[-1]*len(UU),bounds=[(1,None)]*(N+1),method='highs'); assert r.success
    for k in range(1,60):
        w=[math.ceil(x*k-1e-9) for x in r.x]
        if all(dot(u,w)>=1 for u in UU): break
    else: raise Exception('w')
    us=[vs[h][2][:L] for h in range(N)]
    for c in itertools.combinations(range(N),L):
        D=round(np.linalg.det(np.array([us[i] for i in c],float)))
        if D: break
    adj=np.round(np.linalg.inv(np.array([us[i] for i in c],float))*D).astype(int)
    A_=[[int(adj[a][c.index(i)]) if i in c else 0 for i in range(N)] for a in range(L)]
    for a in range(L):
        for b in range(L): assert sum(A_[a][i]*us[i][b] for i in range(N))==(D if a==b else 0)
    return U,Ph,UU,st,w,D,A_
li=lambda l:'['+', '.join(map(str,l))+']'
def wrap(t): return '\n'.join(textwrap.wrap(t,98,initial_indent='',subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Pole
public import QED.FourLoop.SetThree.Num.Sectors

/-!
%s
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

variable {d t : ℝ}
'''
DOC="""# The sectors of the family `f3%s`: every label has a value

For the three sectors in which one of the three photons of the family `f3%s` is massive, the file
contains the two polynomials of the lines, the rows of the cone of their exponents, and a
certificate that the rows are complete. It follows that every label of these sectors has a value for
all dimensions that are not rational and for all positive values of the parameter."""
DOCCT="""# The sectors of the counterterms: every label has a value

The sectors 24 to 30 belong to the products of integrals with one and two loops, with one massive
photon. For each sector the file contains the two polynomials of the lines, the rows of the cone of
their exponents, and a certificate that the rows are complete. It follows that every label of these
sectors has a value for all dimensions that are not rational and for all positive values of the
parameter."""
def family(f,ks,doc):
    S=sectors(); assert len(S)==31; o=[]
    for k in ks:
        t0=time.time(); U,Ph,UU,st,w,D,A=data(S[k])
        print(k,'U',len(U),'F',len(Ph),'rows',len(UU),'steps',len(st),'vectors',sum(len(W) for _,W in st),'w',w,round(time.time()-t0,1),'s',flush=True)
        o.append(f'/-- The polynomials of the sector {k}. -/\n'+wrap(f'def tab{k} : Tab := ⟨'+li(f'({li(e)}, {U[e]})' for e in sorted(U))+', '+li(f'({li(e)}, {a}, {b})' for e,(a,b) in Ph.items())+'⟩'))
        o.append(f'/-- The rows of the sector {k}. -/\n'+wrap(f'def rows{k} : List (List ℤ) := '+li(map(li,UU))))
        o.append(f'/-- The completeness of the rows of the sector {k}. -/\n'+wrap(f'def cone{k} : List (List ℤ × List (List ℤ)) := '+li(f'({li(p)}, {li(map(li,W))})' for p,W in st)))
        o.append(f'''/-- The sector {k} has common rows for all positive values of the parameter. -/
theorem famsOn{k} :
    prob.FamsOn {k} ((tab{k}.polyU ++ tab{k}.polyΦ).map Prod.fst) rows{k} :=
  Prob.famsOn_of_check (τ := tab{k}) (U := rows{k}) (w := {li(w[:-1])})
    (h := {w[-1]}) (C := cone{k}) (D := {D})
    (A := {li(map(li,A))})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every label of the sector {k} has a value. -/
theorem fine{k} (hd : Irr d) (ht : 0 < t) : prob.Fine d t {k} := famsOn{k}.fams.fine hd ht''')
    open(paths.OUT/f'Exist{f if f=="Ct" else f.upper()}.lean','w').write(HEAD%doc+'\n'+'\n\n'.join(o)+'\n\nend QED.FourLoop.SetThree.Num\n')
def secs(name):
    t=open(paths.SRC/'Ct/Sectors.lean').read();t=t[t.index('def '+name):];t=t[t.index('['):t.index(']⟩\n\n')+1]
    return eval(re.sub(r'\s+',' ',t).replace('⟨','(').replace('⟩',')'))
def counterterms():
    o=[]
    for P,X in (('probOne','One'),('probTwo','Two')):
        for k,S in enumerate(secs(P)):
            U,Ph,UU,st,w,D,A=data(S);n=f'{X}{k}';print(P,k,len(U),len(Ph),len(UU),w,D,flush=True)
            o.append(f'/-- The polynomials of the sector {k} of `{P}`. -/\n'+wrap(f'def tab{n} : Tab := ⟨'+li(f'({li(e)}, {U[e]})' for e in sorted(U))+', '+li(f'({li(e)}, {a}, {b})' for e,(a,b) in Ph.items())+'⟩'))
            o.append(f'/-- The rows of the sector {k} of `{P}`. -/\n'+wrap(f'def rows{n} : List (List ℤ) := '+li(map(li,UU))))
            o.append(f'/-- The completeness of these rows. -/\n'+wrap(f'def cone{n} : List (List ℤ × List (List ℤ)) := '+li(f'({li(p)}, {li(map(li,W))})' for p,W in st)))
            o.append(f"""/-- Every label of the sector {k} of `{P}` has a value. -/
theorem fams{n} : {P}.Fams {k} :=
  (Prob.famsOn_of_check (τ := tab{n}) (U := rows{n}) (w := {li(w[:-1])})
    (h := {w[-1]}) (C := cone{n}) (D := {D})
    (A := {li(map(li,A))})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).fams""")
    h=HEAD.replace('public import QED.FourLoop.SetThree.Num.Sectors','public import QED.FourLoop.SetThree.Num.Ct.Sectors').replace('\nvariable {d t : ℝ}\n','')
    (paths.OUT/'Ct').mkdir(exist_ok=True);open(paths.OUT/'Ct/Exist.lean','w').write(h%"""# The factors of the counterterms: every label has a value

For each sector of `probOne` and `probTwo`: the two polynomials of the lines, the rows of the cone
of their exponents, and a certificate that the rows are complete. It follows that every label has a
value for all dimensions that are not rational and for all positive values of the parameter."""+'\n'+'\n\n'.join(o)+'\n\nend QED.FourLoop.SetThree.Num\n')
if __name__=='__main__':
    for i,f in enumerate('abcdghij'):family(f,range(3*i,3*i+3),DOC%(f,f))
    family('Ct',range(24,31),DOCCT)
    counterterms()
