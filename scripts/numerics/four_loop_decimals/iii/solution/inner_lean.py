"""Lean data for the rows at T = 1 and T = 16 (QED/Quadrature/EndRowSingle.lean) from cert_one.pkl, cert_sixteen.pkl (inner_rows.py).
usage: inner_lean.py end"""
from inner_rows import *
from place import STORE,output
from leanfmt import *
import os
end=sys.argv[1]; B=pickle.load(open(STORE+f'cert_{end}.pkl','rb'))
n,h,E,mu,S,w=B['n'],B['h'],B['E'],B['mu'],B['S'],B['w']; Nm={'one':'AtOne','sixteen':'AtSixteen'}[end]; out=output('EndRows/'+Nm+'/Data.lean')[:-10]; mod='QED.FourLoop.SetThree.Num.EndRows.'+Nm; where={'one':'T = 1','sixteen':'T = 16'}[end]
nrm=lambda l: sum(map(abs,l)); col=[[] for _ in range(n)]
for i,(d,e) in enumerate(B['rows']):
    for l,x in sorted(e.items()): col[l].append((i,x))
cols=[{i:lmul(B['cof'][i],x) for i,x in c} for c in col]; csz=[sum(nrm(B['cof'][i])*nrm(x) for i,x in c) for c in col]
os.makedirs(out,exist_ok=True); tot=0
def write(fn,s):
    global tot
    open(os.path.join(out,fn),'w').write(s); tot+=len(s); print('  ',fn,len(s))
s=HD%('public import QED.Quadrature.EndRowSingle',f'The system at `{where}`','\nThe matrix of the functions `1, ..., 49` near the singular point, for the variable `x` in `(0, 1]`.\n',Nm)
s+=parts('den','List (List ℤ)',[d for d,_ in B['rows']],'The denominators of the rows of the matrix.')+parts('cof','List (List ℤ)',B['cof'],'The factors for the common denominator.')+parts('col','List (List (ℕ × List ℤ))',col,'The columns of the matrix.')
s+='/-- The weights. -/\n'+split('def wt : List ℕ',fmt(w))
s+=f'/-- The system. There are no chains; the rows are given separately. -/\ndef cert : Cert where\n  n := {n}\n  J := 1\n  h := 0\n  kk := 0\n  κ := {B["kappa"]}\n  den := den\n  cof := cof\n  E := {fmt(E)}\n  v := {B["v"]}\n  col := col\n  wt := wt\n  σ := {WS}\n  f := []\n  a := 1\n  L := 0\n  wd := 1\n  Λ := 1\n  μE := {B["kappa"]+1}\n  numE := 0\n  eE := 0\n  chains := []\n\n'
nm=['rowA','rowB'] if end=='one' else ['row']; th=''
for name,(Dl,Q) in zip(nm,B['q']):
    st=[stair(q) for q in Q]; a=max(x[0] for y in st for x in y); L=max(sum(x[1] for x in y) for y in st); es=[]; top=0; r_=Dl.bit_length()
    for l in range(n):
        r=[0]*(L+60)
        for i,x in enumerate(Q[l]):
            for j,y in enumerate(E): r[i+j]+=(2*i-h)*x*y
        for i,p in cols[l].items():
            for i_,x in enumerate(p):
                if x:
                    for j_,y in enumerate(Q[i]): r[i_+j_]+=2*x*y
        assert not any(r[:mu]); 
        while r and r[-1]==0: r.pop()
        top=max(top,len(r)); es.append(max(map(abs,r),default=0).bit_length())
    num=max(top-mu,0); wd=max(((nrm(E)*(2*L+h)+2*csz[l])*2**a+2**(es[l]+1)).bit_length() for l in range(n))+1
    beta=math.floor(math.log2(Fraction(2**r_*B['v']*2**WS,num*sum(2**e*y for e,y in zip(es,w))))-.001)
    s2='['+', '.join(map(fst,st))+']'
    s+=f'/-- The coefficients of the row. -/\n'+split(f'def {name}Q : List QED.Quadrature.ComplexPanel.Stair',s2)
    s+=f'/-- The row, divided by `2 ^ {r_}`. -/\ndef {name} : Single where\n  h := {h}\n  a := {a}\n  L := {L}\n  wd := {wd}\n  Δ := 2 ^ {r_}\n  μ := {mu}\n  num := {num}\n  e := {fmt(es)}\n  q := {name}Q\n\n'
    th+=f'/-- **The test of the row**, with the error `2 ^ (-{beta})`. -/\ntheorem {name}_test : cert.singleTest {name} {beta} = true := by decide +kernel\n\n'; print(name,'r',r_,'a',a,'L',L,'wd',wd,'num',num,'beta',beta)
    # a changed number is rejected
    if end=='one':
        nu=[[sum(D['am'][i+1][j+1] or [0]) if AE[i+1][1] else 0 for j in range(n)] for i in range(n)]; q0=[(q+[0])[0] for q in Q]; js=[i for i in range(n) if any(nu[i])]; ok=False
        for x in range(len(js)):
            for y in range(x+1,len(js)):
                u,v=nu[js[x]],nu[js[y]]; pv=[(k,l) for k in range(n) for l in range(k+1,n) if u[k]*v[l]-u[l]*v[k]]
                if not pv or ok: continue
                k,l=pv[0]; d=u[k]*v[l]-u[l]*v[k]; g1=Fraction(q0[k]*v[l]-q0[l]*v[k],d); g2=Fraction(u[k]*q0[l]-u[l]*q0[k],d); m=math.lcm(g1.denominator,g2.denominator)
                assert all(m*q0[t]==m*g1*u[t]+m*g2*v[t] for t in range(n)); ok=True
                th+=f'/-- The row at `x = 0` is a combination of two rows of the residue. -/\ntheorem {name}_zero : ∀ i : Fin 49,\n    {m} * QED.Quadrature.ComplexPanel.stairVal 0 ({name}Q.getD i []) =\n      {int(m*g1)} *\n        Final.numer 1 {js[x]} i +\n      {int(m*g2)} *\n        Final.numer 1 {js[y]} i := by decide +kernel\n\n'
        assert ok
s+=f'end QED.FourLoop.SetThree.Num.{Nm}\nend\n'; write('Data.lean',s)
P,R=SUB[end][:2]
t=HD%(f'public import {mod}.Data\npublic import QED.FourLoop.SetThree.Num.EndRows.System'+('\npublic import QED.FourLoop.SetThree.Num.CentreData' if end=='one' else ''),f'The tests for the rows at `{where}`','\nAll tests are proved by evaluation in the kernel.\n',Nm)
t+=f'''theorem side : cert.sideTest {S} = true := by decide +kernel

theorem rows : ∀ i < cert.n, cert.rowTest {S} i = true := by decide +kernel

/-- The tests of the system hold. -/
theorem passed : cert.Passed {S} where
  side := side
  rows := rows
  chain c hc := absurd hc (Nat.not_lt_zero c)
  expand := by decide +kernel
  pow := by decide +kernel

/-- The matrix belongs to the limit system. -/
theorem link : cert.linkAll {fmt(P)} {fmt(R)} EndRows.innerSys = true := by decide +kernel

{th}end QED.FourLoop.SetThree.Num.{Nm}
end
'''
write('Tests.lean',t); print('MB',tot/1e6)
