"""Writes NumPanelK.lean, NumPanelKSol.lean, NumPanelKSolA.lean for K = 1..5.  Usage: write_regular_panel.py K PRECISION OUTDIR."""
import sys
from panel_rates import *
from lean_text import trim
k,p,outd=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; SS=2; H=1; alone=False
data=pickle.load(open('solutions.pkl','rb')); assert p<=data['p']-20; SC=data['p']+data['GU']; assert SC>p+40; rn=lambda v:(v+(1<<(SC-p-1)))>>(SC-p)
m=2**(k+2)*SS; A=m-m//2**k; w=pickle.load(open('panel_weights.pkl','rb'))[k-1]
def hexs(X,ind=4,bits=352):
    if X<1<<320: return hex(X)
    o=[]
    while X: o.append(hex(X&((1<<bits)-1))); X>>=bits
    return '(join %d [\n%s])'%(bits,',\n'.join(' '*ind+q for q in o))
def code(l,b,cut=True):
    l=trim(l) if cut else list(l)
    if not l: return 'nil'
    h=1<<(b-1); assert all(-h<=x<h for x in l); return '⟨%d, %s⟩'%(len(l),hexs(sum((x+h)<<(b*i) for i,x in enumerate(l))))
g,D,N=codes(A+H*SS,H*SS,m); T=[{} for _ in range(20)]
for (i,j),c in N.items(): T[i][j]=c
n=int(p/1.585)+1; P=[trim([rn(v) for v in c[:n]]) for c in data['panels'][k]['P']]
a=max(max(map(abs,c)) for c in P).bit_length()+1; b=max(max(map(abs,c)) for c in [D]+list(N.values())).bit_length()+1
es=[];nl=0
for i in range(20):
    r=trim(residual(D,T[i],P,i)); es.append(max(1,max(map(abs,r),default=1).bit_length())); nl=max(nl,len(r))
size=max(sum(len(c) for c in r.values()) for r in T); need=len(D)*2**b*max(map(len,P))*2**a+size*2**b*2**a+2**a+2**(max(es)+1); wd=need.bit_length()
ra=rates(A,H,m,SS); dl=min(l for l,_ in ra); L=rate(w,ra); y=1000; x=int(L*y)+1
while any(y*sum(v*w[j] for (i_,j),v in T_.items() if i_==i)>x*w[i]*ld for ld,T_ in ra for i in range(20)): x+=1
# d = dn/dd : 2^e_i * n*g*dd <= w_i * dn * 2^p*H*s*delta
dd=2**(p+10); dn=max(-(-(2**es[i]*nl*g*dd)//(w[i]*2**p*H*SS*dl)) for i in range(20))
Dl=d
ns=f'Panel{k}'; o=[]
hd=f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ResidualRate
%s
/-!
# Group I(c), decimals: the panel [{sp_a}, {sp_b}]

The approximate solution of the second system on this panel and the finite tests of its residual,
of the coefficients and of the growth constant. The numbers are written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.DressedLoop.Num.{ns}
''' if False else None
from fractions import Fraction as Fr
fa,fb=Fr(A,m),Fr(A+2*H*SS,m); lists=''
def ll(L,ind):
    import textwrap; s=str(L).replace('], [','],~['); return '\n'.join(textwrap.wrap(str(L),96,initial_indent=' '*ind,subsequent_indent=' '*ind))
CO20=range(20); NL=[[N1.get((i,j),[]) for j in CO20] if i<17 else [] for i in CO20]
if alone: lists=f'''
/-- The common denominator of the second form. -/
def secondDen : List ℤ :=
{ll(trim(G1[0]),2)}

/-- The numerators of the second form. -/
def secondNum : List (List (List ℤ)) :=
{ll(NL,2)}
'''
def head(imp,title,text): return f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

{imp}
/-!
# {title}

{text}
-/

@[expose] public section

'''
end=f'''
end QED.FourLoop.DressedLoop.Num.{ns}

end
'''
op=lambda s:'open QED.Quadrature.Residual'+s+f'\n\nnamespace QED.FourLoop.DressedLoop.Num.{ns}\n'
def part(first,lst,imp):
    v=head(imp,f'Group I(c), decimals: approximate solution on `[{fa}, {fb}]`, '+('first' if first else 'second')+' part',f'''The functions of the second system in the order of `Path.secondVals`, as polynomials of degree at
most {n-1} in `X`, where `x = ({A+H*SS} + {H*SS} X) / {m}`, in units of `2 ^ (-{p})`. The numbers
are written by a script.''')+op('')
    for i in lst: v+=f'\n/-- The function of index {i}. -/\ndef sol{i} : Code :=\n  {code(P[i],a)}\n'
    return v
u0=part(True,range(9),'public import QED.Quadrature.ResidualCheck\n')+end
u=part(False,range(9,20),f'public import QED.FourLoop.SetOneC.NumPanel{k}SolA\n')+f'\n/-- The approximate solution. -/\ndef sol : List Code :=\n  [{", ".join("sol%d"%i for i in range(10))},\n    {", ".join("sol%d"%i for i in range(10,20))}]\n'+end
imp=f'public import QED.FourLoop.SetOneC.NumPanel{k}Sol\npublic import QED.Quadrature.ResidualJoin\npublic import QED.FourLoop.SetOneC.NumPathData\n'
t=head(imp,f'Group I(c), decimals: the tests on `[{fa}, {fb}]`','''The equations of the second system on this panel and the finite tests of the residual, of the
coefficients of the system and of the growth constant. The numbers are written by a script.''')+op('')+f'''
/-- The denominator on the panel. -/
def den : Code :=
  {code(D,b,False)}
'''
for i in range(20): t+=f'\n/-- The equation of index {i}. -/\ndef eqn{i} : Row :=\n  ⟨{es[i]}, nil, ['+(',\n    '.join(code(T[i].get(j,[]),b,False) for j in range(20)).replace('nil,\n    nil','nil, nil').replace('nil,\n    nil','nil, nil') if i<17 else '')+']⟩\n'
t+=f'\n/-- The equations. -/\ndef eqs : List Row :=\n  [{", ".join("eqn%d"%i for i in range(10))},\n    {", ".join("eqn%d"%i for i in range(10,20))}]\n'
import textwrap
t+=f'''
/-- The weights of the functions. -/
def wt : List ℕ :=
{chr(10).join(textwrap.wrap(str(w),94,initial_indent='  ',subsequent_indent='    '))}

/-- The denominator of the system with the common length of all lists. -/
def denom : List ℤ := Path.secondDen ++ List.replicate {len(d)-len(trim(d))} 0

theorem side_test : (Nat.ble 1 {m} && Nat.ble 1 {y} &&
    Nat.ble 1 {dl} && Nat.ble 1 {SS} &&
    Nat.ble 1 {g} &&
    Nat.ble 1 (2 ^ {p+10}) && decide ((0 : ℤ) < {H}) &&
    Nat.beq sol.length wt.length && noInh eqs) = true := by decide +kernel

theorem residual_test : rows {b} {a} {wd} 0 {nl} den sol sol eqs = true := by decide +kernel

theorem match_test : matchAll {b} {g} ({A} + {H} * ({SS} : ℕ)) ({H} * ({SS} : ℕ)) {m}
    den eqs denom Path.secondNum = true := by decide +kernel

theorem rate_test : rateAll {A} {H} {m}
    {dl} {x} {y}
    wt denom Path.secondNum {SS} = true := by decide +kernel

theorem size_test : errAll ({nl} * ({g} * 2 ^ {p+10}))
    ({dn} * (2 ^ {p} * ((1 : ℤ).toNat * {SS} *
      {dl}))) eqs wt = true := by
  decide +kernel
'''+end
open(f'{outd}/NumPanel{k}Sol.lean','w').write(u); open(f'{outd}/NumPanel{k}SolA.lean','w').write(u0)
open(f'{outd}/NumPanel{k}.lean','w').write(t)
print(f'panel {k} [{fa},{fb}] p {p} a {a} b {b} wd {wd} terms {n} m {m} A {A} rate {x}/{y} exponent {float(Fr(x,y)*(fb-fa)):.3f} d=2^{math.log2(dn)-(p+10):.1f} lines',t.count('\n'),u.count('\n'),u0.count('\n'),'bytes',len(t.encode()),len(u.encode()),'long',max(len(l) for l in (t+u+u0).split('\n')))

pickle.dump(dict(P=P,a=a,w=w),open(f'{outd}/panel{k}.pkl','wb'))
