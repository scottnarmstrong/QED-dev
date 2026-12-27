"""Lean files Num/FinalA.lean (final A as lists) and Num/FinalRows.lean (independence of the 50 rows at r modulo p) from the matrix in System/DataB*.lean; also FinalTablesFirst and FinalTables.
usage: final_tables.py [r] [p]"""
import sys,textwrap
from place import OUT,limit_matrix
from rows import rows,lean
from math import lcm
from flint import fmpz_poly
OUT.mkdir(parents=True,exist_ok=True);W=str(OUT)+'/';r=int(sys.argv[1]) if len(sys.argv)>1 else 6;p=int(sys.argv[2]) if len(sys.argv)>2 else 251
D=limit_matrix();n=D['n'];FF=[f[0] for f in D['F']];k=lcm(*D['ak']);e=[max(x[i] for x in D['ae']) for i in range(5)]
sh=fmpz_poly([r,1]);P=lambda l:fmpz_poly([int(c) for c in l])(sh) if l else fmpz_poly([])
def fac(k,e):
    x=fmpz_poly([k])
    for f,a in zip(FF,e):x*=P(f)**a
    return x
co=lambda q:[int(c) for c in q.coeffs()]
E=co(fac(k,e));M={}
for i in range(n):
    f=fac(k//D['ak'][i],[a-b for a,b in zip(e,D['ae'][i])])
    for j in range(n):
        if any(D['am'][i][j]):M[i,j]=co(f*P(D['am'][i][j]))
R=rows(E,M,D['i0'],n,p);assert R,'singular modulo p';print('k',k,'e',e,'q',R['q'],'entries',len(M),'point',r,'prime',p)
HD=lambda imp,doc:f"""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.{imp}

/-!
{doc}
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.Final

"""
def w(t):
    return '\n'.join(textwrap.wrap(t,98,subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
li=lambda x:'['+', '.join(li(y) for y in x)+']' if isinstance(x,(list,tuple)) else str(x)
o=HD('LimitSys','''# The matrix of the limit system

The matrix `A` of the closed system of `50` functions as lists of integers, in the form of
`SysData`: the entry `(i, j)` is the polynomial `(am i j)(T)` divided by the integer `ak i` and by
the powers `ae i` of the factors `T`, `T - 1`, `T - 2`, `T - 4` and `T - 16`. The function `0` is a
multiple of the vertex with one massive photon.''')
o+='/-- The factors of the denominators. -/\n'+w('def fac : List (List (List ℤ)) := '+li(D['F']))+'\n\n/-- The integers of the denominators of the rows. -/\n'+w('def ak : List ℕ := '+li(D['ak']))+'\n\n/-- The exponents of the denominators of the rows. -/\n'+w('def ae : List (List ℕ) := '+li(D['ae']))+'\n\n'
for i in range(n):
    x=[list(map(int,x)) for x in D['am'][i]];big=len(li(x))>1500
    if big:
        for j,y in enumerate(x):
            if y:o+=w(f'def am{i}_{j} : List ℤ := '+li(y))+'\n'
    o+=w(f'def am{i} : List (List ℤ) := '+li([f'am{i}_{j}' if big and y else y for j,y in enumerate(x)]))+'\n'
o+='\n/-- The numerators. -/\n'+w('def am : List (List (List ℤ)) := '+li([f'am{i}' for i in range(n)]))+'''

/-- **The data `S` contain the limit system of the `50` functions.** The numerators are compared
entry by entry, so rows without the empty entries at the end are allowed. -/
structure IsFinal (S : SysData) : Prop where
  n : S.n = 50
  i₀ : (S.i₀ : ℕ) = 0
  sing : S.sing = {1, 4, 16}
  F : S.F = fac
  ak : S.ak = ak
  ae : S.ae = ae
  am : ∀ i < 50, ∀ j < 50, (S.am.getD i []).getD j [] = (am.getD i []).getD j []

end QED.FourLoop.SetThree.Num.Final
end
'''
open(W+'FinalA.lean','w').write(o)
o=HD('FinalA','''# Tables for the derivatives of the vertex modulo a small prime

`tab` is the matrix of `FinalA` times its common denominator `eN`, modulo `%d`, as polynomials in
`T - %d` with one coefficient in each byte of a number. `rows` are the rows of the first `50`
derivatives of the function `0` in the same form, and `inv` is the inverse of the matrix of their
values at `T = %d`. They are data for `SysData.RowChecks`.'''%(p,r,r))
o+=f'/-- The common denominator. -/\ndef eN : ℕ := {hex(R["E"])}\n\n';cut=16
for nm,dc in (('tab','The columns of the matrix.'),('inv','The columns of the inverse matrix.'),('rows','The rows of the derivatives.')):
    t=lean(nm,R[nm]);i=t.rindex(f'def {nm} :');o+=t[:i]+f'/-- {dc} -/\n'+t[i:]+'\n'
i=o.index(f'def rows{cut} :');END='\nend QED.FourLoop.SetThree.Num.Final\nend\n'
open(W+'FinalTablesFirst.lean','w').write(o[:i]+END)
open(W+'FinalTables.lean','w').write(HD('FinalTablesFirst','# Tables for the derivatives of the vertex modulo a small prime, continued\n\nThe rows from the derivative %d on, in the form of `FinalTablesFirst`, and the table of all rows.'%cut)+o[i:].rstrip()+'\n'+END)
Q=251
o=HD('LimitIndep','''# The derivatives of the vertex are independent

For the matrix of `FinalA`, the rows of the first `50` derivatives of the function `0` are linearly
independent at `T = %d`: their matrix has an inverse modulo `%d`. The determinant of the rows is a
polynomial in `T`, so the system is observable at a point of every interval (`independent`).'''%(r,p)).replace('public import QED.FourLoop.SetThree.Num.LimitIndep','public import QED.FourLoop.SetThree.Num.LimitIndep\npublic import QED.FourLoop.SetThree.Num.FinalTables')
o=o.replace('namespace QED.FourLoop.SetThree.Num.Final\n','open QED.Quadrature.ObservableMod (stepTest)\nopen QED.FourLoop.QuenchedLoop.Num.Red (subE leE mon mon_sub mon_nil pv_cons pv_nil)\nopen QED.Quadrature.ListPoly (ev_nil ev_cons)\n\nnamespace QED.FourLoop.SetThree.Num.Final\n')
B='0x10000000000';K=str(k);es=li(e);q=R['q']
o+=f'''theorem table_den :
    entryTest {p} {r} {q} fac {K} {es} [1] eN = true := by decide +kernel

/-- The test of the row `i` of the table. -/
def TableRow (i : ℕ) : Prop := ∀ j < 50,
  entryTest {p} {r} {q} fac ({K} / ak.getD i 0) (subE {es} (ae.getD i []))
    ((am.getD i []).getD j []) ((tab.getD j []).getD i 0) = true

noncomputable instance (i : ℕ) : Decidable (TableRow i) := by unfold TableRow; infer_instance

'''
for a in range(0,n,10):o+=f'theorem table{a//10} : ∀ i < 10, TableRow ({a} + i) := by decide +kernel\n'
o+=f'''
theorem table (i : ℕ) (hi : i < 50) : TableRow i := by
  have h : i = 10 * (i / 10) + i % 10 := (Nat.div_add_mod i 10).symm
  have h1 : i % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have h2 : i / 10 < 5 := by omega
  rw [h]
  generalize i / 10 = a at h2 ⊢
  interval_cases a
'''+'\n'.join(f'  · exact table{a} _ h1' for a in range(5))+f'''

/-- The test of the step from the derivative `k` to the next one. -/
def Step (k : ℕ) : Prop :=
  stepTest 50 {p} {B} {q} (49 - k) k eN tab (rows.getD k []) (rows.getD (k + 1) []) = true

noncomputable instance (k : ℕ) : Decidable (Step k) := by unfold Step; infer_instance

'''
for a in range(0,n-1,7):o+=f'theorem step{a//7} : ∀ i < 7, Step ({a} + i) := by decide +kernel\n'
o+=f'''
theorem step (k : ℕ) (hk : k < 49) : Step k := by
  have h : k = 7 * (k / 7) + k % 7 := (Nat.div_add_mod k 7).symm
  have h1 : k % 7 < 7 := Nat.mod_lt _ (by norm_num)
  have h2 : k / 7 < 7 := by omega
  rw [h]
  generalize k / 7 = a at h2 ⊢
  interval_cases a
'''+'\n'.join(f'  · exact step{a} _ h1' for a in range(7))+f'''

theorem inverse : ∀ k < 50, ∀ l < 50,
    (∑ j ∈ Finset.range 50, (rows.getD k []).getD j 0 % 256 * (inv.getD l []).getD j 0) % {p} =
      if k = l then 1 else 0 := by decide +kernel

theorem first : ∀ j < 50, (rows.getD 0 []).getD j 0 = if j = 0 then 1 else 0 := by
  decide +kernel

/-- **The checks for the rows of the derivatives.** -/
theorem rowChecks {{S : SysData}} (h : IsFinal S) :
    S.RowChecks {p} {r} {K} {es} {B} {q} eN tab rows inv where
  one_lt := by norm_num
  pos := by norm_num
  regular := by rw [h.sing]; norm_num
  den_ne T h0 h1 := by
    rw [h.sing] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    have h4 : S.den {K} {es} 4 T =
        {K} * (T ^ 3 * (T - 1) ^ 5 * (T - 4) ^ 3 * (T - 16)) := by
      simp only [SysData.den, h.F, fac, mon, pv_cons, pv_nil, ev_cons, ev_nil]
      push_cast
      ring
    rw [h4]
    have h5 := sub_ne_zero.2 h1
    have h6 := sub_ne_zero.2 h2
    have h7 := sub_ne_zero.2 h3
    have h8 := h0.ne'
    positivity
  common := by rw [h.n, h.ak, h.ae]; decide +kernel
  table_den := by rw [h.F]; exact table_den
  table := by
    rw [h.n, h.F, h.ak, h.ae]
    intro i hi j hj
    rw [h.am i hi j hj]
    exact table i hi j hj
  first j hj := by rw [h.i₀]; exact first j (h.n ▸ hj)
  step := by rw [h.n]; exact step
  inverse := by rw [h.n]; exact inverse

/-- **The vertex is observable at `T = {r}`.** -/
theorem observable {{S : SysData}} (h : IsFinal S) :
    QED.Quadrature.LimitSystem.Observable S.reduction.A S.reduction.i₀ {r} := by
  exact_mod_cast (rowChecks h).observable

/-- **The rows are independent** at a point of each interval between the singular points. -/
theorem independent {{S : SysData}} (h : IsFinal S) (hs : S.sing ⊆ S.bad) :
    S.reduction.Independent := (rowChecks h).independent hs

/-- The denominators of the matrix have no zeros `T > 0` outside `1`, `4` and `16`. -/
theorem limit_ne {{S : SysData}} (h : IsFinal S) : ∀ i < S.n, ∀ T, 0 < T → T ∉ S.sing →
    S.den (S.ak.getD i 0) (S.ae.getD i []) 4 T ≠ 0 := by
  intro i hi T h0 h1
  obtain ⟨h2, h3⟩ := (rowChecks h).common i hi
  have h4 := (rowChecks h).den_ne T h0 h1
  rw [SysData.den, ← mon_sub _ _ _ _ _ h3, ← h2] at h4
  push_cast at h4
  rw [SysData.den]
  exact mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h4))
    (left_ne_zero_of_mul (right_ne_zero_of_mul h4))

end QED.FourLoop.SetThree.Num.Final
end
'''
open(W+'FinalRows.lean','w').write(o)
