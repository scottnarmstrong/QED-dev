#!/usr/bin/env python3
"""closing.py: writes RowBelow/Derivatives.lean, RowBelow/Change.lean, the same for RowAbove, and RowChange.lean, in ROWS_OUT"""
import sys; sys.argv=['x','none']; from derive import write,HEAD,doc,W; from conf import *; import re
OP='''open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows'''
for ns,N,rg,ng,nb,use in [(r['dir'],r['N'],rg,len(r['step_cuts'])+1,len(re.findall('chg_block ',open(WORK+A+'Chg.lean').read())),sum(1 for l in open(r['pairs']) if l.strip())) for A,r,rg in (('A',ROWS['below'],'0 < t < 1'),('B',ROWS['above'],'t > 1'))]:
    S=NS+'.'+ns+'.'
    gs='exact group0_test' if ng==1 else '\n  · '.join(['']+['exact group%d_test'%i for i in range(ng)])
    body=f'''noncomputable section

variable {{r : RowFunctions (n := {NF})}}

/-- All groups of steps have a true test. -/
theorem groups_test : ∀ a < derivativeRows.groups.length,
    (derivativeRows.group a).test system.all {N} = true := by
  intro a ha
  change a < {ng} at ha
'''+('  interval_cases a'+gs if ng>1 else '  obtain rfl : a = 0 := Nat.lt_one_iff.1 ha\n  exact group0_test')+f'''

/-- **The function of the row `t` of `derivativeRows` is `theta^k G i`**, for each row `r` with the
stored system and the stored combinations. -/
def certificate (hN : r.N = size) (hD : r.D.sys = system.all)
    (hS : r.S = storedMatrix r.N {NF} functionMatrix) (t : ℕ) (ht : t < derivativeRows.n) :
    ThetaCertificate r ⟨derivativeRows.index t, DerivativeRows.index_lt numbers_test ht⟩
      (derivativeRows.order t) (derivativeRows.row t) :=
  have h : r.N = {N} := hN
  DerivativeRows.certificate hD hS (h ▸ functionMatrix.tree_eq) (h ▸ system_test) numbers_test
    (h ▸ bases_test) (h ▸ groups_test) t ht

/-- The number of the rows that the expansion of the row needs. -/
theorem length_used : further.used.length = {use} := by
  rw [← further.used_eq, List.length_map, List.length_range]

/-- The rows that the expansion of the row needs are the first ones of `derivativeRows`. -/
theorem getElem_used (a : ℕ) (ha : a < further.used.length) :
    further.used[a] = derivativeRows.row a := by
  simp only [← further.used_eq, List.getElem_map, List.getElem_range]
  rfl

end'''
    write(ns,'Derivatives',['Rows.DerivativeRows']+[S+'DerivativeTest%d'%i for i in range(ng)],f'''# The derivatives of the functions of the path are functions of the row for `{rg}`

`certificate` shows for each row of `derivativeRows` that it belongs to the function `theta^k G i`, with `theta = t * d/dt`. The hypotheses say that the row `r` has the stored system and the stored combinations of the functions of the path. `getElem_used`: the rows that are used in the expansion of the row are the first {use} ones.''',body,OP)
    if nb==1: bl='''  obtain rfl : b = block0 := List.mem_singleton.1 hb
  exact block0_test'''
    else: bl='''  simp only [changeData, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with '''+' | '.join(['rfl']*nb)+''.join('\n  · exact block%d_test'%i for i in range(nb))
    body=f'''/-- All blocks of rows have a true test. -/
theorem blocks_test : ∀ b ∈ changeData.blocks,
    b.test system.tree.get pathSystem.all changeData.columns {N} {NF} = true := by
  intro b hb
{bl}

/-- None of the exceptional polynomials is zero. -/
theorem exists_ne_zero_of_mem_exceptionalPolynomials :
    ∀ p ∈ changeData.exceptionalPolynomials pathSystem.all, ∃ c ∈ p, c ≠ 0 :=
  ChangeData.exists_ne_zero_of_mem_exceptionalPolynomials change_test blocks_test

/-- **The functions of the row solve the system of the row**, outside each finite set that contains
the zeros of the exceptional polynomials. -/
theorem isChange_of_ne_zero {{r : RowFunctions (n := {NF})}} {{bad : Finset ℝ}} (hN : r.N = size)
    (hD : r.D.sys = system.all) (hS : r.S = storedMatrix r.N {NF} functionMatrix)
    (hbad : ∀ p ∈ changeData.exceptionalPolynomials pathSystem.all, ∀ x : ℝ, x ∉ bad →
      evp p x ≠ 0) :
    r.IsChange (fun i t => (pathLead i).aeval t) (fun i j t => (pathCoefficient i j).aeval t)
      bad := by
  have h : r.N = {N} := hN
  simp only [aeval_pathLead, aeval_pathCoefficient]
  exact ChangeData.isChange hD hS (h ▸ system.tree_eq) (h ▸ functionMatrix.tree_eq)
    functionMatrix.columns.tree_eq denominators.columns_eq (h ▸ change_test) (h ▸ blocks_test) hbad'''
    write(ns,'Change',[NS+'.PathEquations']+[S+'ChangeTest%d'%i for i in range(nb)],f'''# The change to the functions of the row for `{rg}`

The functions of the row are combinations of the functions of the path, and the equations along the path give the system of the row (`isChange_of_ne_zero`). The exceptional polynomials are the leading polynomials of the equations along the path and the multipliers of the test. They are not zero, so they have finitely many zeros. `QED.FourLoop.GroupV.{NS}.RowChange` chooses one finite set for both rows.''',body,OP)
s=HEAD+'''public import QED.FourLoop.GroupV.SetThree.RowBelow.Change
public import QED.FourLoop.GroupV.SetThree.RowAbove.Change

/-!
'''+doc('''# The functions of both rows solve the systems of the rows

The functions of the rows for `0 < t < 1` and for `t > 1` are combinations of the 358 functions of the path. `RowBelow.isChange` and `RowAbove.isChange` prove that they solve the stored systems of the rows, if the functions of the path solve the equations along the path. The proofs divide by polynomials in `t`. `exceptionalPoints` is a finite set that contains the zeros of these polynomials for both rows; it also contains the positive zeros of the leading polynomials of the equations along the path (`aeval_pathLead_ne_zero`).''')+'''
-/

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree

/-- The exceptional polynomials of both rows. -/
noncomputable def exceptionalPolynomials : List (List ℤ) :=
  RowBelow.changeData.exceptionalPolynomials pathSystem.all ++
    RowAbove.changeData.exceptionalPolynomials pathSystem.all

/-- The zeros of the exceptional polynomials are contained in a finite set. -/
theorem exists_exceptionalPoints :
    ∃ bad : Finset ℝ, ∀ p ∈ exceptionalPolynomials, ∀ x : ℝ, x ∉ bad → evp p x ≠ 0 :=
  exists_finite_zeros _ fun p hp => (List.mem_append.1 hp).elim
    (RowBelow.exists_ne_zero_of_mem_exceptionalPolynomials p)
    (RowAbove.exists_ne_zero_of_mem_exceptionalPolynomials p)

/-- **The exceptional points of both rows**: a finite set that contains the zeros of the exceptional
polynomials. -/
noncomputable def exceptionalPoints : Finset ℝ := exists_exceptionalPoints.choose

/-- Outside the exceptional points no exceptional polynomial is zero. -/
theorem evp_ne_zero_of_notMem_exceptionalPoints {p : List ℤ} (hp : p ∈ exceptionalPolynomials)
    {x : ℝ} (hx : x ∉ exceptionalPoints) : evp p x ≠ 0 :=
  exists_exceptionalPoints.choose_spec p hp x hx

/-- **The leading polynomials of the equations along the path** are not zero outside the exceptional
points. -/
theorem aeval_pathLead_ne_zero (i : Fin 358) (t : ℝ) (_ : 0 < t) (ht : t ∉ exceptionalPoints) :
    (pathLead i).aeval t ≠ 0 := by
  rw [aeval_pathLead]
  refine evp_ne_zero_of_notMem_exceptionalPoints
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, ?_, rfl⟩))) ht
  rw [pathSystem_getD, ← pathSystem.tree_eq]
  exact List.mem_map_of_mem (List.mem_range.2 i.2)

/-- **The functions of the row for `0 < t < 1` solve the system of the row.** -/
theorem RowBelow.isChange {r : RowFunctions (n := 358)} (hN : r.N = size)
    (hD : r.D.sys = system.all) (hS : r.S = storedMatrix r.N 358 functionMatrix) :
    r.IsChange (fun i t => (pathLead i).aeval t) (fun i j t => (pathCoefficient i j).aeval t)
      exceptionalPoints :=
  isChange_of_ne_zero hN hD hS fun _ hp _ hx =>
    evp_ne_zero_of_notMem_exceptionalPoints (List.mem_append_left _ hp) hx

/-- **The functions of the row for `t > 1` solve the system of the row.** -/
theorem RowAbove.isChange {r : RowFunctions (n := 358)} (hN : r.N = size)
    (hD : r.D.sys = system.all) (hS : r.S = storedMatrix r.N 358 functionMatrix) :
    r.IsChange (fun i t => (pathLead i).aeval t) (fun i j t => (pathCoefficient i j).aeval t)
      exceptionalPoints :=
  isChange_of_ne_zero hN hD hS fun _ hp _ hx =>
    evp_ne_zero_of_notMem_exceptionalPoints (List.mem_append_right _ hp) hx

end QED.FourLoop.GroupV.SetThree
'''
open(W+'RowChange.lean','w').write(s.replace('SetThree',NS).replace('358',str(NF)))
for r in ROWS.values():      # interval_cases, if there are several groups of steps
    n=len(r['step_cuts'])
    if not n: continue
    p=W+r['dir']+'/Derivatives.lean'; t=open(p).read(); a='public import QED.FourLoop.GroupV.%s.%s.DerivativeTest%d\n'%(NS,r['dir'],n); assert t.count(a)==1; open(p,'w').write(t.replace(a,a+'import Mathlib.Tactic.IntervalCases\n'))
