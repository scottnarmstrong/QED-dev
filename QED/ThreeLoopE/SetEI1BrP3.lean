/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrP3W
public import QED.ThreeLoopE.SetEI1BrLkPf
import Mathlib.Tactic.FieldSimp

/-!
# The value `i1BValP3` as rows of words of the common table

`p3_bridge`: the value of `T(12,10;3)` is `i1IdSum` of the rows `i1IdRowD12103`, outside the
roots of the common table. The words are those of `p3_br_V`, the poles those of `lkPf_res`,
`lkPf_dbl`.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordSum
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

/-- The values of the letters. -/
theorem p3_br_val (h D k u : ℝ) : (p3Rat h D k 0).val u = 0 ∧
    (p3Rat h D k 1).val u = 1 ∧
    (p3Rat h D k 2).val u = (h + (D + k)) / h ∧
    (p3Rat h D k 3).val u = lkQ h D k / (h * (h + (D + k))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> sl_unfold [p3Rat]

/-- **The value of `T(12,10;3)` as rows of the common table**, outside the roots. -/
theorem p3_bridge (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    i1BValP3 h D k u = i1IdSum (i1IdL h D k m) h D k m u i1IdRowD12103 := by
  have hQ := lkQ_pos hh hH hG
  have hS : 0 < h + (D + k) := by linarith
  obtain ⟨n3, -, -, n19, -⟩ := i1Id_den_ne hh hH hG hk hD hu huL
  have hV := fun w hw => p3_br_V (m := m) hh hH hG hk hu huL (w := w) hw
  simp only [p3BrWords, List.forall_mem_cons, List.map_cons, List.map_nil, p3BrW,
    List.not_mem_nil, false_implies, implies_true, and_true] at hV
  obtain ⟨p0, p1, p2⟩ := lkPf_res hh hH hG hk hD hu
  obtain ⟨tn, t0, t1, t2, t3, t6, t7⟩ := lkPf_dbl hh hH hG hk hD hu n3 n19
  obtain ⟨v0, v1, v2, v3⟩ := p3_br_val h D k u
  have c1 : log (lkQ h D k / (k * (D + k))) = -i1IdH (i1IdL h D k m) h D k m u [28] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp)]; congr 1
    simp only [i1IdLet, (i1Id_forms h D k).1]
  have r1 : i1IdH (i1IdL h D k m) h D k m u [12] = -i1IdH (i1IdL h D k m) h D k m u [19] := by
    have ha := i1Id_log hh hH hG hk hu huL (j := 12) (by simp)
    have hb := i1Id_log hh hH hG hk hu huL (j := 19) (by simp)
    have h1 : i1IdLet h D k u 12 = (i1IdLet h D k u 19)⁻¹ := by simp only [i1IdLet, inv_div]
    rw [h1, log_inv] at ha
    linarith
  obtain ⟨o0, o1, o2, o3, o4, o5, o6⟩ := i1IdCoef_opp h D k u
  unfold i1BValP3
  rw [p2]
  simp only [p3Words, p3Coef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.tail_cons, List.headD_cons, reduceCtorEq, ↓reduceIte, lkPf_quot, v0, v1, v2, v3,
    p0, p1, tn, t0, t1, t2, t3, hV, c1, r1]
  simp only [i1IdSum, i1IdVal, i1IdRowD12103, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, i1IdY_nil, poly, List.foldr_cons,
    List.foldr_nil, o0, o1, o2, o3, o4, o5, o6]
  push_cast
  ring

end QED.ThreeLoopE

end
