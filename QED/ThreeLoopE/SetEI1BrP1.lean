/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrP1W
public import QED.ThreeLoopE.SetEI1BrLkPf
import Mathlib.Tactic.FieldSimp

/-!
# The value `i1BValP1` as rows of words of the common table

`p1_bridge`: the value of `T(11,10;1)` is `i1IdSum` of the rows `i1IdRowD11101`, outside the
roots of the common table. The words are those of `p1_br_V`, the poles those of `lkPf_res`,
`lkPf_dbl`.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordSum
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

/-- The values of the letters. -/
theorem p1_br_val (h D k u : ℝ) : (p1Rat h D k 1).val u = 1 ∧
    (p1Rat h D k 2).val u = (h + (D + k)) / h ∧
    (p1Rat h D k 3).val u = lkQ h D k / (h * (h + (D + k))) ∧
    (p1Rat h D k 6).val u = h / (h + u * (D + k)) ∧
    (p1Rat h D k 7).val u = (h + (D + k)) / (h + u * (D + k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> sl_unfold [p1Rat]

/-- **The value of `T(11,10;1)` as rows of the common table**, outside the roots. -/
theorem p1_bridge (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    i1BValP1 h D k u = i1IdSum (i1IdL h D k m) h D k m u i1IdRowD11101 := by
  have hQ := lkQ_pos hh hH hG
  have hS : 0 < h + (D + k) := by linarith
  obtain ⟨n3, -, -, n19, -⟩ := i1Id_den_ne hh hH hG hk hD hu huL
  have hV := fun w hw => p1_br_V (m := m) hh hH hG hk hu huL (w := w) hw
  simp only [p1BrWords, List.forall_mem_cons, List.map_cons, List.map_nil, p1BrW,
    List.not_mem_nil, false_implies, implies_true, and_true] at hV
  obtain ⟨p0, p1, p2⟩ := lkPf_res hh hH hG hk hD hu
  obtain ⟨tn, t0, t1, t2, t3, t6, t7⟩ := lkPf_dbl hh hH hG hk hD hu n3 n19
  obtain ⟨v1, v2, v3, v6, v7⟩ := p1_br_val h D k u
  have c1 : log ((h + (D + k)) / k) = -i1IdH (i1IdL h D k m) h D k m u [25] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp)]; congr 1
    simp only [i1IdLet, ← add_assoc h D k]
  have c2 : log (lkQ h D k / (h * (h + (D + k)))) = -i1IdH (i1IdL h D k m) h D k m u [32] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp)]; congr 1
    simp only [i1IdLet, (i1Id_forms h D k).1, ← add_assoc h D k]
  have c3 : log (lkQ h D k / (h + (D + k)) ^ 2) = -i1IdH (i1IdL h D k m) h D k m u [35] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp)]; congr 1
    simp only [i1IdLet, (i1Id_forms h D k).1, ← add_assoc h D k]
  have c4 : log (h / (h + (D + k))) = -i1IdH (i1IdL h D k m) h D k m u [26] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp)]; congr 1
    simp only [i1IdLet, ← add_assoc h D k]
  have c5 : mwordInf [1, h / (h + (D + k))] = i1IdH (i1IdL h D k m) h D k m u [1, 26] := by
    have e : h / (h + (D + k)) = i1IdLet h D k u 26 := by
      simp only [i1IdLet, ← add_assoc h D k]
    have h1 := i1Id_dilog hh hH hG hk hu huL (j := 26) (by simp)
    rw [← e, dilog_inf (by positivity)] at h1
    exact neg_injective h1
  have c6 : mwordInf [1, lkQ h D k / (h + (D + k)) ^ 2] =
      i1IdH (i1IdL h D k m) h D k m u [1, 35] := by
    have e : lkQ h D k / (h + (D + k)) ^ 2 = i1IdLet h D k u 35 := by
      simp only [i1IdLet, (i1Id_forms h D k).1, ← add_assoc h D k]
    have h1 := i1Id_dilog hh hH hG hk hu huL (j := 35) (by simp)
    rw [← e, dilog_inf (by positivity)] at h1
    exact neg_injective h1
  unfold i1BValP1
  rw [p2]
  simp only [p1Words, p1Coef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.tail_cons, List.headD_cons, reduceCtorEq, ↓reduceIte, lkPf_quot, v1, v2, v3, v6, v7,
    p0, p1, tn, t1, t2, t3, t6, t7, hV, c1, c2, c3, c4, c5, c6]
  simp only [i1IdSum, i1IdVal, i1IdRowD11101, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, i1IdY_nil, poly, List.foldr_cons,
    List.foldr_nil]
  push_cast
  ring

end QED.ThreeLoopE

end
