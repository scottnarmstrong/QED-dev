/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrPoles
public import QED.ThreeLoopE.SetEI1BrRoot6
public import QED.ThreeLoopE.SetEI1BValues
import Mathlib.Tactic.FieldSimp

/-!
# The value `i1BValR8126` as rows of words of the common table

`r8126_bridge`: the value is `i1IdSum` of the rows `i1IdRowR8126`, outside the roots of the common
table. The words are those of `r8126V_eq`; the poles of the prefactors are the coefficients of the
rows (`r8126_br_pole`, `r8126_br_quot`).
-/

@[expose] public section

open Real QED.TwoLoop.UnitXClose QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

theorem r8126_br_pole (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) : rPf u h D k 0 = -i1IdCoef h D k u 71 ∧ rPf u h D k 1 = -i1IdCoef h D k u 72 ∧
      rPf u h D k 2 = -i1IdCoef h D k u 63 ∧
      rPf u h D k 3 * (lkTb h D)⁻¹ = -i1IdCoef h D k u 21 := by
  have hS : 0 < h + D + k := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [rPf, lkTb, i1IdCoef, i1IdC71, i1IdC72, i1IdC63, i1IdC21, i1Id_den_forms h D k u,
      ← add_assoc h D k] <;>
    field_simp <;> ring

/-- The double pole, divided by the differences with the first letters of the words. -/
theorem r8126_br_quot (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) (x : ℝ) :
    rPf u h D k 3 * (x / (lkTb h D - (r8126Rat h D k 0).val u)) = -i1IdCoef h D k u 21 * x ∧
    rPf u h D k 3 * (x / (lkTb h D - (r8126Rat h D k 1).val u)) = -i1IdCoef h D k u 62 * x ∧
    rPf u h D k 3 * (x / (lkTb h D - (r8126Rat h D k 4).val u)) = -i1IdCoef h D k u 39 * x ∧
    rPf u h D k 3 * (x / (lkTb h D - (r8126Rat h D k 5).val u)) = -i1IdCoef h D k u 74 * x := by
  have hS : 0 < h + D + k := by linarith
  have hQ := lkQ_pos hh hH hG
  obtain ⟨n3, -⟩ := i1Id_den_ne hh hH hG hk hD hu huL
  obtain ⟨E3, h3⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  rw [← h3] at n3
  have d0 : lkTb h D - (r8126Rat h D k 0).val u = (h + D) / h := by
    sl_unfold [r8126Rat, lkTb]
  have d1 : lkTb h D - (r8126Rat h D k 1).val u = D / h := by
    sl_unfold [r8126Rat, lkTb]; field_simp; ring
  have d4 : lkTb h D - (r8126Rat h D k 4).val u = E3 / (h * (h + u * (D + k))) := by
    rw [r8126_c4, lkTb, h3]; field_simp; ring
  have d5 : lkTb h D - (r8126Rat h D k 5).val u =
      (h + D) * E3 / (h * (h * (h + D) + u * lkQ h D k)) := by
    rw [r8126_c5, lkTb, h3]; field_simp; simp only [lkQ]; ring
  rw [d0, d1, d4, d5]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [rPf, i1IdCoef, i1IdC21, i1IdC62, i1IdC39, i1IdC74, i1Id_den_forms h D k u,
      ← add_assoc h D k, ← h3] <;>
    field_simp
  ring

/-- **The value of `T(8,12;6)` as rows of the common table**, outside the roots. -/
theorem r8126_bridge (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k)) (hD : D ≠ 0) (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    i1BValR8126 h D k m u = i1IdSum (i1IdL h D k m) h D k m u i1IdRowR8126 := by
  have hS : 0 < h + D + k := by linarith
  have hQ := lkQ_pos hh hH hG
  have hV := fun w hw => r8126V_eq hh hH hG hk hm hm2 hu huL (w := w) hw
  simp only [r8126BrWords, List.forall_mem_cons, List.map_cons, List.map_nil, r8126BrLet,
    List.not_mem_nil, false_implies, implies_true, and_true] at hV
  obtain ⟨n3, -⟩ := i1Id_den_ne hh hH hG hk hD hu huL
  have e4 : r8126A u h D k = i1IdLet h D k u 4 := by
    rw [(i1IdLet_forms h D k u).1, r8126A]; congr 1 <;> ring
  have e5 : r8126CP u h D k = i1IdLet h D k u 5 := by
    rw [(i1IdLet_forms h D k u).2.1, r8126CP]; ring
  have e13 : r8126CQ u h D k = i1IdLet h D k u 13 := by
    rw [(i1IdLet_forms h D k u).2.2.2.2.2.1, r8126CQ]; congr 1 <;> ring
  have l4 := i1Id_log hh hH hG hk hu huL (j := 4) (by simp)
  have l5 := i1Id_log hh hH hG hk hu huL (j := 5) (by simp)
  have l13 := i1Id_log hh hH hG hk hu huL (j := 13) (by simp)
  have g5 := i1Id_dilog hh hH hG hk hu huL (j := 5) (by simp)
  have g13 := i1Id_dilog hh hH hG hk hu huL (j := 13) (by simp)
  have l20 : i1IdH (i1IdL h D k m) h D k m u [20] =
      i1IdH (i1IdL h D k m) h D k m u [13] - i1IdH (i1IdL h D k m) h D k m u [5] := by
    have l20 := i1Id_log hh hH hG hk hu huL (j := 20) (by simp)
    obtain ⟨-, c5, -, -, -, c13, -, -, c20, -⟩ := i1IdLet_forms h D k u
    have n3' : h * k - u * ((h + D) * (D + k)) ≠ 0 := fun e => n3 (by linarith)
    obtain ⟨E, hE⟩ : ∃ E, E = h * k - u * ((h + D) * (D + k)) := ⟨_, rfl⟩
    rw [← hE] at n3' c5 c20
    have h1 : i1IdLet h D k u 20 = i1IdLet h D k u 13 / i1IdLet h D k u 5 := by
      rw [c5, c13, c20]; field_simp
    rw [h1, log_div (by rw [c13]; positivity) (by rw [c5]; positivity)] at l20
    linarith
  obtain ⟨p0, p1, p2, pn⟩ := r8126_br_pole hh hH hG hk hD hu
  have q0 := fun x => (r8126_br_quot hh hH hG hk hD hu huL x).1
  have q1 := fun x => (r8126_br_quot hh hH hG hk hD hu huL x).2.1
  have q4 := fun x => (r8126_br_quot hh hH hG hk hD hu huL x).2.2.1
  have q5 := fun x => (r8126_br_quot hh hH hG hk hD hu huL x).2.2.2
  obtain ⟨z1, z2⟩ := i1IdH_zeros (i1IdL h D k m) h D k m u
  simp only [i1BValR8126, r8126Words, r8126K, r8126Coef, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.tail_cons, List.headD_cons, reduceCtorEq, ↓reduceIte, hV,
    p0, p1, p2, pn, q0, q1, q4, q5, e4, e5, e13, l4, l5, l13, g5, g13, z1, z2]
  simp only [i1IdSum, i1IdVal, i1IdRowR8126, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, i1IdY_nil, poly, List.foldr_cons, List.foldr_nil,
    l20]
  push_cast
  ring

end QED.ThreeLoopE
