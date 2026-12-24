/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrPoles
public import QED.ThreeLoopE.SetEI1Pair5
import Mathlib.Tactic.FieldSimp

/-!
# The value of `T(11,13;5)` as rows of words of the common table

`g5_bridge`: the value `i1BValG5` is `i1IdSum` of the rows `i1IdRowD11135`, outside the roots of the
common table.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

/-- The letters of `g5Rat` in the common table. -/
def g5BrLet : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 23
  | 3 => 16
  | 4 => 17
  | _ => 14

/-- The kernels `g5Root` in the common table. -/
def g5BrKer : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | 2 => 4
  | 3 => 9
  | 4 => 7
  | 5 => 19
  | 6 => 2
  | 7 => 6
  | _ => 3

/-- The limits `g5Lim` in the common table. -/
def g5BrLim : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 17
  | 3 => 3
  | _ => 12

/-- The words in the value of `T(11,13;5)`. -/
def g5BrWords : List (List ℕ) := [[1], [2], [3], [4], [5], [1, 1], [1, 4], [1, 5], [2, 1], [2, 4],
  [2, 5], [3, 1], [3, 4], [3, 5], [4, 1], [5, 1], [1, 1, 4], [1, 1, 5], [1, 4, 1], [1, 5, 1], [2, 1,
  4], [2, 1, 5], [2, 4, 1], [2, 5, 1], [3, 1, 4], [3, 1, 5], [3, 4, 1], [3, 5, 1]]

variable {h D k m u : ℝ}

/-- **The words of the term are words of the common table.** -/
theorem g5V_eq (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    (huL : u ∉ i1IdL h D k m) {w : List ℕ} (hw : w ∈ g5BrWords) :
    g5V h D k u w = i1IdH (i1IdL h D k m) h D k m u (w.map g5BrLet) := by
  have hc : (g5BrWords.all fun w => equal (ren g5BrKer g5BrLim (g5Tab.fib w.length w))
      (i1IdT.fib (w.map g5BrLet).length (w.map g5BrLet))) = true := by decide +kernel
  have hR (i : ℕ) : i1IdKer h D k m (g5BrKer i) = g5Root h D k i := by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
      first | rfl | (simp only [i1IdKer, g5BrKer, g5Root, lkQ]; ring1)
  have hΛ (i : ℕ) : i1IdLim h D k (g5BrLim i) = g5Lim h D k i := by
    match i with
    | 0 | 1 | 2 | 3 | _ + 4 =>
      first | rfl | (simp only [i1IdLim, g5BrLim, g5Lim]; ring1)
  have hQ := lkQ_pos hh hH hG
  refine i1IdH_of_fib g5BrKer g5BrLim hR hΛ (fun z hz => ?_) (fun i hi => ?_) hu huL
    (List.all_eq_true.1 hc w hw)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    refine ⟨h2, ?_⟩
    rcases h1 with rfl | rfl | rfl | rfl
    · exact ⟨8, by norm_num, by rw [show (8 : ℕ) = g5BrKer 1 from rfl, hR]; simp [g5Root]⟩
    · exact ⟨19, by norm_num, by rw [show (19 : ℕ) = g5BrKer 5 from rfl, hR]; simp [g5Root]⟩
    · exact ⟨6, by norm_num, by rw [show (6 : ℕ) = g5BrKer 7 from rfl, hR]; simp [g5Root]⟩
    · exact ⟨3, by norm_num, by rw [show (3 : ℕ) = g5BrKer 8 from rfl, hR]; simp [g5Root]⟩
  · refine Finset.mem_filter.2 ⟨?_, neg_pos.2 hi⟩
    match i, hi with
    | 0, hi | 2, hi | 3, hi | 4, hi | 6, hi | 5, hi | 1, hi | 7, hi | _ + 8, hi =>
      first | (simp [g5Root]; done) | exact absurd hi (not_lt.2 (by simp only [g5Root]; positivity))

/-- The rational coefficients of the term in those of the rows. -/
theorem g5_br_poles (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    lkPf u h D k 0 = i1IdC60 h D k u ∧ lkPf u h D k 1 = i1IdC61 h D k u ∧
    i1IdC63 h D k u = -(i1IdC60 h D k u + i1IdC61 h D k u) ∧
    lkPf u h D k 2 * (lkTb h D)⁻¹ = i1IdC21 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g5Rat h D k 1).val u) = i1IdC62 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g5Rat h D k 4).val u) = i1IdC65 h D k u ∧
    lkPf u h D k 2 / (lkTb h D - (g5Rat h D k 5).val u) = i1IdC64 h D k u := by
  have hS : 0 < h + D + k := by linarith
  obtain ⟨n3, -, -, n19, -⟩ := i1Id_den_ne hh hH hG hk hD hu huL
  obtain ⟨E, hE⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = u * ((h + D) * (D + k)) + h * D := ⟨_, rfl⟩
  have d5 : h + (D + k) = h + D + k := by ring
  have p1 : 0 < h + D + u * k := by positivity
  have p2 : 0 < h + u * (D + k) := by positivity
  have p4 : 0 < u * (k * (D + k)) + ((h + D) * (D + k) + h * k + k * (D + k)) := by positivity
  have b1 : lkTb h D - (g5Rat h D k 1).val u = D / h := by
    sl_unfold [g5Rat, lkTb]; field_simp; ring
  have b4 : lkTb h D - (g5Rat h D k 4).val u = F / (h * (h + u * (D + k))) := by
    rw [hF]; sl_unfold [g5Rat, lkTb]; field_simp; ring
  have b5 : lkTb h D - (g5Rat h D k 5).val u = k * E /
      (h * (u * (k * (D + k)) + ((h + D) * (D + k) + h * k + k * (D + k)))) := by
    have : 0 < k ^ 2 + (h + D) * k + (h + D) * (D + k) := by positivity
    rw [hE]; sl_unfold [g5Rat, lkTb]; field_simp; ring
  rw [b1, b4, b5]
  rw [← hE] at n3
  rw [← hF] at n19
  simp only [lkPf, lkKap, lkTb, i1IdC60, i1IdC61, i1IdC63, i1IdC21, i1IdC62, i1IdC65, i1IdC64,
    i1Id_den_forms h D k u, d5, ← hE, ← hF]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The value of `T(11,13;5)` as rows of the common table**, outside the roots. -/
theorem g5_bridge (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) :
    i1BValG5 h D k u = i1IdSum (i1IdL h D k m) h D k m u i1IdRowD11135 := by
  have hV := fun w hw => g5V_eq hh hH hG hk hu huL (w := w) hw
  simp only [g5BrWords, List.forall_mem_cons, List.map_cons, List.map_nil, g5BrLet,
    List.not_mem_nil, false_implies, implies_true, and_true] at hV
  have c30 : log ((h + (D + k)) ^ 2 / (k ^ 2)) = -i1IdH (i1IdL h D k m) h D k m u [30] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp), i1IdLet, add_assoc]
  have c34 : log (((h + D) * (D + k) + h * k) / (h * k)) =
      -i1IdH (i1IdL h D k m) h D k m u [34] := by
    rw [← i1Id_log hh hH hG hk hu huL (by simp), i1IdLet, (i1Id_forms h D k).2.1]
  obtain ⟨e0, e1, e01, eb, f1, f4, f5⟩ := g5_br_poles hh hH hG hk hD hu huL
  have hq (a b : ℝ) : lkPf u h D k 2 * (a / b) = lkPf u h D k 2 / b * a := by ring
  simp only [i1BValG5, g5Words, g5Coef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, reduceCtorEq, ite_false, List.headD_cons, List.tail_cons, hq, e0, e1, eb, f1, f4, f5,
    hV, c30, c34]
  simp only [i1IdSum, i1IdVal, i1IdRowD11135, i1IdCoef, e01, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, i1IdY_nil,
    poly, List.foldr_cons, List.foldr_nil]
  push_cast
  ring

end QED.ThreeLoopE
