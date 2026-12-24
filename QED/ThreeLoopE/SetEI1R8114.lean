/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1PoleTerm

/-!
# The term `T(8,11;4)` of the `t` step

`r8114_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `r8114Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def r8114Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h + (D + k)]⟩
  | 3 => ⟨0, 0, [h + D], [h]⟩
  | 4 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 5 => ⟨0, 0, [h], [h, D + k]⟩
  | 6 => ⟨0, 0, [h + (D + k)], [h, D + k]⟩
  | _ => ⟨0, 0, [(h + D) * (D + k) + h * k], [k ^ 2 + (h + D) * k + (h + D) * (D + k), (D + k) * k]⟩

/-- The table. -/
def r8114Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (0, 3, []), (1, 2, []), (1, 3, []), (2, 3, []), (0, 5, [(2,
    -1)]), (0, 6, [(2, -1)]), (0, 7, [(3, -1)]), (1, 5, [(0, 1), (2, -1)]), (1, 6, [(7, 1), (2,
    -1)]), (1, 7, [(4, 1), (3, -1)]), (2, 5, [(8, 1), (2, -1)]), (3, 5, [(5, 1), (2, -1)]), (3, 6,
    [(8, 1), (2, -1)]), (3, 7, [(6, 1), (3, -1)]), (5, 6, [(2, -1)]), (5, 7, [(8, 1), (2, -1), (3,
    -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 1), (0, 4), (0, 5)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + r8114Root h D k i)`. -/
noncomputable def r8114Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => h / (D + k)
  | 3 => (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k)
  | 4 => 1
  | 5 => D * h / ((h + D) * (D + k))
  | 6 => (h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) / ((h + D) *
      (D + k) * k)
  | 7 => -1
  | _ => -(h * k / ((h + D) * (D + k)))

/-- The positive roots of the kernels. -/
noncomputable def r8114Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), -(D * h / ((h + D) * (D + k))), -((h * D ^ 2 + 3 * h * D * k + h *
    k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) / ((h + D) * (D + k) * k)), 1, h * k / ((h + D) * (D
    + k))} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def r8114Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / (h + (D + k))
  | 3 => (h + D) / h
  | 4 => (h + (D + k)) / h
  | _ => ((h + D) * (D + k) + h * k) / (k ^ 2 + (h + D) * k + (h + D) * (D + k))

/-- A word at infinity in the letters `r8114Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def r8114V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib r8114Tab w.length w).value 0 (r8114Lim h D k) fun v =>
    mwordGlues 0 ((r8114Z h D k).sort (· ≤ ·)) (v.map (r8114Root h D k)) u

/-- The words in `t` of `T(8,11;4)`. -/
def r8114Words : List (List ℕ) := [[], [1], [2], [5], [6], [1, 5], [2, 5], [5, 1], [5, 6], [5, 7],
    [6, 5]]

/-- Their coefficients, from the logarithms and dilogarithms of the constants. -/
def r8114Coef (lA lP lQ dP dQ : ℝ) : List ℕ → ℝ
  | [] => lA * lQ - lA * lP + dP - dQ
  | [1] => lQ - lP
  | [2] => -lP + lQ
  | [5] => lA
  | [6] => lQ - lP
  | [1, 5] => 1
  | [2, 5] => 1
  | [5, 1] => 1
  | [5, 6] => 1
  | [5, 7] => 1
  | [6, 5] => 1
  | _ => 0

/-- The constant of `a_4`. -/
noncomputable def r8114A (h D k : ℝ) : ℝ := (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) / ((D +
    k) ^ 2 * k ^ 2)

/-- The constant of `r_8 / r_4`. -/
noncomputable def r8114CP (u h D k : ℝ) : ℝ := -(k * (u * ((h + D) * (D + k)) - h * k) / ((h + (D +
    k)) * ((h + D) * (D + k) + h * k)))

/-- The constant of `r_11 / r_4`. -/
noncomputable def r8114CQ (h D k : ℝ) : ℝ := h * k / ((h + D) * (D + k) + h * k)

/-- The coefficients of the words. -/
noncomputable def r8114K (u h D k : ℝ) : List ℕ → ℝ := r8114Coef (log (r8114A h D k)) (log (r8114CP
    u h D k)) (log (r8114CQ h D k)) (dilogI (1 - r8114CP u h D k)) (dilogI (1 - r8114CQ h D k))

variable {h D k u : ℝ}

theorem r8114_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hN6 : h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2 ≠ 0)
    (hu : 0 < u) (hZ : u ∉ r8114Z h D k) {w : List ℕ} (hw : PvOk r8114Tab 4 w) :
    pvWords (fun i => (r8114Rat h D k i).val) 4 w u = r8114V h D k u w := by
  have hN5 : D * h ≠ 0 := mul_ne_zero hD hh.ne'
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = -(D * h / ((h + D) * (D +
      k))) ∨ x = -((h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) /
      ((h + D) * (D + k) * k)) ∨ x = 1 ∨ x = h * k / ((h + D) * (D + k))) : x ∈ r8114Z h D k := by
    simp only [r8114Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 7, _ | _ + 8, _ =>
      exact .inr (mZ (by simp only [r8114Root, neg_neg]; positivity) (by simp [r8114Root]))
    | 2, _ | 3, _ | 4, _ => exact .inl (by simp only [r8114Root]; positivity)
    | 5, _ =>
      rcases hN5.lt_or_gt with h' | h'
      · exact .inr (mZ (by simp only [r8114Root]; exact neg_pos.2 (div_neg_of_neg_of_pos h'
          (by positivity))) (by simp [r8114Root]))
      · exact .inl (by simp only [r8114Root]; exact div_pos h' (by positivity))
    | 6, _ =>
      rcases hN6.lt_or_gt with h' | h'
      · exact .inr (mZ (by simp only [r8114Root]; exact neg_pos.2 (div_neg_of_neg_of_pos h'
          (by positivity))) (by simp [r8114Root]))
      · exact .inl (by simp only [r8114Root]; exact div_pos h' (by positivity))
  · sl_unfold [r8114Rat]; field_simp; ring
  · sl_unfold [r8114Rat]; positivity
  · simp only [r8114Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [r8114Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ -(D * h / ((h + D) * (D + k))) ∧ y ≠ -((h * D
        ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) / ((h + D) * (D + k) *
        k)) ∧ y ≠ 1 ∧ y ≠ h * k / ((h + D) * (D + k)) := by
      simpa [r8114Z, hy] using hyZ
    obtain ⟨Δ5, hΔ5⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) + D * h := ⟨_, rfl⟩
    have n5 : Δ5 ≠ 0 := fun h => hne.2.1 (by
      rw [eq_neg_iff_add_eq_zero]; field_simp; linarith)
    have e5 : (y + D * h / ((h + D) * (D + k)))⁻¹ = ((h + D) * (D + k)) / Δ5 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ5]; field_simp
    obtain ⟨Δ6, hΔ6⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k) * k) + h * D ^ 2 + 3 * h * D * k + h * k ^ 2
      + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2 := ⟨_, rfl⟩
    have n6 : Δ6 ≠ 0 := fun h => hne.2.2.1 (by
      rw [eq_neg_iff_add_eq_zero]; field_simp; linarith)
    have e6 : (y + (h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) /
      ((h + D) * (D + k) * k))⁻¹ = ((h + D) * (D + k) * k) / Δ6 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ6]; field_simp; ring
    have n7 : y + -1 ≠ 0 := fun h => hne.2.2.2.1 (by linarith)
    obtain ⟨Δ8, hΔ8⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
    have n8 : Δ8 ≠ 0 := fun h => hne.2.2.2.2 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e8 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ8 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ8]; field_simp; ring
    simp only [r8114Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg] <;> sl_unfold [r8114Rat, r8114Root] <;>
      (try simp only [e5, e6, e8]) <;> field_simp
    all_goals subst hΔ5 hΔ6 hΔ8; ring1
  · simp only [r8114Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r8114Tab, r8114Lim] <;> positivity
  · simp only [r8114Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r8114Tab, r8114Rat, r8114Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- The term as a sum of words in `t`. -/
theorem r8114_words (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ r8114Z h D k) {t : ℝ} (ht : 0 < t) :
    i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 8 11 4 = (r8114Words.map fun w =>
      r8114K u h D k w * mword (w.map fun i => (r8114Rat h D k i).val u) t).sum := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ -(D * h / ((h + D) * (D + k))) ∧ u ≠ -((h * D ^
      2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) / ((h + D) * (D + k) * k))
      ∧ u ≠ 1 ∧ u ≠ h * k / ((h + D) * (D + k)) := by
    simpa [r8114Z, hu] using hZ
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have nE0 : E0 ≠ 0 := fun e => hne.2.2.2.2 (by
    rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨A, hA⟩ : ∃ C, C = r8114A h D k := ⟨_, rfl⟩
  have nA : A ≠ 0 := by
    rw [hA, r8114A]; positivity
  obtain ⟨CP, hCP⟩ : ∃ C, C = r8114CP u h D k := ⟨_, rfl⟩
  have nCP : CP ≠ 0 := by
    rw [hCP, r8114CP]; simp only [← hE0]; exact neg_ne_zero.2 (by positivity)
  obtain ⟨CQ, hCQ⟩ : ∃ C, C = r8114CQ h D k := ⟨_, rfl⟩
  have nCQ : CQ ≠ 0 := by
    rw [hCQ, r8114CQ]; positivity
  have mCP : 1 - CP = (h + D) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) / ((h
      + (D + k)) * ((h + D) * (D + k) + h * k)) := by
    rw [hCP, r8114CP]; field_simp; ring
  have oCP : CP ≠ 1 := fun e => by
    rw [e, sub_self] at mCP; exact absurd mCP (ne_of_lt (by positivity))
  have mCQ : 1 - CQ = (h + D) * (D + k) / ((h + D) * (D + k) + h * k) := by
    rw [hCQ, r8114CQ]; field_simp; ring
  have oCQ : CQ ≠ 1 := fun e => by
    rw [e, sub_self] at mCQ; exact absurd mCQ (ne_of_lt (by positivity))
  set c := fun i => (r8114Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, r8114Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, r8114Rat]
  have c2 : c 2 = (h + D) / (h + (D + k)) := by sl_unfold [hc, r8114Rat]
  have c5 : c 5 = h / (h + u * (D + k)) := by sl_unfold [hc, r8114Rat]
  have c6 : c 6 = (h + (D + k)) / (h + u * (D + k)) := by sl_unfold [hc, r8114Rat]
  have c7 : c 7 = ((h + D) * (D + k) + h * k) / (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D
    + k) * k)) := by sl_unfold [hc, r8114Rat]
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p2 : 0 < c 2 := by rw [c2]; positivity
  have p5 : 0 < c 5 := by rw [c5]; positivity
  have p6 : 0 < c 6 := by rw [c6]; positivity
  have p7 : 0 < c 7 := by rw [c7]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  have a4 : (i1LastAffine y 4).1 = (t * (h + u * (D + k)) + (h + (D + k))) * (t * (k ^ 2 + (h + D)
      * k + (h + D) * (D + k) + u * ((D + k) * k)) + ((h + D) * (D + k) + h * k)) * (t + 1) * (h +
      (D + k)) / ((D + k) ^ 2 * k ^ 2) := by
    simp [y, i1LastAffine, i1UChart]; field_simp; ring
  have r4 : i1J3Ratio y 4 = (t * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) +
      ((h + D) * (D + k) + h * k)) * (t + 1) * (h + (D + k)) / ((t * (h + u * (D + k)) + (h + (D +
      k))) * k ^ 2) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r8 : i1J3Ratio y 8 = -((t + 1) * (u * ((h + D) * (D + k)) - h * k) / ((t * (h + u * (D + k))
      + (h + (D + k))) * k)) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r11 : i1J3Ratio y 11 = (t * (h + u * (D + k)) + h) * (t + 1) * (h + (D + k)) / ((t * (h + u
      * (D + k)) + (h + (D + k))) * k) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have ea : (i1LastAffine y 4).1 = t ^ 0 * (A * linProd [(1, c 1), (1, c 6), (1, c 7)] t) := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one]
    rw [a4, hA, r8114A, c1, c6, c7]; field_simp
  have eP : i1J3Ratio y 8 / i1J3Ratio y 4 = CP * linProd [(-1, c 7)] t := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [r8, r4, hCP, r8114CP, c7]; field_simp
  have eQ : i1J3Ratio y 11 / i1J3Ratio y 4 = CQ * linProd [(1, c 5), (-1, c 7)] t := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [r11, r4, hCQ, r8114CQ, c5, c7]; field_simp
  have dCP : ∀ t, 0 ≤ t → 1 - CP * linProd [(-1, c 7)] t = (1 - CP) * linProd [(1, c 2), (-1, c 7)]
      t := by
    intro t ht
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [mCP, hCP, r8114CP, c2, c7]; field_simp; ring
  have dCQ : ∀ t, 0 ≤ t → 1 - CQ * linProd [(1, c 5), (-1, c 7)] t = (1 - CQ) * linProd [(1, c 2),
      (-1, c 7)] t := by
    intro t ht
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [mCQ, hCQ, r8114CQ, c2, c5, c7]; field_simp; ring
  have hi : i1J3Ratio y 4 ≠ 0 := by rw [r4]; positivity
  have H := t_split 0 ht nA ⟨nCP, nCQ⟩ ⟨oCP, oCQ⟩ [(1, c 1), (1, c 6), (1, c 7)] [(-1, c 7)] [(1, c
    5), (-1, c 7)] [(1, c 2), (-1, c 7)] [(1, c 2), (-1, c 7)] (by simp [p1, p6, p7]) (by simp
    [p7]) (by simp [p5, p7]) (by simp [p2, p7]) (by simp [p2, p7]) ea eP eQ hi dCP dCQ
  refine H.trans ?_
  have m0 := mword_mul_one (x := c 1) (y := c 5) (p1.le) (p5.le) ht
  have m1 := mword_mul_one (x := c 6) (y := c 5) (p6.le) (p5.le) ht
  have m2 := mword_mul_one (x := c 7) (y := c 5) (p7.le) (p5.le) ht
  clear H
  simp only [r8114Words, r8114K, r8114Coef, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, mword_nil, ← hA, ← hCP, ← hCQ]
  push_cast
  linear_combination m0 + m1 + m2

/-- **The term `T(8,11;4)` without the pole `δ`.** The finite part of its `t` integral is a sum of
words in `u` glued at the roots. -/
theorem r8114_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hD : D ≠ 0)
    (hN6 : h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2 ≠ 0) (hu : 0 <
      u) (hZ : u ∉ r8114Z h D k) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * (t * (1 + t) ^ 2 * (y 2 * (i1J3Alpha y + i1J3Beta y) /
        (2 * (i1J3Alpha y * i1J3Beta y) ^ 2) * i1J3T y 8 11 4))) a
      ((r8114Words.map fun w => r8114K u h D k w * (rPf u h D k 0 * r8114V h D k u (0 :: w) +
        rPf u h D k 1 * r8114V h D k u (1 :: w) + rPf u h D k 2 * r8114V h D k u (3 :: w) +
        rPf u h D k 3 * if w = [] then (lkTb h D)⁻¹ else (r8114V h D k u w - r8114V h D k u (3 ::
          w.tail)) /
          (lkTb h D - (r8114Rat h D k (w.headD 0)).val u))).sum) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ -(D * h / ((h + D) * (D + k))) ∧ u ≠ -((h * D ^
      2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) / ((h + D) * (D + k) * k))
      ∧ u ≠ 1 ∧ u ≠ h * k / ((h + D) * (D + k)) := by
    simpa [r8114Z, hu] using hZ
  have H := r_value (T := r8114Tab) (c := fun i => (r8114Rat h D k i).val) (d := 4) (m := 3) hh hH
    hG hk
    hD hu (fun w hw => r8114_fib hh hH hG hk hD hN6 hu hZ hw) ha (fun i hi hd => ?_) (by sl_unfold
      [r8114Rat]) (by sl_unfold [r8114Rat])
    (by sl_unfold [r8114Rat, lkTb]) (by decide) (r8114K u h D k) r8114Words (by unfold PvOk; decide)
    ?_ (fun t ht => r8114_words hh hH hG hk hu hZ ht)
  · exact H
  · simp only [r8114Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [r8114Rat]; positivity)
  · have e0 : ∀ w ∈ r8114Words, ∀ x ∈ w.head?, x = 1 ∨ x = 2 ∨ x = 5 ∨ x = 6 := by decide
    intro w hw x hx
    rcases e0 w hw x hx with rfl | rfl | rfl | rfl
    · intro e0
      have e : (r8114Rat h D k 1).val u - lkTb h D = -(D / h) := by
        sl_unfold [r8114Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (r8114Rat h D k 2).val u - lkTb h D = -((h + D) * (D + k) / (h * (h + (D + k)))) :=
        by
        sl_unfold [r8114Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (r8114Rat h D k 5).val u - lkTb h D = -((D * h + u * ((h + D) * (D + k))) / (h * (h
        + u * (D + k)))) := by
        sl_unfold [r8114Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      obtain ⟨E0, hE0⟩ : ∃ E, E = D * h + u * ((h + D) * (D + k)) := ⟨_, rfl⟩
      have nE0 : E0 ≠ 0 := fun e => hne.2.1 (by
        rw [hE0] at e; rw [eq_neg_iff_add_eq_zero]; field_simp; linarith)
      simp only [← hE0] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (r8114Rat h D k 6).val u - lkTb h D = -((u * ((h + D) * (D + k)) - h * k) / (h * (h
        + u * (D + k)))) := by
        sl_unfold [r8114Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
      have nE0 : E0 ≠ 0 := fun e => hne.2.2.2.2 (by
        rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
      simp only [← hE0] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))

end QED.ThreeLoopE
