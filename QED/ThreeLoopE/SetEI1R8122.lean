/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1PoleTerm

/-!
# The term `T(8,12;2)` of the `t` step

`r8122_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `r8122Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def r8122Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | 3 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 4 => ⟨0, 0, [h + (D + k)], [h, D + k]⟩
  | 5 => ⟨0, 0, [h + (D + k), D + k], [h, D + k]⟩
  | 6 => ⟨0, 0, [h + (D + k), h + (D + k)], [h, h + (D + k)]⟩
  | 7 => ⟨0, 0, [(h + D) * (h + (D + k)), (h + D) * (h + (D + k))], [h * (h + D), lkQ h D k]⟩
  | _ => ⟨0, 0, [lkQ h D k, lkQ h D k], [h * (h + D), lkQ h D k]⟩

/-- The table. -/
def r8122Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, []), (0, 4, [(2, -1)]), (0, 5, [(3, 1), (2, -1)]), (0, 6,
    [(4, 1), (5, -1)]), (0, 7, [(4, 1), (6, -1)]), (0, 8, [(4, 1), (6, -1)]), (1, 4, [(7, 1), (2,
    -1)]), (1, 5, [(2, -1)]), (1, 6, [(5, -1)]), (1, 7, [(8, 1), (6, -1)]), (1, 8, [(6, -1)]), (2,
    4, [(9, 1), (2, -1)]), (2, 5, [(10, 1), (2, -1)]), (2, 6, [(11, 1), (5, -1)]), (2, 7, [(9, 1),
    (6, -1)]), (2, 8, [(12, 1), (6, -1)]), (4, 5, [(0, 1), (2, -1)]), (4, 6, [(0, 2), (2, -1), (5,
    -1)]), (4, 7, [(0, 1), (9, 1), (2, -1), (6, -1)]), (5, 6, [(0, 1), (2, -1), (5, -1)]), (5, 8,
    [(9, 1), (2, -1), (6, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 4)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + r8122Root h D k i)`. -/
noncomputable def r8122Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => h / (D + k)
  | 3 => (h + (D + k)) / (D + k)
  | 4 => 1
  | 5 => h / (h + (D + k))
  | 6 => h * (h + D) / lkQ h D k
  | 7 => -1
  | 8 => -((h + D) * (D + k) / (h * k))
  | 9 => -(h * k / ((h + D) * (D + k)))
  | 10 => -(h * k / (D * (D + k)))
  | 11 => -(h * k / (D * (h + (D + k))))
  | _ => -(h * k * ((h + D) + h) / (D * lkQ h D k))

/-- The positive roots of the kernels. -/
noncomputable def r8122Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), 1, (h + D) * (D + k) / (h * k), h * k / ((h + D) * (D + k)), h * k
    / (D * (D + k)), h * k / (D * (h + (D + k))), h * k * ((h + D) + h) / (D * lkQ h D k)} : Finset
    ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def r8122Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | 3 => (h + (D + k)) / h
  | _ => lkQ h D k / (h * (h + D))

/-- A word at infinity in the letters `r8122Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def r8122V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib r8122Tab w.length w).value 0 (r8122Lim h D k) fun v =>
    mwordGlues 0 ((r8122Z h D k).sort (· ≤ ·)) (v.map (r8122Root h D k)) u

/-- The words in `t` of `T(8,12;2)`. -/
def r8122Words : List (List ℕ) := [[], [0], [1], [4], [5], [7], [0, 4], [1, 4], [4, 0], [4, 1], [4,
    4], [4, 6], [5, 4], [5, 6], [5, 8], [7, 4]]

/-- Their coefficients, from the logarithms and dilogarithms of the constants. -/
def r8122Coef (lA lP lQ dP dQ : ℝ) : List ℕ → ℝ
  | [] => lA * lQ - lA * lP + dP - dQ
  | [0] => lQ - lP
  | [1] => lQ - lP
  | [4] => lA + lP
  | [5] => -lP
  | [7] => -lP + lQ
  | [0, 4] => 1
  | [1, 4] => 1
  | [4, 0] => 1
  | [4, 1] => 1
  | [4, 4] => -1
  | [4, 6] => 1
  | [5, 4] => 1
  | [5, 6] => -1
  | [5, 8] => 1
  | [7, 4] => 1
  | _ => 0

/-- The constant of `a_2`. -/
noncomputable def r8122A (u h D k : ℝ) : ℝ := lkQ h D k * (1 + u) / ((D + k) * k)

/-- The constant of `r_8 / r_2`. -/
noncomputable def r8122CP (u h D k : ℝ) : ℝ := -((u * ((h + D) * (D + k)) - h * k) / (lkQ h D k))

/-- The constant of `r_12 / r_2`. -/
noncomputable def r8122CQ (u h D k : ℝ) : ℝ := (h * (h + D) + u * lkQ h D k) / (lkQ h D k * u)

/-- The coefficients of the words. -/
noncomputable def r8122K (u h D k : ℝ) : List ℕ → ℝ := r8122Coef (log (r8122A u h D k)) (log
    (r8122CP u h D k)) (log (r8122CQ u h D k)) (dilogI (1 - r8122CP u h D k)) (dilogI (1 - r8122CQ
    u h D k))

variable {h D k u : ℝ}

theorem r8122_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (hZ : u ∉ r8122Z h D k) {w : List ℕ} (hw : PvOk r8122Tab 3 w) :
    pvWords (fun i => (r8122Rat h D k i).val) 3 w u = r8122V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = 1 ∨ x = (h + D) * (D + k)
      / (h * k) ∨ x = h * k / ((h + D) * (D + k)) ∨ x = h * k / (D * (D + k)) ∨ x = h * k / (D * (h
      + (D + k))) ∨ x = h * k * ((h + D) + h) / (D * lkQ h D k)) : x ∈ r8122Z h D k := by
    simp only [r8122Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 7, _ | 8, _ | 9, _ =>
      exact .inr (mZ (by simp only [r8122Root, neg_neg]; positivity) (by simp [r8122Root]))
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact .inl (by simp only [r8122Root]; positivity)
    | 10, _ =>
      rcases hD.lt_or_gt with h' | h'
      · exact .inl (by simp only [r8122Root]; exact neg_pos.2 (div_neg_of_pos_of_neg (by positivity)
          (mul_neg_of_neg_of_pos h' (by positivity))))
      · exact .inr (mZ (by simp only [r8122Root, neg_neg]; positivity) (by simp [r8122Root]))
    | 11, _ =>
      rcases hD.lt_or_gt with h' | h'
      · exact .inl (by simp only [r8122Root]; exact neg_pos.2 (div_neg_of_pos_of_neg (by positivity)
          (mul_neg_of_neg_of_pos h' (by positivity))))
      · exact .inr (mZ (by simp only [r8122Root, neg_neg]; positivity) (by simp [r8122Root]))
    | _ + 12, _ =>
      rcases hD.lt_or_gt with h' | h'
      · exact .inl (by simp only [r8122Root]; exact neg_pos.2 (div_neg_of_pos_of_neg (by positivity)
          (mul_neg_of_neg_of_pos h' (by positivity))))
      · exact .inr (mZ (by simp only [r8122Root, neg_neg]; positivity) (by simp [r8122Root]))
  · sl_unfold [r8122Rat]; field_simp; ring
  · sl_unfold [r8122Rat]; positivity
  · simp only [r8122Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [r8122Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ 1 ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ h *
        k / ((h + D) * (D + k)) ∧ y ≠ h * k / (D * (D + k)) ∧ y ≠ h * k / (D * (h + (D + k))) ∧ y ≠
        h * k * ((h + D) + h) / (D * lkQ h D k) := by
      simpa [r8122Z, hy] using hyZ
    have n7 : y + -1 ≠ 0 := fun h => hne.2.1 (by linarith)
    obtain ⟨Δ8, hΔ8⟩ : ∃ Δ, Δ = y * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
    have n8 : Δ8 ≠ 0 := fun h => hne.2.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e8 : (y + -((h + D) * (D + k) / (h * k)))⁻¹ = (h * k) / Δ8 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ8]; field_simp; ring
    obtain ⟨Δ9, hΔ9⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
    have n9 : Δ9 ≠ 0 := fun h => hne.2.2.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e9 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ9 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ9]; field_simp; ring
    obtain ⟨Δ10, hΔ10⟩ : ∃ Δ, Δ = y * (D * (D + k)) - h * k := ⟨_, rfl⟩
    have n10 : Δ10 ≠ 0 := fun h => hne.2.2.2.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e10 : (y + -(h * k / (D * (D + k))))⁻¹ = (D * (D + k)) / Δ10 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ10]; field_simp; ring
    obtain ⟨Δ11, hΔ11⟩ : ∃ Δ, Δ = y * (D * (h + (D + k))) - h * k := ⟨_, rfl⟩
    have n11 : Δ11 ≠ 0 := fun h => hne.2.2.2.2.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e11 : (y + -(h * k / (D * (h + (D + k)))))⁻¹ = (D * (h + (D + k))) / Δ11 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ11]; field_simp; ring
    obtain ⟨Δ12, hΔ12⟩ : ∃ Δ, Δ = y * (D * lkQ h D k) - h * k * ((h + D) + h) := ⟨_, rfl⟩
    have n12 : Δ12 ≠ 0 := fun h => hne.2.2.2.2.2.2 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e12 : (y + -(h * k * ((h + D) + h) / (D * lkQ h D k)))⁻¹ = (D * lkQ h D k) / Δ12 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ12]; field_simp; ring
    simp only [r8122Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg] <;> sl_unfold [r8122Rat, r8122Root] <;>
      (try simp only [e8, e9, e10, e11, e12]) <;> field_simp
    all_goals subst hΔ8 hΔ9 hΔ10 hΔ11 hΔ12; (try simp only [lkQ]); ring1
  · simp only [r8122Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r8122Tab, r8122Lim] <;> positivity
  · simp only [r8122Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r8122Tab, r8122Rat, r8122Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- The term as a sum of words in `t`. -/
theorem r8122_words (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ r8122Z h D k) {t : ℝ} (ht : 0 < t) :
    i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 8 12 2 = (r8122Words.map fun w =>
      r8122K u h D k w * mword (w.map fun i => (r8122Rat h D k i).val u) t).sum := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ 1 ∧ u ≠ (h + D) * (D + k) / (h * k) ∧ u ≠ h * k
      / ((h + D) * (D + k)) ∧ u ≠ h * k / (D * (D + k)) ∧ u ≠ h * k / (D * (h + (D + k))) ∧ u ≠ h *
      k * ((h + D) + h) / (D * lkQ h D k) := by
    simpa [r8122Z, hu] using hZ
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have nE0 : E0 ≠ 0 := fun e => hne.2.2.2.1 (by
    rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨A, hA⟩ : ∃ C, C = r8122A u h D k := ⟨_, rfl⟩
  have nA : A ≠ 0 := by
    rw [hA, r8122A]; positivity
  obtain ⟨CP, hCP⟩ : ∃ C, C = r8122CP u h D k := ⟨_, rfl⟩
  have nCP : CP ≠ 0 := by
    rw [hCP, r8122CP]; simp only [← hE0]; exact neg_ne_zero.2 (by positivity)
  obtain ⟨CQ, hCQ⟩ : ∃ C, C = r8122CQ u h D k := ⟨_, rfl⟩
  have nCQ : CQ ≠ 0 := by
    rw [hCQ, r8122CQ]; positivity
  have mCP : 1 - CP = (h + D) * (h + (D + k) + u * (D + k)) / (lkQ h D k) := by
    rw [hCP, r8122CP]; field_simp; simp only [lkQ]; ring
  have oCP : CP ≠ 1 := fun e => by
    rw [e, sub_self] at mCP; exact absurd mCP (ne_of_lt (by positivity))
  have mCQ : 1 - CQ = -(h * (h + D) / (lkQ h D k * u)) := by
    rw [hCQ, r8122CQ]; field_simp; simp only [lkQ]; ring
  have oCQ : CQ ≠ 1 := fun e => by
    rw [e, sub_self] at mCQ; exact absurd mCQ (neg_ne_zero.2 (by positivity)).symm
  set c := fun i => (r8122Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, r8122Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, r8122Rat]
  have c4 : c 4 = (h + (D + k)) / (h + u * (D + k)) := by sl_unfold [hc, r8122Rat]
  have c5 : c 5 = (h + (D + k) + u * (D + k)) / (h + u * (D + k)) := by sl_unfold [hc, r8122Rat]
  have c6 : c 6 = (h + (D + k)) * (1 + u) / (h + u * (h + (D + k))) := by
    sl_unfold [hc, r8122Rat]
    congr 1; ring
  have c7 : c 7 = (h + D) * (h + (D + k)) * (1 + u) / (h * (h + D) + u * lkQ h D k) := by
    sl_unfold [hc, r8122Rat]
    congr 1; ring
  have c8 : c 8 = lkQ h D k * (1 + u) / (h * (h + D) + u * lkQ h D k) := by
    sl_unfold [hc, r8122Rat]
    congr 1; ring
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p4 : 0 < c 4 := by rw [c4]; positivity
  have p5 : 0 < c 5 := by rw [c5]; positivity
  have p6 : 0 < c 6 := by rw [c6]; positivity
  have p7 : 0 < c 7 := by rw [c7]; positivity
  have p8 : 0 < c 8 := by rw [c8]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  have a2 : (i1LastAffine y 2).1 = (t * (h * (h + D) + u * lkQ h D k) + lkQ h D k * (1 + u)) * (t +
      1) * t / ((D + k) * k) := by
    simp [y, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r2 : i1J3Ratio y 2 = (t * (h * (h + D) + u * lkQ h D k) + lkQ h D k * (1 + u)) * (t + 1) /
      ((t * (h + u * (h + (D + k))) + (h + (D + k)) * (1 + u)) * k) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r8 : i1J3Ratio y 8 = -((t + 1) * (u * ((h + D) * (D + k)) - h * k) / ((t * (h + u * (D + k))
      + (h + (D + k))) * k)) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r12 : i1J3Ratio y 12 = (t + 1) * (h * (h + D) + u * lkQ h D k) / ((h + (D + k)) * k * u) :=
      by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have ea : (i1LastAffine y 2).1 = t ^ 1 * (A * linProd [(1, c 1), (1, c 8)] t) := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one]
    rw [a2, hA, r8122A, c1, c8]; field_simp
  have eP : i1J3Ratio y 8 / i1J3Ratio y 2 = CP * linProd [(-1, c 4), (1, c 6), (-1, c 8)] t := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [r8, r2, hCP, r8122CP, c4, c6, c8]; field_simp
  have eQ : i1J3Ratio y 12 / i1J3Ratio y 2 = CQ * linProd [(1, c 6), (-1, c 8)] t := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [r12, r2, hCQ, r8122CQ, c6, c8]; field_simp
  have dCP : ∀ t, 0 ≤ t → 1 - CP * linProd [(-1, c 4), (1, c 6), (-1, c 8)] t = (1 - CP) * linProd
      [(-1, c 4), (1, c 5), (1, c 7), (-1, c 8)] t := by
    intro t ht
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [mCP, hCP, r8122CP, c4, c5, c6, c7, c8]; field_simp; simp only [lkQ]; ring
  have dCQ : ∀ t, 0 ≤ t → 1 - CQ * linProd [(1, c 6), (-1, c 8)] t = (1 - CQ) * linProd [(1, c 7),
      (-1, c 8)] t := by
    intro t ht
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [mCQ, hCQ, r8122CQ, c6, c7, c8]; field_simp; simp only [lkQ]; ring
  have hi : i1J3Ratio y 2 ≠ 0 := by rw [r2]; positivity
  have H := t_split 1 ht nA ⟨nCP, nCQ⟩ ⟨oCP, oCQ⟩ [(1, c 1), (1, c 8)] [(-1, c 4), (1, c 6), (-1, c
    8)] [(1, c 6), (-1, c 8)] [(-1, c 4), (1, c 5), (1, c 7), (-1, c 8)] [(1, c 7), (-1, c 8)] (by
    simp [p1, p8]) (by simp [p4, p6, p8]) (by simp [p6, p8]) (by simp [p4, p5, p7, p8]) (by simp
    [p7, p8]) ea eP eQ hi dCP dCQ
  refine H.trans ?_
  have m0 := mword_mul_one (x := c 1) (y := c 4) (p1.le) (p4.le) ht
  have m1 := mword_mul_one (x := c 8) (y := c 4) (p8.le) (p4.le) ht
  have m2 := mword_mul_one (x := c 0) (y := c 4) (c0.ge) (p4.le) ht
  rw [← c0]
  simp only [r8122Words, r8122K, r8122Coef, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, mword_nil, ← hA, ← hCP, ← hCQ]
  push_cast
  linear_combination m0 + m1 + m2

/-- **The term `T(8,12;2)` without the pole `δ`.** The finite part of its `t` integral is a sum of
words in `u` glued at the roots. -/
theorem r8122_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hD : D ≠ 0) (hu : 0 < u) (hZ : u ∉ r8122Z h D k) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * (t * (1 + t) ^ 2 * (y 2 * (i1J3Alpha y + i1J3Beta y) /
        (2 * (i1J3Alpha y * i1J3Beta y) ^ 2) * i1J3T y 8 12 2))) a
      ((r8122Words.map fun w => r8122K u h D k w * (rPf u h D k 0 * r8122V h D k u (0 :: w) +
        rPf u h D k 1 * r8122V h D k u (1 :: w) + rPf u h D k 2 * r8122V h D k u (2 :: w) +
        rPf u h D k 3 * if w = [] then (lkTb h D)⁻¹ else (r8122V h D k u w - r8122V h D k u (2 ::
          w.tail)) /
          (lkTb h D - (r8122Rat h D k (w.headD 0)).val u))).sum) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ 1 ∧ u ≠ (h + D) * (D + k) / (h * k) ∧ u ≠ h * k
      / ((h + D) * (D + k)) ∧ u ≠ h * k / (D * (D + k)) ∧ u ≠ h * k / (D * (h + (D + k))) ∧ u ≠ h *
      k * ((h + D) + h) / (D * lkQ h D k) := by
    simpa [r8122Z, hu] using hZ
  have H := r_value (T := r8122Tab) (c := fun i => (r8122Rat h D k i).val) (d := 3) (m := 2) hh hH
    hG hk
    hD hu (fun w hw => r8122_fib hh hH hG hk hD hu hZ hw) ha (fun i hi hd => ?_) (by sl_unfold
      [r8122Rat]) (by sl_unfold [r8122Rat])
    (by sl_unfold [r8122Rat, lkTb]) (by decide) (r8122K u h D k) r8122Words (by unfold PvOk; decide)
    ?_ (fun t ht => r8122_words hh hH hG hk hu hZ ht)
  · exact H
  · simp only [r8122Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [r8122Rat]; positivity)
  · have e0 : ∀ w ∈ r8122Words, ∀ x ∈ w.head?, x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 5 ∨ x = 7 := by decide
    intro w hw x hx
    rcases e0 w hw x hx with rfl | rfl | rfl | rfl | rfl
    · sl_unfold [r8122Rat]; exact (by unfold lkTb; positivity : 0 < lkTb h D).ne
    · intro e0
      have e : (r8122Rat h D k 1).val u - lkTb h D = -(D / h) := by
        sl_unfold [r8122Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (r8122Rat h D k 4).val u - lkTb h D = -((u * ((h + D) * (D + k)) - h * k) / (h * (h
        + u * (D + k)))) := by
        sl_unfold [r8122Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
      have nE0 : E0 ≠ 0 := fun e => hne.2.2.2.1 (by
        rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
      simp only [← hE0] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (r8122Rat h D k 5).val u - lkTb h D = -((u * (D * (D + k)) - h * k) / (h * (h + u *
        (D + k)))) := by
        sl_unfold [r8122Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      obtain ⟨E0, hE0⟩ : ∃ E, E = u * (D * (D + k)) - h * k := ⟨_, rfl⟩
      have nE0 : E0 ≠ 0 := fun e => hne.2.2.2.2.1 (by
        rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
      simp only [← hE0] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (r8122Rat h D k 7).val u - lkTb h D = -((h + D) * (u * ((h + D) * (D + k)) - h * k)
        / (h * (h * (h + D) + u * lkQ h D k))) := by
        sl_unfold [r8122Rat, lkTb]; field_simp; simp only [lkQ]; ring
      rw [e0, sub_self] at e
      obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
      have nE0 : E0 ≠ 0 := fun e => hne.2.2.2.1 (by
        rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
      simp only [← hE0] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))

end QED.ThreeLoopE
