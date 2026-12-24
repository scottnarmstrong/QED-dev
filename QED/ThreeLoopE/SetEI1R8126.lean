/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Gap6

/-!
# The term `T(8,12;6)` of the `t` step

`r8126_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `r8126Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def r8126Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | 3 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 4 => ⟨0, 0, [h + (D + k)], [h, D + k]⟩
  | 5 => ⟨0, 0, [(h + D) * (h + (D + k)), (h + D) * (h + (D + k))], [h * (h + D), lkQ h D k]⟩
  | _ => ⟨0, 0, [(h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k), (h + (D + k)) ^ 2 * ((h + D) * (D
      + k) + h * k)], [h * (h + D) * (k ^ 2 + (h + D) * k + (h + D) * (D + k)), (h + D) * (D + k) ^
      3 + h * (D + k) * k ^ 2 + 4 * h * (h + D) * (D + k) * k + h * (h + D) * (D + k) ^ 2 + h * (h
      + D) ^ 2 * (D + k) + h ^ 2 * k ^ 2 + h ^ 2 * (h + D) * k, (D + k) * k * lkQ h D k]⟩

/-- The table. -/
def r8126Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, []), (0, 4, [(2, -1)]), (0, 5, [(3, 1), (4, -1)]), (0, 6,
    [(3, 1), (5, -1), (4, -1)]), (1, 4, [(8, 1), (2, -1)]), (1, 5, [(9, 1), (4, -1)]), (1, 6, [(6,
    1), (10, 1), (5, -1), (4, -1)]), (2, 4, [(11, 1), (2, -1)]), (2, 5, [(11, 1), (4, -1)]), (2, 6,
    [(11, 1), (7, 1), (5, -1), (4, -1)]), (4, 5, [(0, 1), (11, 1), (2, -1), (4, -1)]), (4, 6, [(11,
    2), (2, -1), (5, -1), (4, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 3), (0, 3), (0, 4)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + r8126Root h D k m i)`. -/
noncomputable def r8126Root (h D k m : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => h / (D + k)
  | 3 => 1
  | 4 => h * (h + D) / lkQ h D k
  | 5 => (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k)
  | 6 => lk6P h D k m
  | 7 => ((h + D) * (D + k) * k + (h + D) ^ 2 * (D + k) + h * k ^ 2 + 2 * h * (h + D) * k) / (k *
      lkQ h D k)
  | 8 => -1
  | 9 => -((h + D) * (D + k) / (h * k))
  | 10 => -(lk6N h D k m)
  | _ => -(h * k / ((h + D) * (D + k)))

/-- The positive roots of the kernels. -/
noncomputable def r8126Z (h D k m : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), 1, (h + D) * (D + k) / (h * k), lk6N h D k m, h * k / ((h + D) *
    (D + k))} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def r8126Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | 3 => (h + (D + k)) / h
  | _ => (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) / (h * (h + D) * (k ^ 2 + (h + D) * k + (h
      + D) * (D + k)))

/-- A word at infinity in the letters `r8126Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def r8126V (h D k m u : ℝ) (w : List ℕ) : ℝ :=
  (fib r8126Tab w.length w).value 0 (r8126Lim h D k) fun v =>
    mwordGlues 0 ((r8126Z h D k m).sort (· ≤ ·)) (v.map (r8126Root h D k m)) u

/-- The words in `t` of `T(8,12;6)`. -/
def r8126Words : List (List ℕ) := [[], [0], [1], [4], [5], [0, 4], [1, 4], [4, 0], [4, 1], [4, 6],
    [5, 4]]

/-- Their coefficients, from the logarithms and dilogarithms of the constants. -/
def r8126Coef (lA lP lQ dP dQ : ℝ) : List ℕ → ℝ
  | [] => lA * lQ - lA * lP + dP - dQ
  | [0] => lQ - lP
  | [1] => 2 * lQ - 2 * lP
  | [4] => lA
  | [5] => -lP + lQ
  | [0, 4] => 1
  | [1, 4] => 2
  | [4, 0] => 1
  | [4, 1] => 2
  | [4, 6] => 1
  | [5, 4] => 1
  | _ => 0

/-- The constant of `a_6`. -/
noncomputable def r8126A (u h D k : ℝ) : ℝ := (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1
    + u) / ((D + k) ^ 2 * k ^ 2)

/-- The constant of `r_8 / r_6`. -/
noncomputable def r8126CP (u h D k : ℝ) : ℝ := -(k * (u * ((h + D) * (D + k)) - h * k) / ((h + (D +
    k)) * ((h + D) * (D + k) + h * k)))

/-- The constant of `r_12 / r_6`. -/
noncomputable def r8126CQ (u h D k : ℝ) : ℝ := k * (h * (h + D) + u * lkQ h D k) / ((h + (D + k)) *
    ((h + D) * (D + k) + h * k) * u)

/-- The coefficients of the words. -/
noncomputable def r8126K (u h D k : ℝ) : List ℕ → ℝ := r8126Coef (log (r8126A u h D k)) (log
    (r8126CP u h D k)) (log (r8126CQ u h D k)) (dilogI (1 - r8126CP u h D k)) (dilogI (1 - r8126CQ
    u h D k))

variable {h D k m u : ℝ}

theorem r8126_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k))
    (hu : 0 < u) (hZ : u ∉ r8126Z h D k m) {w : List ℕ} (hw : PvOk r8126Tab 3 w) :
    pvWords (fun i => (r8126Rat h D k i).val) 3 w u = r8126V h D k m u w := by
  have hQ := lkQ_pos hh hH hG
  have hP6 := lk6P_pos hh hH hG hk hm
  have hN6 := lk6N_pos hh hH hG hk hm hm2
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = 1 ∨ x = (h + D) * (D + k)
      / (h * k) ∨ x = lk6N h D k m ∨ x = h * k / ((h + D) * (D + k))) : x ∈ r8126Z h D k m := by
    simp only [r8126Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 8, _ | 9, _ | 10, _ | _ + 11, _ =>
      exact .inr (mZ (by simp only [r8126Root, neg_neg]; positivity) (by simp [r8126Root]))
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact .inl (by simp only [r8126Root]; positivity)
  · sl_unfold [r8126Rat]; field_simp; ring
  · sl_unfold [r8126Rat]; positivity
  · simp only [r8126Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [r8126Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ 1 ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ lk6N
        h D k m ∧ y ≠ h * k / ((h + D) * (D + k)) := by
      simpa [r8126Z, hy] using hyZ
    have n8 : y + -1 ≠ 0 := fun h => hne.2.1 (by linarith)
    obtain ⟨Δ9, hΔ9⟩ : ∃ Δ, Δ = y * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
    have n9 : Δ9 ≠ 0 := fun h => hne.2.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e9 : (y + -((h + D) * (D + k) / (h * k)))⁻¹ = (h * k) / Δ9 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ9]; field_simp; ring
    obtain ⟨Δ11, hΔ11⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
    have n11 : Δ11 ≠ 0 := fun h => hne.2.2.2.2 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e11 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ11 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ11]; field_simp; ring
    have g0 : SlGap (fun i y => (y + r8126Root h D k m i)⁻¹) (r8126Rat h D k) y (0, 6, [(3, 1), (5,
      -1), (4, -1)]) := by
      have r1 : (r8126Rat h D k 0).val y = 0 ∧ (r8126Rat h D k 0).val' y = 0 := by
        constructor <;> sl_unfold [r8126Rat]
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1, show r8126Rat
        h D k 6 = lk6L h D k from rfl, r8126Root]
      push_cast
      linear_combination lk6_gap_zero hh hH hG hk hy
    have g1 : SlGap (fun i y => (y + r8126Root h D k m i)⁻¹) (r8126Rat h D k) y (1, 6, [(6, 1), (10,
      1), (5, -1), (4, -1)]) := by
      have r1 : (r8126Rat h D k 1).val y = 1 ∧ (r8126Rat h D k 1).val' y = 0 := by
        constructor <;> sl_unfold [r8126Rat]
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1, show r8126Rat
        h D k 6 = lk6L h D k from rfl, r8126Root]
      push_cast
      linear_combination lk6_gap hh hH hG hk hm hm2 hy hne.2.2.2.1
    have g2 : SlGap (fun i y => (y + r8126Root h D k m i)⁻¹) (r8126Rat h D k) y (2, 6, [(11, 1), (7,
      1), (5, -1), (4, -1)]) := by
      have r1 : (r8126Rat h D k 2).val y = (h + D) / h ∧ (r8126Rat h D k 2).val' y = 0 := by
        constructor <;> sl_unfold [r8126Rat]
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1, show r8126Rat
        h D k 6 = lk6L h D k from rfl, r8126Root]
      push_cast
      linear_combination lk6_gap_tb hh hH hG hk hy hne.2.2.2.2
    have g4 : SlGap (fun i y => (y + r8126Root h D k m i)⁻¹) (r8126Rat h D k) y (4, 6, [(11, 2), (2,
      -1), (5, -1), (4, -1)]) := by
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, show r8126Rat h D
        k 4 = lk6LT h D k from rfl, show r8126Rat h D k 6 = lk6L h D k from rfl, r8126Root]
      push_cast
      linear_combination lk6_gap_T hh hH hG hk hy hne.2.2.2.2
    simp only [r8126Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, g0, ?_, ?_, g1, ?_, ?_, g2, ?_, g4⟩
    all_goals simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg]
    all_goals sl_unfold [r8126Rat, r8126Root]
    all_goals try simp only [e9, e11]
    all_goals field_simp
    all_goals subst hΔ9 hΔ11; (try simp only [lkQ]); ring1
  · simp only [r8126Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r8126Tab, r8126Lim] <;> positivity
  · simp only [r8126Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r8126Tab, r8126Rat, r8126Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

theorem r8126_c4 : (r8126Rat h D k 4).val u = (h + (D + k)) / (h + u * (D + k)) := by
  sl_unfold [r8126Rat]

theorem r8126_c5 : (r8126Rat h D k 5).val u = (h + D) * (h + (D + k)) * (1 + u) / (h * (h + D) + u
    * lkQ h D k) := by
  sl_unfold [r8126Rat]
  congr 1; ring

theorem r8126_c6 : (r8126Rat h D k 6).val u = (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1
    + u) / ((h * (h + D) + u * lkQ h D k) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k)
    * k))) := by
  sl_unfold [r8126Rat]
  congr 1 <;> first | ring1 | (simp only [lkQ]; ring1)

/-- The term as a sum of words in `t`. -/
theorem r8126_words (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ r8126Z h D k m) {t : ℝ} (ht : 0 < t) :
    i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 8 12 6 = (r8126Words.map fun w =>
      r8126K u h D k w * mword (w.map fun i => (r8126Rat h D k i).val u) t).sum := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ 1 ∧ u ≠ (h + D) * (D + k) / (h * k) ∧ u ≠ lk6N h
      D k m ∧ u ≠ h * k / ((h + D) * (D + k)) := by
    simpa [r8126Z, hu] using hZ
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have nE0 : E0 ≠ 0 := fun e => hne.2.2.2.2 (by
    rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨A, hA⟩ : ∃ C, C = r8126A u h D k := ⟨_, rfl⟩
  have nA : A ≠ 0 := by
    rw [hA, r8126A]; positivity
  obtain ⟨CP, hCP⟩ : ∃ C, C = r8126CP u h D k := ⟨_, rfl⟩
  have nCP : CP ≠ 0 := by
    rw [hCP, r8126CP]; simp only [← hE0]; exact neg_ne_zero.2 (by positivity)
  obtain ⟨CQ, hCQ⟩ : ∃ C, C = r8126CQ u h D k := ⟨_, rfl⟩
  have nCQ : CQ ≠ 0 := by
    rw [hCQ, r8126CQ]; positivity
  have mCP : 1 - CP = (h + D) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) / ((h
      + (D + k)) * ((h + D) * (D + k) + h * k)) := by
    rw [hCP, r8126CP]; field_simp; ring
  have oCP : CP ≠ 1 := fun e => by
    rw [e, sub_self] at mCP; exact absurd mCP (ne_of_lt (by positivity))
  have mCQ : 1 - CQ = (h + D) * (u * ((h + D) * (D + k)) - h * k) / ((h + (D + k)) * ((h + D) * (D
      + k) + h * k) * u) := by
    rw [hCQ, r8126CQ]; field_simp; simp only [lkQ]; ring
  have oCQ : CQ ≠ 1 := fun e => by
    rw [e, sub_self] at mCQ; simp only [← hE0] at mCQ; exact absurd mCQ.symm (by positivity)
  set c := fun i => (r8126Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, r8126Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, r8126Rat]
  have c4 : c 4 = _ := r8126_c4
  have c5 : c 5 = _ := r8126_c5
  have c6 : c 6 = _ := r8126_c6
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p4 : 0 < c 4 := by rw [c4]; positivity
  have p5 : 0 < c 5 := by rw [c5]; positivity
  have p6 : 0 < c 6 := by rw [c6]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  have a6 : (i1LastAffine y 6).1 = (t * (h * (h + D) + u * lkQ h D k) * (k ^ 2 + (h + D) * k + (h +
      D) * (D + k) + u * ((D + k) * k)) + (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 +
      u)) * (t + 1) ^ 2 * t / ((D + k) ^ 2 * k ^ 2) := by
    simp [y, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r6 : i1J3Ratio y 6 = (t * (h * (h + D) + u * lkQ h D k) * (k ^ 2 + (h + D) * k + (h + D) *
      (D + k) + u * ((D + k) * k)) + (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u)) *
      (t + 1) / ((t * (h + u * (D + k)) + (h + (D + k))) * (1 + u) * (h + (D + k)) * k ^ 2) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r8 : i1J3Ratio y 8 = -((t + 1) * (u * ((h + D) * (D + k)) - h * k) / ((t * (h + u * (D + k))
      + (h + (D + k))) * k)) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r12 : i1J3Ratio y 12 = (t + 1) * (h * (h + D) + u * lkQ h D k) / ((h + (D + k)) * k * u) :=
      by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have ea : (i1LastAffine y 6).1 = t ^ 1 * (A * linProd [(2, c 1), (1, c 6)] t) := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_ofNat]
    rw [a6, hA, r8126A, c1, c6]; field_simp
  have eP : i1J3Ratio y 8 / i1J3Ratio y 6 = CP * linProd [(-1, c 6)] t := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [r8, r6, hCP, r8126CP, c6]; field_simp
  have eQ : i1J3Ratio y 12 / i1J3Ratio y 6 = CQ * linProd [(1, c 4), (-1, c 6)] t := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [r12, r6, hCQ, r8126CQ, c4, c6]; field_simp
  have dCP : ∀ t, 0 ≤ t → 1 - CP * linProd [(-1, c 6)] t = (1 - CP) * linProd [(1, c 5), (-1, c 6)]
      t := by
    intro t ht
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [mCP, hCP, r8126CP, c5, c6]; field_simp; simp only [lkQ]; ring
  have dCQ : ∀ t, 0 ≤ t → 1 - CQ * linProd [(1, c 4), (-1, c 6)] t = (1 - CQ) * linProd [(1, c 5),
      (-1, c 6)] t := by
    intro t ht
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [mCQ, hCQ, r8126CQ, c4, c5, c6]; field_simp; simp only [lkQ]; ring
  have hi : i1J3Ratio y 6 ≠ 0 := by rw [r6]; positivity
  have H := t_split 1 ht nA ⟨nCP, nCQ⟩ ⟨oCP, oCQ⟩ [(2, c 1), (1, c 6)] [(-1, c 6)] [(1, c 4), (-1,
    c 6)] [(1, c 5), (-1, c 6)] [(1, c 5), (-1, c 6)] (by simp [p1, p6]) (by simp [p6]) (by simp
    [p4, p6]) (by simp [p5, p6]) (by simp [p5, p6]) ea eP eQ hi dCP dCQ
  refine H.trans ?_
  have m0 := mword_mul_one (x := c 6) (y := c 4) (p6.le) (p4.le) ht
  have m1 := mword_mul_one (x := c 1) (y := c 4) (p1.le) (p4.le) ht
  have m2 := mword_mul_one (x := c 0) (y := c 4) (c0.ge) (p4.le) ht
  rw [← c0]
  simp only [r8126Words, r8126K, r8126Coef, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, mword_nil, ← hA, ← hCP, ← hCQ]
  push_cast
  linear_combination m0 + (2) * m1 + m2

/-- **The term `-T(8,12;6)` without the pole `δ`.** The finite part of its `t` integral is a sum of
words in `u` glued at the roots. -/
theorem r8126_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k))
    (hD : D ≠ 0) (hu : 0 < u) (hZ : u ∉ r8126Z h D k m) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * (t * (1 + t) ^ 2 * -(y 2 * (i1J3Alpha y + i1J3Beta y) /
        (2 * (i1J3Alpha y * i1J3Beta y) ^ 2) * i1J3T y 8 12 6))) a
      (-(r8126Words.map fun w => r8126K u h D k w * (rPf u h D k 0 * r8126V h D k m u (0 :: w) +
        rPf u h D k 1 * r8126V h D k m u (1 :: w) + rPf u h D k 2 * r8126V h D k m u (2 :: w) +
        rPf u h D k 3 * if w = [] then (lkTb h D)⁻¹ else (r8126V h D k m u w - r8126V h D k m u (2
          :: w.tail)) /
          (lkTb h D - (r8126Rat h D k (w.headD 0)).val u))).sum) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ 1 ∧ u ≠ (h + D) * (D + k) / (h * k) ∧ u ≠ lk6N h
      D k m ∧ u ≠ h * k / ((h + D) * (D + k)) := by
    simpa [r8126Z, hu] using hZ
  have H := r_value (T := r8126Tab) (c := fun i => (r8126Rat h D k i).val) (d := 3) (m := 2) hh hH
    hG hk
    hD hu (fun w hw => r8126_fib hh hH hG hk hm hm2 hu hZ hw) ha (fun i hi hd => ?_) (by sl_unfold
      [r8126Rat]) (by sl_unfold [r8126Rat])
    (by sl_unfold [r8126Rat, lkTb]) (by decide) (r8126K u h D k) r8126Words (by unfold PvOk; decide)
    ?_ (fun t ht => r8126_words hh hH hG hk hu hZ ht)
  · exact (hasPVFP_neg H).congr (b := 0) ha fun t _ _ _ => by ring
  · simp only [r8126Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [r8126Rat]; positivity)
  · have e0 : ∀ w ∈ r8126Words, ∀ x ∈ w.head?, x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 5 := by decide
    intro w hw x hx
    rcases e0 w hw x hx with rfl | rfl | rfl | rfl
    · sl_unfold [r8126Rat]; exact (by unfold lkTb; positivity : 0 < lkTb h D).ne
    · intro e0
      have e : (r8126Rat h D k 1).val u - lkTb h D = -(D / h) := by
        sl_unfold [r8126Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (r8126Rat h D k 4).val u - lkTb h D = -((u * ((h + D) * (D + k)) - h * k) / (h * (h
        + u * (D + k)))) := by
        sl_unfold [r8126Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
      have nE0 : E0 ≠ 0 := fun e => hne.2.2.2.2 (by
        rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
      simp only [← hE0] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (r8126Rat h D k 5).val u - lkTb h D = -((h + D) * (u * ((h + D) * (D + k)) - h * k)
        / (h * (h * (h + D) + u * lkQ h D k))) := by
        sl_unfold [r8126Rat, lkTb]; field_simp; simp only [lkQ]; ring
      rw [e0, sub_self] at e
      obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
      have nE0 : E0 ≠ 0 := fun e => hne.2.2.2.2 (by
        rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
      simp only [← hE0] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))

end QED.ThreeLoopE
