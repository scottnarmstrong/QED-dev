/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Gap6

/-!
# The term `N(13;6)` of the `t` step

`n136_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `n136Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def n136Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | 3 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 4 => ⟨0, 0, [(h + (D + k)) * ((h + D) * (D + k) + h * k)], [h * (k ^ 2 + (h + D) * k + (h + D)
      * (D + k)), h * (D + k) * k]⟩
  | _ => ⟨0, 0, [(h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k), (h + (D + k)) ^ 2 * ((h + D) * (D
      + k) + h * k)], [h * (h + D) * (k ^ 2 + (h + D) * k + (h + D) * (D + k)), (h + D) * (D + k) ^
      3 + h * (D + k) * k ^ 2 + 4 * h * (h + D) * (D + k) * k + h * (h + D) * (D + k) ^ 2 + h * (h
      + D) ^ 2 * (D + k) + h ^ 2 * k ^ 2 + h ^ 2 * (h + D) * k, (D + k) * k * lkQ h D k]⟩

/-- The table. -/
def n136Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, []), (0, 4, [(2, -1)]), (0, 5, [(3, 1), (2, -1), (4,
    -1)]), (1, 4, [(7, 1), (2, -1)]), (1, 5, [(5, 1), (8, 1), (2, -1), (4, -1)]), (2, 4, [(9, 1),
    (2, -1)]), (2, 5, [(9, 1), (6, 1), (2, -1), (4, -1)]), (4, 5, [(9, 1), (2, -1), (4, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + n136Root h D k m i)`. -/
noncomputable def n136Root (h D k m : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k)
  | 3 => 1
  | 4 => h * (h + D) / lkQ h D k
  | 5 => lk6P h D k m
  | 6 => ((h + D) * (D + k) * k + (h + D) ^ 2 * (D + k) + h * k ^ 2 + 2 * h * (h + D) * k) / (k *
      lkQ h D k)
  | 7 => -((h + D) * (D + k) / (h * k))
  | 8 => -(lk6N h D k m)
  | _ => -(h * k / ((h + D) * (D + k)))

/-- The positive roots of the kernels. -/
noncomputable def n136Z (h D k m : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), (h + D) * (D + k) / (h * k), lk6N h D k m, h * k / ((h + D) * (D +
    k))} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def n136Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | 3 => (h + (D + k)) / h
  | 4 => (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 + (h + D) * k + (h + D) * (D +
      k)))
  | _ => (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) / (h * (h + D) * (k ^ 2 + (h + D) * k + (h
      + D) * (D + k)))

/-- A word at infinity in the letters `n136Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def n136V (h D k m u : ℝ) (w : List ℕ) : ℝ :=
  (fib n136Tab w.length w).value 0 (n136Lim h D k) fun v =>
    mwordGlues 0 ((n136Z h D k m).sort (· ≤ ·)) (v.map (n136Root h D k m)) u

/-- The poles of the prefactor of `log a_6`. -/
noncomputable def n136Pole1 (u h D k : ℝ) : List (ℝ × ℕ) := [((D + k) ^ 3 * k ^ 2 / (2 * D * (h +
    (D + k)) ^ 2 * (u * (h * k) - (h + D) * (D + k))), 1), (-((h + D) * (D + k) ^ 4 * k / (2 * D *
    h * (h + (D + k)) ^ 2 * (u * ((h + D) * (D + k)) - h * k))), 2), (-((D + k) ^ 3 * k * ((h + D)
    * (D + k) + h * k) / (2 * h * (h + (D + k)) * (u * ((h + D) * (D + k)) - h * k) * (u * (h * k)
    - (h + D) * (D + k)))), 4)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n136Log1 (u h D k : ℝ) : List ℕ → ℝ
  | [] => log ((h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u) / ((D + k) ^ 2 * k ^ 2))
  | [0] => 1
  | [1] => 2
  | [5] => 1
  | _ => 0

/-- The poles of the prefactor of `log (r_13 / r_6)`. -/
noncomputable def n136Pole2 (u h D k : ℝ) : List (ℝ × ℕ) := [(-((D + k) ^ 4 * k ^ 2 * (1 + u) / (2
    * D * (h + (D + k)) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) * (u * ((h
    + D) * (D + k)) - h * k))), 1), ((D + k) ^ 4 * k ^ 2 * (1 + u) / (2 * D * (h + (D + k)) * (k ^
    2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) * (u * ((h + D) * (D + k)) - h * k)),
    2)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n136Log2 : List ℕ → ℝ
  | [4] => 1
  | [5] => -1
  | _ => 0

variable {h D k m u : ℝ}

theorem n136_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k))
    (hu : 0 < u) (hZ : u ∉ n136Z h D k m) {w : List ℕ} (hw : PvOk n136Tab 3 w) :
    pvWords (fun i => (n136Rat h D k i).val) 3 w u = n136V h D k m u w := by
  have hQ := lkQ_pos hh hH hG
  have hP6 := lk6P_pos hh hH hG hk hm
  have hN6 := lk6N_pos hh hH hG hk hm hm2
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = (h + D) * (D + k) / (h *
      k) ∨ x = lk6N h D k m ∨ x = h * k / ((h + D) * (D + k))) : x ∈ n136Z h D k m := by
    simp only [n136Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 7, _ | 8, _ | _ + 9, _ =>
      exact .inr (mZ (by simp only [n136Root, neg_neg]; positivity) (by simp [n136Root]))
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact .inl (by simp only [n136Root]; positivity)
  · sl_unfold [n136Rat]; field_simp; ring
  · sl_unfold [n136Rat]; positivity
  · simp only [n136Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [n136Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ lk6N h D k m
        ∧ y ≠ h * k / ((h + D) * (D + k)) := by
      simpa [n136Z, hy] using hyZ
    obtain ⟨Δ7, hΔ7⟩ : ∃ Δ, Δ = y * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
    have n7 : Δ7 ≠ 0 := fun h => hne.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e7 : (y + -((h + D) * (D + k) / (h * k)))⁻¹ = (h * k) / Δ7 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ7]; field_simp; ring
    obtain ⟨Δ9, hΔ9⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
    have n9 : Δ9 ≠ 0 := fun h => hne.2.2.2 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e9 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ9 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ9]; field_simp; ring
    have g0 : SlGap (fun i y => (y + n136Root h D k m i)⁻¹) (n136Rat h D k) y (0, 5, [(3, 1), (2,
      -1), (4, -1)]) := by
      have r1 : (n136Rat h D k 0).val y = 0 ∧ (n136Rat h D k 0).val' y = 0 := by
        constructor <;> sl_unfold [n136Rat]
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1, show n136Rat
        h D k 5 = lk6L h D k from rfl, n136Root]
      push_cast
      linear_combination lk6_gap_zero hh hH hG hk hy
    have g1 : SlGap (fun i y => (y + n136Root h D k m i)⁻¹) (n136Rat h D k) y (1, 5, [(5, 1), (8,
      1),
      (2, -1), (4, -1)]) := by
      have r1 : (n136Rat h D k 1).val y = 1 ∧ (n136Rat h D k 1).val' y = 0 := by
        constructor <;> sl_unfold [n136Rat]
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1, show n136Rat
        h D k 5 = lk6L h D k from rfl, n136Root]
      push_cast
      linear_combination lk6_gap hh hH hG hk hm hm2 hy hne.2.2.1
    have g2 : SlGap (fun i y => (y + n136Root h D k m i)⁻¹) (n136Rat h D k) y (2, 5, [(9, 1), (6,
      1),
      (2, -1), (4, -1)]) := by
      have r1 : (n136Rat h D k 2).val y = (h + D) / h ∧ (n136Rat h D k 2).val' y = 0 := by
        constructor <;> sl_unfold [n136Rat]
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1, show n136Rat
        h D k 5 = lk6L h D k from rfl, n136Root]
      push_cast
      linear_combination lk6_gap_tb hh hH hG hk hy hne.2.2.2
    have g4 : SlGap (fun i y => (y + n136Root h D k m i)⁻¹) (n136Rat h D k) y (4, 5, [(9, 1), (2,
      -1), (4, -1)]) := by
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, show n136Rat h D
        k 4 = lk6LS h D k from rfl, show n136Rat h D k 5 = lk6L h D k from rfl, n136Root]
      push_cast
      linear_combination lk6_gap_S hh hH hG hk hy hne.2.2.2
    simp only [n136Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, g0, ?_, g1, ?_, g2, g4⟩
    all_goals simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg]
    all_goals sl_unfold [n136Rat, n136Root]
    all_goals try simp only [e7, e9]
    all_goals field_simp
    all_goals subst hΔ7 hΔ9; ring1
  · simp only [n136Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n136Tab, n136Lim] <;> positivity
  · simp only [n136Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n136Tab, n136Rat, n136Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

theorem n136_c2 : (n136Rat h D k 2).val u = (h + D) / h := by
  sl_unfold [n136Rat]

theorem n136_c4 : (n136Rat h D k 4).val u = (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^
    2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k))) := by
  sl_unfold [n136Rat]
  congr 1; ring

theorem n136_c5 : (n136Rat h D k 5).val u = (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 +
    u) / ((h * (h + D) + u * lkQ h D k) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) *
    k))) := by
  sl_unfold [n136Rat]
  congr 1 <;> first | ring1 | (simp only [lkQ]; ring1)

variable {t : ℝ}

theorem n136_a6 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (ht : 0 <
    t) :
    (i1LastAffine (i1UChart (h / (D + k)) ((h + D) / k) t u) 6).1 = (t * (h * (h + D) + u * lkQ h D
      k) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) + (h + (D + k)) ^ 2 * ((h
      + D) * (D + k) + h * k) * (1 + u)) * (t + 1) ^ 2 * t / ((D + k) ^ 2 * k ^ 2) := by
  have hQ := lkQ_pos hh hH hG
  simp [i1LastAffine, i1UChart, lkQ]; field_simp; ring

theorem n136_r6 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u) (ht : 0 <
    t) :
    i1J3Ratio (i1UChart (h / (D + k)) ((h + D) / k) t u) 6 = (t * (h * (h + D) + u * lkQ h D k) *
      (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) + (h + (D + k)) ^ 2 * ((h + D)
      * (D + k) + h * k) * (1 + u)) * (t + 1) / ((t * (h + u * (D + k)) + (h + (D + k))) * (1 + u)
      * (h + (D + k)) * k ^ 2) := by
  have hQ := lkQ_pos hh hH hG
  simp [i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring

theorem n136_r13 (hh : 0 < h) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u) (ht : 0 <
    t) :
    i1J3Ratio (i1UChart (h / (D + k)) ((h + D) / k) t u) 13 = (t * h * (k ^ 2 + (h + D) * k + (h +
      D) * (D + k) + u * ((D + k) * k)) + (h + (D + k)) * ((h + D) * (D + k) + h * k)) * (t + 1) /
      ((t * (h + u * (D + k)) + (h + (D + k))) * k ^ 2) := by
  simp [i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring

theorem n136_rd (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u) (ht : 0 <
    t) :
    i1J3Ratio (i1UChart (h / (D + k)) ((h + D) / k) t u) 13 - i1J3Ratio (i1UChart (h / (D + k)) ((h
      + D) / k) t u) 6 = -((t + 1) * t * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) *
      k)) * (u * ((h + D) * (D + k)) - h * k) / ((t * (h + u * (D + k)) + (h + (D + k))) * (1 + u)
      * (h + (D + k)) * k ^ 2)) := by
  have hQ := lkQ_pos hh hH hG
  rw [n136_r13 hh hG hk hu ht, n136_r6 hh hH hG hk hu ht]; field_simp; simp only [lkQ]; ring

theorem n136_pole1 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0) (hu : 0
    < u) (ht : 0 < t) (nE0 : u * ((h + D) * (D + k)) - h * k ≠ 0) (nE1 : u * (h * k) - (h + D) * (D
    + k) ≠ 0) :
    t * (1 + t) ^ 2 * i1J3D (i1UChart (h / (D + k)) ((h + D) / k) t u) 3 / i1J3Ratio (i1UChart (h /
      (D + k)) ((h + D) / k) t u) 13 = ((n136Pole1 u h D k).map fun p => p.1 * (t + (n136Rat h D k
      p.2).val u)⁻¹).sum := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  rw [← hE0] at nE0
  obtain ⟨E1, hE1⟩ : ∃ E, E = u * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  rw [← hE1] at nE1
  have c1 : (n136Rat h D k 1).val u = 1 := by sl_unfold [n136Rat]
  rw [chart_d3 hh hH hG hk hu ht, n136_r13 hh hG hk hu ht]
  simp only [n136Pole1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c1, n136_c2,
    n136_c4, ← hE0, ← hE1]
  field_simp
  subst hE0 hE1; ring

theorem n136_pole2 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0) (hu : 0
    < u) (ht : 0 < t) (nE0 : u * ((h + D) * (D + k)) - h * k ≠ 0) :
    t * (1 + t) ^ 2 * i1J3D (i1UChart (h / (D + k)) ((h + D) / k) t u) 3 / (i1J3Ratio (i1UChart (h
      / (D + k)) ((h + D) / k) t u) 13 - i1J3Ratio (i1UChart (h / (D + k)) ((h + D) / k) t u) 6) =
      ((n136Pole2 u h D k).map fun p => p.1 * (t + (n136Rat h D k p.2).val u)⁻¹).sum := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  rw [← hE0] at nE0
  have c1 : (n136Rat h D k 1).val u = 1 := by sl_unfold [n136Rat]
  rw [chart_d3 hh hH hG hk hu ht, n136_rd hh hH hG hk hu ht]
  simp only [n136Pole2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c1, n136_c2, ←
    hE0]
  field_simp
  subst hE0; ring

/-- **The term `-d_3 N(13;6)`.** The finite part of its `t` integral is a sum of words in `u`. -/
theorem n136_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k))
    (hD : D ≠ 0) (hu : 0 < u) (hZ : u ∉ n136Z h D k m) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u
      t * (t * (1 + t) ^ 2 * -(i1J3D y 3 * i1J3N y 13 6))) a
      (-(([[], [0], [1], [5]].map fun w => n136Log1 u h D k w *
        ((n136Pole1 u h D k).map fun p => p.1 * n136V h D k m u (p.2 :: w)).sum).sum +
      ([[4], [5]].map fun w => n136Log2  w *
        ((n136Pole2 u h D k).map fun p => p.1 * n136V h D k m u (p.2 :: w)).sum).sum)) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ (h + D) * (D + k) / (h * k) ∧ u ≠ lk6N h D k m ∧
      u ≠ h * k / ((h + D) * (D + k)) := by
    simpa [n136Z, hu] using hZ
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have nE0 : E0 ≠ 0 := fun e => hne.2.2.2 (by
    rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨E1, hE1⟩ : ∃ E, E = u * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  have nE1 : E1 ≠ 0 := fun e => hne.2.1 (by
    rw [hE1] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨C1, hC1⟩ : ∃ C, C = (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u) / ((D + k)
      ^ 2 * k ^ 2) := ⟨_, rfl⟩
  have nC1 : C1 ≠ 0 := by
    rw [hC1]; positivity
  set c := fun i => (n136Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, n136Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, n136Rat]
  have c2 : c 2 = _ := n136_c2
  have c4 : c 4 = _ := n136_c4
  have c5 : c 5 = _ := n136_c5
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p2 : 0 < c 2 := by rw [c2]; positivity
  have p4 : 0 < c 4 := by rw [c4]; positivity
  have p5 : 0 < c 5 := by rw [c5]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  have a6 (t : ℝ) (ht : 0 < t) : (i1LastAffine (y t) 6).1 = _ := n136_a6 hh hH hG hk ht
  have r6 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 6 = _ := n136_r6 hh hH hG hk hu ht
  have r13 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 13 = _ := n136_r13 hh hG hk hu ht
  have h1 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 3 / i1J3Ratio (y t) 13 = _ :=
    n136_pole1 hh hH hG hk hD hu ht (hE0 ▸ nE0) (hE1 ▸ nE1)
  have h2 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 3 / (i1J3Ratio (y t) 13 - i1J3Ratio
    (y t) 6) = _ :=
    n136_pole2 hh hH hG hk hD hu ht (hE0 ▸ nE0)
  have h3 (t : ℝ) (ht : 0 < t) : log ((i1LastAffine (y t) 6).1) =
      ([[], [0], [1], [5]].map fun w => n136Log1 u h D k w * mword (w.map c) t).sum := by
    have e : (i1LastAffine (y t) 6).1 = t * (C1 * linProd [(2, c 1), (1, c 5)] t) := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_ofNat]
      rw [a6 t ht, hC1, c1, c5]; field_simp
    rw [e, log_mul ht.ne' (mul_ne_zero nC1 (linProd_facts (by simp [p1, p5]) ht.le).1.ne'),
      log_linProd nC1 _ (by simp [p1, p5]) ht, ← mword_zero_log]
    simp [n136Log1, hC1, c0]; ring
  have h4 (t : ℝ) (ht : 0 < t) : log (i1J3Ratio (y t) 13 / i1J3Ratio (y t) 6) =
      ([[4], [5]].map fun w => n136Log2  w * mword (w.map c) t).sum := by
    have e : i1J3Ratio (y t) 13 / i1J3Ratio (y t) 6 = 1 * linProd [(1, c 4), (-1, c 5)] t := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_one, zpow_neg]
      rw [r13 t ht, r6 t ht, c4, c5]; field_simp
    rw [e, log_linProd one_ne_zero _ (by simp [p4, p5]) ht]
    simp [n136Log2]
  have k1 : ∀ w ∈ ([[], [0], [1], [5]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n136Pole1 u h D k, PvOk n136Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [0], [1], [5]] : List (List ℕ)), 3 ∉ w ∧ PvOk n136Tab 3 (1 :: w) ∧ PvOk
      n136Tab 3 (2 :: w) ∧ PvOk n136Tab 3 (4 :: w) := by
      unfold PvOk; decide
    simpa only [n136Pole1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have k2 : ∀ w ∈ ([[4], [5]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n136Pole2 u h D k, PvOk n136Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[4], [5]] : List (List ℕ)), 3 ∉ w ∧ PvOk n136Tab 3 (1 :: w) ∧ PvOk n136Tab 3
      (2 :: w) := by
      unfold PvOk; decide
    simpa only [n136Pole2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have H := n_value (T := n136Tab) (c := fun i => (n136Rat h D k i).val) (d := 3) (u := u)
    (fun w hw => n136_fib hh hH hG hk hm hm2 hu hZ hw) ha (fun i hi hd => ?_) (Y := y) (row := 3)
      (P := 13) (i := 6)
    (n136Pole1 u h D k) (n136Pole2 u h D k) (n136Log1 u h D k) (n136Log2 ) [[], [0], [1], [5]]
      [[4], [5]]
    k1 k2 (by simp [n136Pole1]) (by simp [n136Pole2]) h1 h2 h3 h4
  · exact (hasPVFP_neg H).congr (b := 0) ha fun t _ _ _ => by ring
  · simp only [n136Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [n136Rat]; positivity)

end QED.ThreeLoopE
