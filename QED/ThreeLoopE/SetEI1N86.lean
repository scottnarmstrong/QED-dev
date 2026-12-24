/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Gap6

/-!
# The term `N(8;6)` of the `t` step

`n86_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at the
roots `n86Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def n86Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | 3 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 4 => ⟨0, 0, [(h + D) * (h + (D + k)), (h + D) * (h + (D + k))], [h * (h + D), lkQ h D k]⟩
  | _ => ⟨0, 0, [(h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k), (h + (D + k)) ^ 2 * ((h + D) * (D
      + k) + h * k)], [h * (h + D) * (k ^ 2 + (h + D) * k + (h + D) * (D + k)), (h + D) * (D + k) ^
      3 + h * (D + k) * k ^ 2 + 4 * h * (h + D) * (D + k) * k + h * (h + D) * (D + k) ^ 2 + h * (h
      + D) ^ 2 * (D + k) + h ^ 2 * k ^ 2 + h ^ 2 * (h + D) * k, (D + k) * k * lkQ h D k]⟩

/-- The table. -/
def n86Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, []), (0, 4, [(2, 1), (3, -1)]), (0, 5, [(2, 1), (4, -1),
    (3, -1)]), (1, 5, [(5, 1), (7, 1), (4, -1), (3, -1)]), (2, 5, [(8, 1), (6, 1), (4, -1), (3,
    -1)]), (4, 5, [(2, 1), (8, 1), (4, -1), (3, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 3), (0, 4)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + n86Root h D k m i)`. -/
noncomputable def n86Root (h D k m : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => 1
  | 3 => h * (h + D) / lkQ h D k
  | 4 => (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k)
  | 5 => lk6P h D k m
  | 6 => ((h + D) * (D + k) * k + (h + D) ^ 2 * (D + k) + h * k ^ 2 + 2 * h * (h + D) * k) / (k *
      lkQ h D k)
  | 7 => -(lk6N h D k m)
  | 8 => -(h * k / ((h + D) * (D + k)))
  | _ => -((h + D) * (D + k) / (h * k))

/-- The positive roots of the kernels. -/
noncomputable def n86Z (h D k m : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), lk6N h D k m, h * k / ((h + D) * (D + k)), (h + D) * (D + k) / (h
    * k)} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def n86Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | 3 => (h + (D + k)) / h
  | _ => (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) / (h * (h + D) * (k ^ 2 + (h + D) * k + (h
      + D) * (D + k)))

/-- A word at infinity in the letters `n86Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def n86V (h D k m u : ℝ) (w : List ℕ) : ℝ :=
  (fib n86Tab w.length w).value 0 (n86Lim h D k) fun v =>
    mwordGlues 0 ((n86Z h D k m).sort (· ≤ ·)) (v.map (n86Root h D k m)) u

/-- The poles of the prefactor of `log a_6`. -/
noncomputable def n86Pole1 (u h D k : ℝ) : List (ℝ × ℕ) := [(-((D + k) ^ 2 * k * (h + (D + k) + u *
    (D + k)) / (2 * (h + (D + k)) * (h + u * (D + k)) * (u * ((h + D) * (D + k)) - h * k))), 0),
    (-((D + k) ^ 3 * k ^ 2 / (2 * D * (h + (D + k)) * (h + u * (D + k)) * (u * ((h + D) * (D + k))
    - h * k))), 1), (-((D + k) ^ 3 * k * (u * (D * (D + k)) - h * k) / (2 * D * h * (h + (D + k)) *
    (h + u * (D + k)) * (u * ((h + D) * (D + k)) - h * k))), 2)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n86Log1 (u h D k : ℝ) : List ℕ → ℝ
  | [] => log ((h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u) / ((D + k) ^ 2 * k ^ 2))
  | [0] => 1
  | [1] => 2
  | [5] => 1
  | _ => 0

/-- The poles of the prefactor of `log (r_8 / r_6)`. -/
noncomputable def n86Pole2 (u h D k : ℝ) : List (ℝ × ℕ) := [(-((D + k) ^ 2 * k ^ 2 * (h + (D + k) +
    u * (D + k)) / (2 * (h + D) * (h + (D + k)) * (h + u * (D + k)) * (k ^ 2 + (h + D) * k + (h +
    D) * (D + k) + u * ((D + k) * k)))), 0), ((D + k) ^ 3 * k ^ 3 * (1 + u) / (2 * D * (h + u * (D
    + k)) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) * (u * (h * k) - (h + D)
    * (D + k))), 1), ((D + k) ^ 3 * k ^ 2 * (1 + u) * (u * (D * (D + k)) - h * k) / (2 * D * (h +
    D) * (h + u * (D + k)) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) * (u *
    ((h + D) * (D + k)) - h * k)), 2), (-(h * (D + k) ^ 2 * k ^ 2 * (k ^ 2 + (h + D) * k + (h + D)
    * (D + k) + u * ((D + k) * k)) * u / (2 * (h + D) * (h + (D + k)) * (h + u * (D + k)) * (u *
    ((h + D) * (D + k)) - h * k) * (u * (h * k) - (h + D) * (D + k)))), 4)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n86Log2 (u h D k : ℝ) : List ℕ → ℝ
  | [] => log (-(k * (u * ((h + D) * (D + k)) - h * k) / ((h + (D + k)) * ((h + D) * (D + k) + h *
      k))))
  | [5] => -1
  | _ => 0

variable {h D k m u : ℝ}

theorem n86_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k))
    (hu : 0 < u) (hZ : u ∉ n86Z h D k m) {w : List ℕ} (hw : PvOk n86Tab 3 w) :
    pvWords (fun i => (n86Rat h D k i).val) 3 w u = n86V h D k m u w := by
  have hQ := lkQ_pos hh hH hG
  have hP6 := lk6P_pos hh hH hG hk hm
  have hN6 := lk6N_pos hh hH hG hk hm hm2
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = lk6N h D k m ∨ x = h * k
      / ((h + D) * (D + k)) ∨ x = (h + D) * (D + k) / (h * k)) : x ∈ n86Z h D k m := by
    simp only [n86Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 7, _ | 8, _ | _ + 9, _ =>
      exact .inr (mZ (by simp only [n86Root, neg_neg]; positivity) (by simp [n86Root]))
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact .inl (by simp only [n86Root]; positivity)
  · sl_unfold [n86Rat]; field_simp; ring
  · sl_unfold [n86Rat]; positivity
  · simp only [n86Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [n86Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ lk6N h D k m ∧ y ≠ h * k / ((h + D) * (D + k))
        ∧ y ≠ (h + D) * (D + k) / (h * k) := by
      simpa [n86Z, hy] using hyZ
    have g0 : SlGap (fun i y => (y + n86Root h D k m i)⁻¹) (n86Rat h D k) y (0, 5, [(2, 1), (4, -1),
      (3, -1)]) := by
      have r1 : (n86Rat h D k 0).val y = 0 ∧ (n86Rat h D k 0).val' y = 0 := by
        constructor <;> sl_unfold [n86Rat]
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1, show n86Rat h
        D k 5 = lk6L h D k from rfl, n86Root]
      push_cast
      linear_combination lk6_gap_zero hh hH hG hk hy
    have g1 : SlGap (fun i y => (y + n86Root h D k m i)⁻¹) (n86Rat h D k) y (1, 5, [(5, 1), (7, 1),
      (4, -1), (3, -1)]) := by
      have r1 : (n86Rat h D k 1).val y = 1 ∧ (n86Rat h D k 1).val' y = 0 := by
        constructor <;> sl_unfold [n86Rat]
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1, show n86Rat h
        D k 5 = lk6L h D k from rfl, n86Root]
      push_cast
      linear_combination lk6_gap hh hH hG hk hm hm2 hy hne.2.1
    have g2 : SlGap (fun i y => (y + n86Root h D k m i)⁻¹) (n86Rat h D k) y (2, 5, [(8, 1), (6, 1),
      (4, -1), (3, -1)]) := by
      have r1 : (n86Rat h D k 2).val y = (h + D) / h ∧ (n86Rat h D k 2).val' y = 0 := by
        constructor <;> sl_unfold [n86Rat]
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r1, show n86Rat h
        D k 5 = lk6L h D k from rfl, n86Root]
      push_cast
      linear_combination lk6_gap_tb hh hH hG hk hy hne.2.2.1
    have g4 : SlGap (fun i y => (y + n86Root h D k m i)⁻¹) (n86Rat h D k) y (4, 5, [(2, 1), (8, 1),
      (4, -1), (3, -1)]) := by
      simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, show n86Rat h D k
        4 = lk6L5 h D k from rfl, show n86Rat h D k 5 = lk6L h D k from rfl, n86Root]
      push_cast
      linear_combination lk6_gap_five hh hH hG hk hy hne.2.2.1
    simp only [n86Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, g0, g1, g2, g4⟩
    all_goals simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg]
    all_goals sl_unfold [n86Rat, n86Root]
    all_goals field_simp
    all_goals (try simp only [lkQ]); ring1
  · simp only [n86Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n86Tab, n86Lim] <;> positivity
  · simp only [n86Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n86Tab, n86Rat, n86Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

theorem n86_c2 : (n86Rat h D k 2).val u = (h + D) / h := by
  sl_unfold [n86Rat]

theorem n86_c4 : (n86Rat h D k 4).val u = (h + D) * (h + (D + k)) * (1 + u) / (h * (h + D) + u *
    lkQ h D k) := by
  sl_unfold [n86Rat]
  congr 1; ring

theorem n86_c5 : (n86Rat h D k 5).val u = (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u)
    / ((h * (h + D) + u * lkQ h D k) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) *
    k))) := by
  sl_unfold [n86Rat]
  congr 1 <;> first | ring1 | (simp only [lkQ]; ring1)

variable {t : ℝ}

theorem n86_a6 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (ht : 0 <
    t) :
    (i1LastAffine (i1UChart (h / (D + k)) ((h + D) / k) t u) 6).1 = (t * (h * (h + D) + u * lkQ h D
      k) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) + (h + (D + k)) ^ 2 * ((h
      + D) * (D + k) + h * k) * (1 + u)) * (t + 1) ^ 2 * t / ((D + k) ^ 2 * k ^ 2) := by
  have hQ := lkQ_pos hh hH hG
  simp [i1LastAffine, i1UChart, lkQ]; field_simp; ring

theorem n86_r6 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u) (ht : 0 <
    t) :
    i1J3Ratio (i1UChart (h / (D + k)) ((h + D) / k) t u) 6 = (t * (h * (h + D) + u * lkQ h D k) *
      (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) + (h + (D + k)) ^ 2 * ((h + D)
      * (D + k) + h * k) * (1 + u)) * (t + 1) / ((t * (h + u * (D + k)) + (h + (D + k))) * (1 + u)
      * (h + (D + k)) * k ^ 2) := by
  have hQ := lkQ_pos hh hH hG
  simp [i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring

theorem n86_r8 (hh : 0 < h) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u) (ht : 0 <
    t) :
    i1J3Ratio (i1UChart (h / (D + k)) ((h + D) / k) t u) 8 = -((t + 1) * (u * ((h + D) * (D + k)) -
      h * k) / ((t * (h + u * (D + k)) + (h + (D + k))) * k)) := by
  simp [i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring

theorem n86_rd (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u) (ht : 0 <
    t) :
    i1J3Ratio (i1UChart (h / (D + k)) ((h + D) / k) t u) 8 - i1J3Ratio (i1UChart (h / (D + k)) ((h
      + D) / k) t u) 6 = -((t * (h * (h + D) + u * lkQ h D k) + (h + D) * (h + (D + k)) * (1 + u))
      * (t + 1) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) / ((t * (h + u * (D
      + k)) + (h + (D + k))) * (1 + u) * (h + (D + k)) * k ^ 2)) := by
  have hQ := lkQ_pos hh hH hG
  rw [n86_r8 hh hG hk hu ht, n86_r6 hh hH hG hk hu ht]; field_simp; simp only [lkQ]; ring

theorem n86_pole1 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0) (hu : 0
    < u) (ht : 0 < t) (nE0 : u * ((h + D) * (D + k)) - h * k ≠ 0) :
    t * (1 + t) ^ 2 * i1J3D (i1UChart (h / (D + k)) ((h + D) / k) t u) 0 / i1J3Ratio (i1UChart (h /
      (D + k)) ((h + D) / k) t u) 8 = ((n86Pole1 u h D k).map fun p => p.1 * (t + (n86Rat h D k
      p.2).val u)⁻¹).sum := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  rw [← hE0] at nE0
  have c0 : (n86Rat h D k 0).val u = 0 := by sl_unfold [n86Rat]
  have c1 : (n86Rat h D k 1).val u = 1 := by sl_unfold [n86Rat]
  rw [chart_d0 hh hH hG hk hu ht, n86_r8 hh hG hk hu ht]
  simp only [n86Pole1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c0, c1, n86_c2,
    add_zero, ← hE0]
  field_simp
  subst hE0; ring

theorem n86_pole2 (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0) (hu : 0
    < u) (ht : 0 < t) (nE0 : u * ((h + D) * (D + k)) - h * k ≠ 0) (nE1 : u * (h * k) - (h + D) * (D
    + k) ≠ 0) :
    t * (1 + t) ^ 2 * i1J3D (i1UChart (h / (D + k)) ((h + D) / k) t u) 0 / (i1J3Ratio (i1UChart (h
      / (D + k)) ((h + D) / k) t u) 8 - i1J3Ratio (i1UChart (h / (D + k)) ((h + D) / k) t u) 6) =
      ((n86Pole2 u h D k).map fun p => p.1 * (t + (n86Rat h D k p.2).val u)⁻¹).sum := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  rw [← hE0] at nE0
  obtain ⟨E1, hE1⟩ : ∃ E, E = u * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  rw [← hE1] at nE1
  have c0 : (n86Rat h D k 0).val u = 0 := by sl_unfold [n86Rat]
  have c1 : (n86Rat h D k 1).val u = 1 := by sl_unfold [n86Rat]
  rw [chart_d0 hh hH hG hk hu ht, n86_rd hh hH hG hk hu ht]
  simp only [n86Pole2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c0, c1, n86_c2,
    n86_c4, add_zero, ← hE0, ← hE1]
  field_simp
  subst hE0 hE1; simp only [lkQ]; ring

/-- **The term `d_0 N(8;6)`.** The finite part of its `t` integral is a sum of words in `u`. -/
theorem n86_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hm : 0 < m)
    (hm2 : m ^ 2 = k * (D + k))
    (hD : D ≠ 0) (hu : 0 < u) (hZ : u ∉ n86Z h D k m) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u
      t * (t * (1 + t) ^ 2 * (i1J3D y 0 * i1J3N y 8 6))) a
      (([[], [0], [1], [5]].map fun w => n86Log1 u h D k w *
        ((n86Pole1 u h D k).map fun p => p.1 * n86V h D k m u (p.2 :: w)).sum).sum +
      ([[], [5]].map fun w => n86Log2 u h D k w *
        ((n86Pole2 u h D k).map fun p => p.1 * n86V h D k m u (p.2 :: w)).sum).sum) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ lk6N h D k m ∧ u ≠ h * k / ((h + D) * (D + k)) ∧
      u ≠ (h + D) * (D + k) / (h * k) := by
    simpa [n86Z, hu] using hZ
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have nE0 : E0 ≠ 0 := fun e => hne.2.2.1 (by
    rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨E1, hE1⟩ : ∃ E, E = u * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  have nE1 : E1 ≠ 0 := fun e => hne.2.2.2 (by
    rw [hE1] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨C1, hC1⟩ : ∃ C, C = (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + u) / ((D + k)
      ^ 2 * k ^ 2) := ⟨_, rfl⟩
  have nC1 : C1 ≠ 0 := by
    rw [hC1]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C, C = -(k * (u * ((h + D) * (D + k)) - h * k) / ((h + (D + k)) * ((h + D) *
      (D + k) + h * k))) := ⟨_, rfl⟩
  have nC2 : C2 ≠ 0 := by
    rw [hC2]; simp only [← hE0]; exact neg_ne_zero.2 (by positivity)
  set c := fun i => (n86Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, n86Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, n86Rat]
  have c2 : c 2 = _ := n86_c2
  have c4 : c 4 = _ := n86_c4
  have c5 : c 5 = _ := n86_c5
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p2 : 0 < c 2 := by rw [c2]; positivity
  have p4 : 0 < c 4 := by rw [c4]; positivity
  have p5 : 0 < c 5 := by rw [c5]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  have a6 (t : ℝ) (ht : 0 < t) : (i1LastAffine (y t) 6).1 = _ := n86_a6 hh hH hG hk ht
  have r6 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 6 = _ := n86_r6 hh hH hG hk hu ht
  have r8 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 8 = _ := n86_r8 hh hG hk hu ht
  have h1 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 0 / i1J3Ratio (y t) 8 = _ :=
    n86_pole1 hh hH hG hk hD hu ht (hE0 ▸ nE0)
  have h2 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 0 / (i1J3Ratio (y t) 8 - i1J3Ratio
    (y t) 6) = _ :=
    n86_pole2 hh hH hG hk hD hu ht (hE0 ▸ nE0) (hE1 ▸ nE1)
  have h3 (t : ℝ) (ht : 0 < t) : log ((i1LastAffine (y t) 6).1) =
      ([[], [0], [1], [5]].map fun w => n86Log1 u h D k w * mword (w.map c) t).sum := by
    have e : (i1LastAffine (y t) 6).1 = t * (C1 * linProd [(2, c 1), (1, c 5)] t) := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_ofNat]
      rw [a6 t ht, hC1, c1, c5]; field_simp
    rw [e, log_mul ht.ne' (mul_ne_zero nC1 (linProd_facts (by simp [p1, p5]) ht.le).1.ne'),
      log_linProd nC1 _ (by simp [p1, p5]) ht, ← mword_zero_log]
    simp [n86Log1, hC1, c0]; ring
  have h4 (t : ℝ) (ht : 0 < t) : log (i1J3Ratio (y t) 8 / i1J3Ratio (y t) 6) =
      ([[], [5]].map fun w => n86Log2 u h D k w * mword (w.map c) t).sum := by
    have e : i1J3Ratio (y t) 8 / i1J3Ratio (y t) 6 = C2 * linProd [(-1, c 5)] t := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_one, zpow_neg]
      rw [r8 t ht, r6 t ht, hC2, c5]; field_simp
    rw [e, log_linProd nC2 _ (by simp [p5]) ht]
    simp [n86Log2, hC2]
  have k1 : ∀ w ∈ ([[], [0], [1], [5]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n86Pole1 u h D k, PvOk n86Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [0], [1], [5]] : List (List ℕ)), 3 ∉ w ∧ PvOk n86Tab 3 (0 :: w) ∧ PvOk
      n86Tab 3 (1 :: w) ∧ PvOk n86Tab 3 (2 :: w) := by
      unfold PvOk; decide
    simpa only [n86Pole1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have k2 : ∀ w ∈ ([[], [5]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n86Pole2 u h D k, PvOk n86Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [5]] : List (List ℕ)), 3 ∉ w ∧ PvOk n86Tab 3 (0 :: w) ∧ PvOk n86Tab 3 (1
      :: w) ∧ PvOk n86Tab 3 (2 :: w) ∧ PvOk n86Tab 3 (4 :: w) := by
      unfold PvOk; decide
    simpa only [n86Pole2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have H := n_value (T := n86Tab) (c := fun i => (n86Rat h D k i).val) (d := 3) (u := u)
    (fun w hw => n86_fib hh hH hG hk hm hm2 hu hZ hw) ha (fun i hi hd => ?_) (Y := y) (row := 0) (P
      := 8) (i := 6)
    (n86Pole1 u h D k) (n86Pole2 u h D k) (n86Log1 u h D k) (n86Log2 u h D k) [[], [0], [1], [5]]
      [[], [5]]
    k1 k2 (by simp [n86Pole1]) (by simp [n86Pole2]) h1 h2 h3 h4
  · exact H
  · simp only [n86Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [n86Rat]; positivity)

end QED.ThreeLoopE
