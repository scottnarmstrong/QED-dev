/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Chart

/-!
# The term `N(9;5)` of the `t` step

`n95_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at the
roots `n95Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def n95Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | _ => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩

/-- The table. -/
def n95Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, [])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + n95Root h D k i)`. -/
noncomputable def n95Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | _ => -(h * (h + D) / ((D + k) * k))

/-- The positive roots of the kernels. -/
noncomputable def n95Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k)} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def n95Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | _ => (h + (D + k)) / h

/-- A word at infinity in the letters `n95Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def n95V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib n95Tab w.length w).value 0 (n95Lim h D k) fun v =>
    mwordGlues 0 ((n95Z h D k).sort (· ≤ ·)) (v.map (n95Root h D k)) u

/-- The poles of the prefactor of `log a_5`. -/
noncomputable def n95Pole1 (u h D k : ℝ) : List (ℝ × ℕ) := [(-((D + k) ^ 4 * k / (2 * D * h * (h +
    (D + k)) ^ 2 * (h + u * (D + k)))), 1), ((D + k) ^ 4 * k / (2 * D * h * (h + (D + k)) ^ 2 * (h
    + u * (D + k))), 2)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n95Log1 (h D k : ℝ) : List ℕ → ℝ
  | [] => log ((h + (D + k)) ^ 2 / (k ^ 2))
  | [1] => 2
  | _ => 0

variable {h D k u : ℝ}

theorem n95_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ n95Z h D k) {w : List ℕ} (hw : PvOk n95Tab 3 w) :
    pvWords (fun i => (n95Rat h D k i).val) 3 w u = n95V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k)) : x ∈ n95Z h D k := by
    simp only [n95Z, Finset.mem_filter, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | _ + 1, _ =>
      exact .inr (mZ (by simp only [n95Root, neg_neg]; positivity) (by simp [n95Root]))
  · sl_unfold [n95Rat]; field_simp; ring
  · sl_unfold [n95Rat]; positivity
  · simp only [n95Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [n95Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) := by
      simpa [n95Z, hy] using hyZ
    simp only [n95Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp only [SlGap, List.map_nil, List.sum_nil] <;>
      sl_unfold [n95Rat, n95Root]
  · simp only [n95Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n95Tab, n95Lim] <;> positivity
  · simp only [n95Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n95Tab, n95Rat, n95Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- **The term `-d_1 N(9;5)`.** The finite part of its `t` integral is a sum of words in `u`. -/
theorem n95_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hD : D ≠ 0) (hu : 0 < u) (hZ : u ∉ n95Z h D k) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u
      t * (t * (1 + t) ^ 2 * -(i1J3D y 1 * i1J3N y 9 5))) a
      (-(([[], [1]].map fun w => n95Log1 h D k w *
        ((n95Pole1 u h D k).map fun p => p.1 * n95V h D k u (p.2 :: w)).sum).sum)) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) := by
    simpa [n95Z, hu] using hZ
  obtain ⟨C1, hC1⟩ : ∃ C, C = (h + (D + k)) ^ 2 / (k ^ 2) := ⟨_, rfl⟩
  have nC1 : C1 ≠ 0 := by
    rw [hC1]; positivity
  set c := fun i => (n95Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, n95Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, n95Rat]
  have c2 : c 2 = (h + D) / h := by sl_unfold [hc, n95Rat]
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p2 : 0 < c 2 := by rw [c2]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  have a5 (t : ℝ) (ht : 0 < t) : (i1LastAffine (y t) 5).1 = (t + 1) ^ 2 * (h + (D + k)) ^ 2 / (k ^
      2) := by
    simp [y, i1LastAffine, i1UChart]; field_simp; ring
  have r5 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 5 = 0 := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]
  have r9 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 9 = (t + 1) * h / k := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have h1 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 1 / i1J3Ratio (y t) 9 =
      ((n95Pole1 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d1 hh hH hG hk hu ht, r9 t ht]
    simp only [n95Pole1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c1, c2]
    field_simp
    ring
  have h3 (t : ℝ) (ht : 0 < t) : log ((i1LastAffine (y t) 5).1) =
      ([[], [1]].map fun w => n95Log1 h D k w * mword (w.map c) t).sum := by
    have e : (i1LastAffine (y t) 5).1 = C1 * linProd [(2, c 1)] t := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_ofNat]
      rw [a5 t ht, hC1, c1]; field_simp
    rw [e, log_linProd nC1 _ (by simp [p1]) ht]
    simp [n95Log1, hC1]
  have k1 : ∀ w ∈ ([[], [1]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n95Pole1 u h D k, PvOk n95Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [1]] : List (List ℕ)), 3 ∉ w ∧ PvOk n95Tab 3 (1 :: w) ∧ PvOk n95Tab 3 (2
      :: w) := by
      unfold PvOk; decide
    simpa only [n95Pole1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have H := n_value (T := n95Tab) (c := fun i => (n95Rat h D k i).val) (d := 3) (u := u)
    (fun w hw => n95_fib hh hH hG hk hu hZ hw) ha (fun i hi hd => ?_) (Y := y) (row := 1) (P := 9)
      (i := 5)
    (n95Pole1 u h D k) (n95Pole1 u h D k) (n95Log1 h D k) (fun _ => 0) [[], [1]] []
    k1 (by simp) (by simp [n95Pole1]) (by simp [n95Pole1]) h1
    (fun t ht => by rw [r5 t ht, sub_zero]; exact h1 t ht) h3
    (fun t ht => by rw [r5 t ht, div_zero, log_zero]; simp)
  · simp only [List.map_nil, List.sum_nil, add_zero] at H
    exact (hasPVFP_neg H).congr (b := 0) ha fun t _ _ _ => by ring
  · simp only [n95Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [n95Rat]; positivity)

end QED.ThreeLoopE
