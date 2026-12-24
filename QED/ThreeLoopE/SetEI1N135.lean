/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Chart

/-!
# The term `N(13;5)` of the `t` step

`n135_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `n135Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def n135Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | 3 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | _ => ⟨0, 0, [(h + (D + k)) * ((h + D) * (D + k) + h * k)], [h * (k ^ 2 + (h + D) * k + (h + D)
      * (D + k)), h * (D + k) * k]⟩

/-- The table. -/
def n135Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, []), (0, 4, [(2, -1)]), (1, 4, [(3, 1), (2, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + n135Root h D k i)`. -/
noncomputable def n135Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k)
  | 3 => -((h + D) * (D + k) / (h * k))
  | _ => -(h * k / ((h + D) * (D + k)))

/-- The positive roots of the kernels. -/
noncomputable def n135Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), (h + D) * (D + k) / (h * k), h * k / ((h + D) * (D + k))} : Finset
    ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def n135Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | 3 => (h + (D + k)) / h
  | _ => (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 + (h + D) * k + (h + D) * (D +
      k)))

/-- A word at infinity in the letters `n135Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def n135V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib n135Tab w.length w).value 0 (n135Lim h D k) fun v =>
    mwordGlues 0 ((n135Z h D k).sort (· ≤ ·)) (v.map (n135Root h D k)) u

/-- The poles of the prefactor of `log a_5`. -/
noncomputable def n135Pole1 (u h D k : ℝ) : List (ℝ × ℕ) := [((D + k) ^ 3 * k ^ 2 / (2 * D * (h +
    (D + k)) ^ 2 * (u * (h * k) - (h + D) * (D + k))), 1), (-((h + D) * (D + k) ^ 4 * k / (2 * D *
    h * (h + (D + k)) ^ 2 * (u * ((h + D) * (D + k)) - h * k))), 2), (-((D + k) ^ 3 * k * ((h + D)
    * (D + k) + h * k) / (2 * h * (h + (D + k)) * (u * ((h + D) * (D + k)) - h * k) * (u * (h * k)
    - (h + D) * (D + k)))), 4)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n135Log1 (h D k : ℝ) : List ℕ → ℝ
  | [] => log ((h + (D + k)) ^ 2 / (k ^ 2))
  | [1] => 2
  | _ => 0

variable {h D k u : ℝ}

theorem n135_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ n135Z h D k) {w : List ℕ} (hw : PvOk n135Tab 3 w) :
    pvWords (fun i => (n135Rat h D k i).val) 3 w u = n135V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = (h + D) * (D + k) / (h *
      k) ∨ x = h * k / ((h + D) * (D + k))) : x ∈ n135Z h D k := by
    simp only [n135Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 3, _ | _ + 4, _ =>
      exact .inr (mZ (by simp only [n135Root, neg_neg]; positivity) (by simp [n135Root]))
    | 2, _ => exact .inl (by simp only [n135Root]; positivity)
  · sl_unfold [n135Rat]; field_simp; ring
  · sl_unfold [n135Rat]; positivity
  · simp only [n135Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [n135Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ (h + D) * (D + k) / (h * k) ∧ y ≠ h * k / ((h
        + D) * (D + k)) := by
      simpa [n135Z, hy] using hyZ
    obtain ⟨Δ3, hΔ3⟩ : ∃ Δ, Δ = y * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
    have n3 : Δ3 ≠ 0 := fun h => hne.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e3 : (y + -((h + D) * (D + k) / (h * k)))⁻¹ = (h * k) / Δ3 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ3]; field_simp; ring
    simp only [n135Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg] <;> sl_unfold [n135Rat, n135Root] <;>
      (try simp only [e3]) <;> field_simp
    all_goals subst hΔ3; ring1
  · simp only [n135Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n135Tab, n135Lim] <;> positivity
  · simp only [n135Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n135Tab, n135Rat, n135Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- **The term `-d_3 N(13;5)`.** The finite part of its `t` integral is a sum of words in `u`. -/
theorem n135_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hD : D ≠ 0) (hu : 0 < u) (hZ : u ∉ n135Z h D k) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u
      t * (t * (1 + t) ^ 2 * -(i1J3D y 3 * i1J3N y 13 5))) a
      (-(([[], [1]].map fun w => n135Log1 h D k w *
        ((n135Pole1 u h D k).map fun p => p.1 * n135V h D k u (p.2 :: w)).sum).sum)) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ (h + D) * (D + k) / (h * k) ∧ u ≠ h * k / ((h +
      D) * (D + k)) := by
    simpa [n135Z, hu] using hZ
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  have nE0 : E0 ≠ 0 := fun e => hne.2.1 (by
    rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨E1, hE1⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have nE1 : E1 ≠ 0 := fun e => hne.2.2 (by
    rw [hE1] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨C1, hC1⟩ : ∃ C, C = (h + (D + k)) ^ 2 / (k ^ 2) := ⟨_, rfl⟩
  have nC1 : C1 ≠ 0 := by
    rw [hC1]; positivity
  set c := fun i => (n135Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, n135Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, n135Rat]
  have c2 : c 2 = (h + D) / h := by sl_unfold [hc, n135Rat]
  have c4 : c 4 = (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 + (h + D) * k + (h + D)
    * (D + k) + u * ((D + k) * k))) := by
    sl_unfold [hc, n135Rat]
    congr 1; ring
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p2 : 0 < c 2 := by rw [c2]; positivity
  have p4 : 0 < c 4 := by rw [c4]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  have a5 (t : ℝ) (ht : 0 < t) : (i1LastAffine (y t) 5).1 = (t + 1) ^ 2 * (h + (D + k)) ^ 2 / (k ^
      2) := by
    simp [y, i1LastAffine, i1UChart]; field_simp; ring
  have r5 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 5 = 0 := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]
  have r13 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 13 = (t * h * (k ^ 2 + (h + D) * k + (h + D) * (D
      + k) + u * ((D + k) * k)) + (h + (D + k)) * ((h + D) * (D + k) + h * k)) * (t + 1) / ((t * (h
      + u * (D + k)) + (h + (D + k))) * k ^ 2) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have h1 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 3 / i1J3Ratio (y t) 13 =
      ((n135Pole1 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d3 hh hH hG hk hu ht, r13 t ht]
    simp only [n135Pole1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c1, c2, c4, ←
      hE0, ← hE1]
    field_simp
    subst hE0 hE1; ring
  have h3 (t : ℝ) (ht : 0 < t) : log ((i1LastAffine (y t) 5).1) =
      ([[], [1]].map fun w => n135Log1 h D k w * mword (w.map c) t).sum := by
    have e : (i1LastAffine (y t) 5).1 = C1 * linProd [(2, c 1)] t := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_ofNat]
      rw [a5 t ht, hC1, c1]; field_simp
    rw [e, log_linProd nC1 _ (by simp [p1]) ht]
    simp [n135Log1, hC1]
  have k1 : ∀ w ∈ ([[], [1]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n135Pole1 u h D k, PvOk n135Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [1]] : List (List ℕ)), 3 ∉ w ∧ PvOk n135Tab 3 (1 :: w) ∧ PvOk n135Tab 3 (2
      :: w) ∧ PvOk n135Tab 3 (4 :: w) := by
      unfold PvOk; decide
    simpa only [n135Pole1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have H := n_value (T := n135Tab) (c := fun i => (n135Rat h D k i).val) (d := 3) (u := u)
    (fun w hw => n135_fib hh hH hG hk hu hZ hw) ha (fun i hi hd => ?_) (Y := y) (row := 3) (P :=
      13) (i := 5)
    (n135Pole1 u h D k) (n135Pole1 u h D k) (n135Log1 h D k) (fun _ => 0) [[], [1]] []
    k1 (by simp) (by simp [n135Pole1]) (by simp [n135Pole1]) h1
    (fun t ht => by rw [r5 t ht, sub_zero]; exact h1 t ht) h3
    (fun t ht => by rw [r5 t ht, div_zero, log_zero]; simp)
  · simp only [List.map_nil, List.sum_nil, add_zero] at H
    exact (hasPVFP_neg H).congr (b := 0) ha fun t _ _ _ => by ring
  · simp only [n135Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [n135Rat]; positivity)

end QED.ThreeLoopE
