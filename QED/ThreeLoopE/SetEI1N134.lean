/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1PoleTerm

/-!
# The term `N(13;4)` of the `t` step

`n134_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `n134Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def n134Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | 3 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 4 => ⟨0, 0, [h + (D + k)], [h, D + k]⟩
  | 5 => ⟨0, 0, [(h + D) * (D + k) + h * k], [k ^ 2 + (h + D) * k + (h + D) * (D + k), (D + k) * k]⟩
  | _ => ⟨0, 0, [(h + (D + k)) * ((h + D) * (D + k) + h * k)], [h * (k ^ 2 + (h + D) * k + (h + D)
      * (D + k)), h * (D + k) * k]⟩

/-- The table. -/
def n134Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, []), (0, 4, [(2, -1)]), (0, 5, [(3, -1)]), (0, 6, [(3,
    -1)]), (1, 4, [(6, 1), (2, -1)]), (1, 5, [(4, 1), (3, -1)]), (1, 6, [(7, 1), (3, -1)]), (2, 4,
    [(8, 1), (2, -1)]), (2, 5, [(5, 1), (3, -1)]), (2, 6, [(8, 1), (3, -1)]), (4, 6, [(8, 1), (2,
    -1), (3, -1)]), (5, 6, [(3, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 3), (0, 4), (0, 5)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + n134Root h D k i)`. -/
noncomputable def n134Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => h / (D + k)
  | 3 => (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k)
  | 4 => 1
  | 5 => (h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) / ((h + D) *
      (D + k) * k)
  | 6 => -1
  | 7 => -((h + D) * (D + k) / (h * k))
  | _ => -(h * k / ((h + D) * (D + k)))

/-- The positive roots of the kernels. -/
noncomputable def n134Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), -((h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k +
    D * k ^ 2) / ((h + D) * (D + k) * k)), 1, (h + D) * (D + k) / (h * k), h * k / ((h + D) * (D +
    k))} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def n134Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | 3 => (h + (D + k)) / h
  | 4 => ((h + D) * (D + k) + h * k) / (k ^ 2 + (h + D) * k + (h + D) * (D + k))
  | _ => (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 + (h + D) * k + (h + D) * (D +
      k)))

/-- A word at infinity in the letters `n134Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def n134V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib n134Tab w.length w).value 0 (n134Lim h D k) fun v =>
    mwordGlues 0 ((n134Z h D k).sort (· ≤ ·)) (v.map (n134Root h D k)) u

/-- The poles of the prefactor of `log a_4`. -/
noncomputable def n134Pole1 (u h D k : ℝ) : List (ℝ × ℕ) := [((D + k) ^ 3 * k ^ 2 / (2 * D * (h +
    (D + k)) ^ 2 * (u * (h * k) - (h + D) * (D + k))), 1), (-((h + D) * (D + k) ^ 4 * k / (2 * D *
    h * (h + (D + k)) ^ 2 * (u * ((h + D) * (D + k)) - h * k))), 2), (-((D + k) ^ 3 * k * ((h + D)
    * (D + k) + h * k) / (2 * h * (h + (D + k)) * (u * ((h + D) * (D + k)) - h * k) * (u * (h * k)
    - (h + D) * (D + k)))), 6)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n134Log1 (h D k : ℝ) : List ℕ → ℝ
  | [] => log ((h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) / ((D + k) ^ 2 * k ^ 2))
  | [1] => 1
  | [4] => 1
  | [5] => 1
  | _ => 0

/-- The poles of the prefactor of `log (r_13 / r_4)`. -/
noncomputable def n134Pole2 (u h D k : ℝ) : List (ℝ × ℕ) := [(-((D + k) ^ 3 * k ^ 2 / (2 * D * (h +
    (D + k)) ^ 2 * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)))), 1), ((D + k) ^
    3 * k ^ 2 / (2 * D * (h + (D + k)) ^ 2 * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D +
    k) * k))), 2)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n134Log2 : List ℕ → ℝ
  | [5] => -1
  | [6] => 1
  | _ => 0

variable {h D k u : ℝ}

theorem n134_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hN5 : h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2 ≠ 0)
    (hu : 0 < u) (hZ : u ∉ n134Z h D k) {w : List ℕ} (hw : PvOk n134Tab 3 w) :
    pvWords (fun i => (n134Rat h D k i).val) 3 w u = n134V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = -((h * D ^ 2 + 3 * h * D
      * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) / ((h + D) * (D + k) * k)) ∨ x = 1 ∨ x =
      (h + D) * (D + k) / (h * k) ∨ x = h * k / ((h + D) * (D + k))) : x ∈ n134Z h D k := by
    simp only [n134Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 6, _ | 7, _ | _ + 8, _ =>
      exact .inr (mZ (by simp only [n134Root, neg_neg]; positivity) (by simp [n134Root]))
    | 2, _ | 3, _ | 4, _ => exact .inl (by simp only [n134Root]; positivity)
    | 5, _ =>
      rcases hN5.lt_or_gt with h' | h'
      · exact .inr (mZ (by simp only [n134Root]; exact neg_pos.2 (div_neg_of_neg_of_pos h'
          (by positivity))) (by simp [n134Root]))
      · exact .inl (by simp only [n134Root]; exact div_pos h' (by positivity))
  · sl_unfold [n134Rat]; field_simp; ring
  · sl_unfold [n134Rat]; positivity
  · simp only [n134Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [n134Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ -((h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^
        3 + 2 * D ^ 2 * k + D * k ^ 2) / ((h + D) * (D + k) * k)) ∧ y ≠ 1 ∧ y ≠ (h + D) * (D + k) /
        (h * k) ∧ y ≠ h * k / ((h + D) * (D + k)) := by
      simpa [n134Z, hy] using hyZ
    obtain ⟨Δ5, hΔ5⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k) * k) + h * D ^ 2 + 3 * h * D * k + h * k ^ 2
      + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2 := ⟨_, rfl⟩
    have n5 : Δ5 ≠ 0 := fun h => hne.2.1 (by
      rw [eq_neg_iff_add_eq_zero]; field_simp; linarith)
    have e5 : (y + (h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2) /
      ((h + D) * (D + k) * k))⁻¹ = ((h + D) * (D + k) * k) / Δ5 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ5]; field_simp; ring
    have n6 : y + -1 ≠ 0 := fun h => hne.2.2.1 (by linarith)
    obtain ⟨Δ7, hΔ7⟩ : ∃ Δ, Δ = y * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
    have n7 : Δ7 ≠ 0 := fun h => hne.2.2.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e7 : (y + -((h + D) * (D + k) / (h * k)))⁻¹ = (h * k) / Δ7 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ7]; field_simp; ring
    obtain ⟨Δ8, hΔ8⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
    have n8 : Δ8 ≠ 0 := fun h => hne.2.2.2.2 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e8 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ8 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ8]; field_simp; ring
    simp only [n134Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg] <;> sl_unfold [n134Rat, n134Root] <;>
      (try simp only [e5, e7, e8]) <;> field_simp
    all_goals subst hΔ5 hΔ7 hΔ8; ring1
  · simp only [n134Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n134Tab, n134Lim] <;> positivity
  · simp only [n134Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n134Tab, n134Rat, n134Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- **The term `d_3 N(13;4)`.** The finite part of its `t` integral is a sum of words in `u`. -/
theorem n134_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hD : D ≠ 0)
    (hN5 : h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3 + 2 * D ^ 2 * k + D * k ^ 2 ≠ 0) (hu : 0 <
      u) (hZ : u ∉ n134Z h D k) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * (t * (1 + t) ^ 2 * (i1J3D y 3 * i1J3N y 13 4))) a
      (([[], [1], [4], [5]].map fun w => n134Log1 h D k w *
        ((n134Pole1 u h D k).map fun p => p.1 * n134V h D k u (p.2 :: w)).sum).sum +
      ([[5], [6]].map fun w => n134Log2  w *
        ((n134Pole2 u h D k).map fun p => p.1 * n134V h D k u (p.2 :: w)).sum).sum) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ -((h * D ^ 2 + 3 * h * D * k + h * k ^ 2 + D ^ 3
      + 2 * D ^ 2 * k + D * k ^ 2) / ((h + D) * (D + k) * k)) ∧ u ≠ 1 ∧ u ≠ (h + D) * (D + k) / (h
      * k) ∧ u ≠ h * k / ((h + D) * (D + k)) := by
    simpa [n134Z, hu] using hZ
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  have nE0 : E0 ≠ 0 := fun e => hne.2.2.2.1 (by
    rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨E1, hE1⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have nE1 : E1 ≠ 0 := fun e => hne.2.2.2.2 (by
    rw [hE1] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨C1, hC1⟩ : ∃ C, C = (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) / ((D + k) ^ 2 * k ^
      2) := ⟨_, rfl⟩
  have nC1 : C1 ≠ 0 := by
    rw [hC1]; positivity
  set c := fun i => (n134Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, n134Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, n134Rat]
  have c2 : c 2 = (h + D) / h := by sl_unfold [hc, n134Rat]
  have c4 : c 4 = (h + (D + k)) / (h + u * (D + k)) := by sl_unfold [hc, n134Rat]
  have c5 : c 5 = ((h + D) * (D + k) + h * k) / (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D
    + k) * k)) := by sl_unfold [hc, n134Rat]
  have c6 : c 6 = (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 + (h + D) * k + (h + D)
    * (D + k) + u * ((D + k) * k))) := by
    sl_unfold [hc, n134Rat]
    congr 1; ring
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p2 : 0 < c 2 := by rw [c2]; positivity
  have p4 : 0 < c 4 := by rw [c4]; positivity
  have p5 : 0 < c 5 := by rw [c5]; positivity
  have p6 : 0 < c 6 := by rw [c6]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  have a4 (t : ℝ) (ht : 0 < t) : (i1LastAffine (y t) 4).1 = (t * (h + u * (D + k)) + (h + (D + k)))
      * (t * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) + ((h + D) * (D + k) + h
      * k)) * (t + 1) * (h + (D + k)) / ((D + k) ^ 2 * k ^ 2) := by
    simp [y, i1LastAffine, i1UChart]; field_simp; ring
  have r4 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 4 = (t * (k ^ 2 + (h + D) * k + (h + D) * (D + k)
      + u * ((D + k) * k)) + ((h + D) * (D + k) + h * k)) * (t + 1) * (h + (D + k)) / ((t * (h + u
      * (D + k)) + (h + (D + k))) * k ^ 2) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r13 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 13 = (t * h * (k ^ 2 + (h + D) * k + (h + D) * (D
      + k) + u * ((D + k) * k)) + (h + (D + k)) * ((h + D) * (D + k) + h * k)) * (t + 1) / ((t * (h
      + u * (D + k)) + (h + (D + k))) * k ^ 2) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have rd (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 13 - i1J3Ratio (y t) 4 = -((t + 1) * t * (D + k) *
      (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) / ((t * (h + u * (D + k)) + (h
      + (D + k))) * k ^ 2)) := by
    rw [r13 t ht, r4 t ht]; field_simp; ring
  have h1 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 3 / i1J3Ratio (y t) 13 =
      ((n134Pole1 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d3 hh hH hG hk hu ht, r13 t ht]
    simp only [n134Pole1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c1, c2, c6, ←
      hE0, ← hE1]
    field_simp
    subst hE0 hE1; ring
  have h2 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 3 / (i1J3Ratio (y t) 13 - i1J3Ratio
    (y t) 4) =
      ((n134Pole2 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d3 hh hH hG hk hu ht, rd t ht]
    simp only [n134Pole2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c1, c2]
    field_simp
    subst hE0 hE1; ring
  have h3 (t : ℝ) (ht : 0 < t) : log ((i1LastAffine (y t) 4).1) =
      ([[], [1], [4], [5]].map fun w => n134Log1 h D k w * mword (w.map c) t).sum := by
    have e : (i1LastAffine (y t) 4).1 = C1 * linProd [(1, c 1), (1, c 4), (1, c 5)] t := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_one]
      rw [a4 t ht, hC1, c1, c4, c5]; field_simp
    rw [e, log_linProd nC1 _ (by simp [p1, p4, p5]) ht]
    simp [n134Log1, hC1]
  have h4 (t : ℝ) (ht : 0 < t) : log (i1J3Ratio (y t) 13 / i1J3Ratio (y t) 4) =
      ([[5], [6]].map fun w => n134Log2  w * mword (w.map c) t).sum := by
    have e : i1J3Ratio (y t) 13 / i1J3Ratio (y t) 4 = 1 * linProd [(-1, c 5), (1, c 6)] t := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_one, zpow_neg]
      rw [r13 t ht, r4 t ht, c5, c6]; field_simp
    rw [e, log_linProd one_ne_zero _ (by simp [p5, p6]) ht]
    simp [n134Log2]
  have k1 : ∀ w ∈ ([[], [1], [4], [5]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n134Pole1 u h D k, PvOk n134Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [1], [4], [5]] : List (List ℕ)), 3 ∉ w ∧ PvOk n134Tab 3 (1 :: w) ∧ PvOk
      n134Tab 3 (2 :: w) ∧ PvOk n134Tab 3 (6 :: w) := by
      unfold PvOk; decide
    simpa only [n134Pole1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have k2 : ∀ w ∈ ([[5], [6]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n134Pole2 u h D k, PvOk n134Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[5], [6]] : List (List ℕ)), 3 ∉ w ∧ PvOk n134Tab 3 (1 :: w) ∧ PvOk n134Tab 3
      (2 :: w) := by
      unfold PvOk; decide
    simpa only [n134Pole2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have H := n_value (T := n134Tab) (c := fun i => (n134Rat h D k i).val) (d := 3) (u := u)
    (fun w hw => n134_fib hh hH hG hk hN5 hu hZ hw) ha (fun i hi hd => ?_) (Y := y) (row := 3) (P
      := 13) (i := 4)
    (n134Pole1 u h D k) (n134Pole2 u h D k) (n134Log1 h D k) (n134Log2 ) [[], [1], [4], [5]] [[5],
      [6]]
    k1 k2 (by simp [n134Pole1]) (by simp [n134Pole2]) h1 h2 h3 h4
  · exact H
  · simp only [n134Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [n134Rat]; positivity)

end QED.ThreeLoopE
