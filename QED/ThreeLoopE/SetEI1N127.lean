/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Chart

/-!
# The term `N(12;7)` of the `t` step

`n127_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `n127Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def n127Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | _ => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩

/-- The table. -/
def n127Tab : MwordTable where
  gaps := [(0, 1, [])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + n127Root h D k i)`. -/
noncomputable def n127Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | _ => -(h * k / ((h + D) * (D + k)))

/-- The positive roots of the kernels. -/
noncomputable def n127Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), h * k / ((h + D) * (D + k))} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def n127Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | _ => (h + (D + k)) / h

/-- A word at infinity in the letters `n127Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def n127V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib n127Tab w.length w).value 0 (n127Lim h D k) fun v =>
    mwordGlues 0 ((n127Z h D k).sort (· ≤ ·)) (v.map (n127Root h D k)) u

/-- The poles of the prefactor of `log a_7`. -/
noncomputable def n127Pole1 (u h D k : ℝ) : List (ℝ × ℕ) := [(h * (D + k) ^ 2 * k / (2 * (h + (D +
    k)) * (h * (h + D) + u * lkQ h D k) * (h + u * (D + k)) * u), 0), (-(h * (D + k) ^ 2 * k / (2 *
    (h + (D + k)) * (h * (h + D) + u * lkQ h D k) * (h + u * (D + k)) * u)), 1)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n127Log1 (h D k : ℝ) : List ℕ → ℝ
  | [] => log ((h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) / ((D + k) ^ 2 * k ^ 2))
  | [1] => 3
  | _ => 0

/-- The poles of the prefactor of `log (r_12 / r_7)`. -/
noncomputable def n127Pole2 (u h D k : ℝ) : List (ℝ × ℕ) := [(-(h * (D + k) ^ 2 * k ^ 2 / (2 * (h +
    D) * (h + (D + k)) * (h + u * (D + k)) * (u * ((h + D) * (D + k)) - h * k) * u)), 0), (h * (D +
    k) ^ 2 * k ^ 2 / (2 * (h + D) * (h + (D + k)) * (h + u * (D + k)) * (u * ((h + D) * (D + k)) -
    h * k) * u), 1)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n127Log2 (u h D k : ℝ) : List ℕ → ℝ
  | [] => log (k * (h * (h + D) + u * lkQ h D k) / ((h + (D + k)) * ((h + D) * (D + k) + h * k) *
      u))
  | _ => 0

variable {h D k u : ℝ}

theorem n127_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ n127Z h D k) {w : List ℕ} (hw : PvOk n127Tab 3 w) :
    pvWords (fun i => (n127Rat h D k i).val) 3 w u = n127V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = h * k / ((h + D) * (D +
      k))) : x ∈ n127Z h D k := by
    simp only [n127Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | _ + 2, _ =>
      exact .inr (mZ (by simp only [n127Root, neg_neg]; positivity) (by simp [n127Root]))
  · sl_unfold [n127Rat]; field_simp; ring
  · sl_unfold [n127Rat]; positivity
  · simp only [n127Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [n127Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ h * k / ((h + D) * (D + k)) := by
      simpa [n127Z, hy] using hyZ
    simp only [n127Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    simp only [SlGap, List.map_nil, List.sum_nil]; sl_unfold [n127Rat, n127Root]
  · simp only [n127Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n127Tab, n127Lim] <;> positivity
  · simp only [n127Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n127Tab, n127Rat, n127Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- **The term `d_2 N(12;7)`.** The finite part of its `t` integral is a sum of words in `u`. -/
theorem n127_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ n127Z h D k) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * (t * (1 + t) ^ 2 * (i1J3D y 2 * i1J3N y 12 7))) a
      (([[], [1]].map fun w => n127Log1 h D k w *
        ((n127Pole1 u h D k).map fun p => p.1 * n127V h D k u (p.2 :: w)).sum).sum +
      ([[], ].map fun w => n127Log2 u h D k w *
        ((n127Pole2 u h D k).map fun p => p.1 * n127V h D k u (p.2 :: w)).sum).sum) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ h * k / ((h + D) * (D + k)) := by
    simpa [n127Z, hu] using hZ
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have nE0 : E0 ≠ 0 := fun e => hne.2 (by
    rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨C1, hC1⟩ : ∃ C, C = (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) / ((D + k) ^ 2 * k ^
      2) := ⟨_, rfl⟩
  have nC1 : C1 ≠ 0 := by
    rw [hC1]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C, C = k * (h * (h + D) + u * lkQ h D k) / ((h + (D + k)) * ((h + D) * (D +
      k) + h * k) * u) := ⟨_, rfl⟩
  have nC2 : C2 ≠ 0 := by
    rw [hC2]; positivity
  set c := fun i => (n127Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, n127Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, n127Rat]
  have p1 : 0 < c 1 := by rw [c1]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  have a7 (t : ℝ) (ht : 0 < t) : (i1LastAffine (y t) 7).1 = (t + 1) ^ 3 * ((h + D) * (D + k) + h *
      k) * (h + (D + k)) ^ 2 / ((D + k) ^ 2 * k ^ 2) := by
    simp [y, i1LastAffine, i1UChart]; field_simp; ring
  have r7 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 7 = (t + 1) * ((h + D) * (D + k) + h * k) / (k ^
      2) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r12 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 12 = (t + 1) * (h * (h + D) + u * lkQ h D k) /
      ((h + (D + k)) * k * u) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have rd (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 12 - i1J3Ratio (y t) 7 = -((t + 1) * (h + D) * (u
      * ((h + D) * (D + k)) - h * k) / ((h + (D + k)) * k ^ 2 * u)) := by
    rw [r12 t ht, r7 t ht]; field_simp; simp only [lkQ]; ring
  have h1 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 2 / i1J3Ratio (y t) 12 =
      ((n127Pole1 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d2 hh hH hG hk hu ht, r12 t ht]
    simp only [n127Pole1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c0, c1,
      add_zero]
    field_simp
    subst hE0; ring
  have h2 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 2 / (i1J3Ratio (y t) 12 - i1J3Ratio
    (y t) 7) =
      ((n127Pole2 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d2 hh hH hG hk hu ht, rd t ht]
    simp only [n127Pole2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c0, c1,
      add_zero, ← hE0]
    field_simp
    subst hE0; ring
  have h3 (t : ℝ) (ht : 0 < t) : log ((i1LastAffine (y t) 7).1) =
      ([[], [1]].map fun w => n127Log1 h D k w * mword (w.map c) t).sum := by
    have e : (i1LastAffine (y t) 7).1 = C1 * linProd [(3, c 1)] t := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_ofNat]
      rw [a7 t ht, hC1, c1]; field_simp
    rw [e, log_linProd nC1 _ (by simp [p1]) ht]
    simp [n127Log1, hC1]
  have h4 (t : ℝ) (ht : 0 < t) : log (i1J3Ratio (y t) 12 / i1J3Ratio (y t) 7) =
      ([[], ].map fun w => n127Log2 u h D k w * mword (w.map c) t).sum := by
    have e : i1J3Ratio (y t) 12 / i1J3Ratio (y t) 7 = C2 * linProd [] t := by
      simp only [linProd, List.map_nil, List.prod_nil, mul_one]
      rw [r12 t ht, r7 t ht, hC2, ]; field_simp
    rw [e, log_linProd nC2 _ (by simp []) ht]
    simp [n127Log2, hC2]
  have k1 : ∀ w ∈ ([[], [1]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n127Pole1 u h D k, PvOk n127Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [1]] : List (List ℕ)), 3 ∉ w ∧ PvOk n127Tab 3 (0 :: w) ∧ PvOk n127Tab 3 (1
      :: w) := by
      unfold PvOk; decide
    simpa only [n127Pole1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have k2 : ∀ w ∈ ([[], ] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n127Pole2 u h D k, PvOk n127Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], ] : List (List ℕ)), 3 ∉ w ∧ PvOk n127Tab 3 (0 :: w) ∧ PvOk n127Tab 3 (1 ::
      w) := by
      unfold PvOk; decide
    simpa only [n127Pole2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have H := n_value (T := n127Tab) (c := fun i => (n127Rat h D k i).val) (d := 3) (u := u)
    (fun w hw => n127_fib hh hH hG hk hu hZ hw) ha (fun i hi hd => ?_) (Y := y) (row := 2) (P :=
      12) (i := 7)
    (n127Pole1 u h D k) (n127Pole2 u h D k) (n127Log1 h D k) (n127Log2 u h D k) [[], [1]] [[], ]
    k1 k2 (by simp [n127Pole1]) (by simp [n127Pole2]) h1 h2 h3 h4
  · exact H
  · simp only [n127Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [n127Rat]; positivity)

end QED.ThreeLoopE
