/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Chart

/-!
# The term `N(12;3)` of the `t` step

`n123_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `n123Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def n123Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | _ => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩

/-- The table. -/
def n123Tab : MwordTable where
  gaps := [(0, 1, [])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + n123Root h D k i)`. -/
noncomputable def n123Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | _ => -(h * (h + D) / ((D + k) * k))

/-- The positive roots of the kernels. -/
noncomputable def n123Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k)} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def n123Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | _ => (h + (D + k)) / h

/-- A word at infinity in the letters `n123Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def n123V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib n123Tab w.length w).value 0 (n123Lim h D k) fun v =>
    mwordGlues 0 ((n123Z h D k).sort (· ≤ ·)) (v.map (n123Root h D k)) u

/-- The poles of the prefactor of `log a_3`. -/
noncomputable def n123Pole1 (u h D k : ℝ) : List (ℝ × ℕ) := [(h * (D + k) ^ 2 * k / (2 * (h + (D +
    k)) * (h * (h + D) + u * lkQ h D k) * (h + u * (D + k)) * u), 0), (-(h * (D + k) ^ 2 * k / (2 *
    (h + (D + k)) * (h * (h + D) + u * lkQ h D k) * (h + u * (D + k)) * u)), 1)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n123Log1 (h D k : ℝ) : List ℕ → ℝ
  | [] => log (lkQ h D k / ((D + k) * k))
  | [1] => 2
  | _ => 0

/-- The poles of the prefactor of `log (r_12 / r_3)`. -/
noncomputable def n123Pole2 (u h D k : ℝ) : List (ℝ × ℕ) := [((D + k) ^ 2 * k / (2 * (h + D) * (h +
    (D + k)) * (h + u * (D + k)) * u), 0), (-((D + k) ^ 2 * k / (2 * (h + D) * (h + (D + k)) * (h +
    u * (D + k)) * u)), 1)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n123Log2 (u h D k : ℝ) : List ℕ → ℝ
  | [] => log ((h * (h + D) + u * lkQ h D k) / (lkQ h D k * u))
  | _ => 0

variable {h D k u : ℝ}

theorem n123_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ n123Z h D k) {w : List ℕ} (hw : PvOk n123Tab 3 w) :
    pvWords (fun i => (n123Rat h D k i).val) 3 w u = n123V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k)) : x ∈ n123Z h D k := by
    simp only [n123Z, Finset.mem_filter, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | _ + 1, _ =>
      exact .inr (mZ (by simp only [n123Root, neg_neg]; positivity) (by simp [n123Root]))
  · sl_unfold [n123Rat]; field_simp; ring
  · sl_unfold [n123Rat]; positivity
  · simp only [n123Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [n123Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) := by
      simpa [n123Z, hy] using hyZ
    simp only [n123Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    simp only [SlGap, List.map_nil, List.sum_nil]; sl_unfold [n123Rat, n123Root]
  · simp only [n123Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n123Tab, n123Lim] <;> positivity
  · simp only [n123Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n123Tab, n123Rat, n123Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- **The term `-d_2 N(12;3)`.** The finite part of its `t` integral is a sum of words in `u`. -/
theorem n123_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ n123Z h D k) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * (t * (1 + t) ^ 2 * -(i1J3D y 2 * i1J3N y 12 3))) a
      (-(([[], [1]].map fun w => n123Log1 h D k w *
        ((n123Pole1 u h D k).map fun p => p.1 * n123V h D k u (p.2 :: w)).sum).sum +
      ([[], ].map fun w => n123Log2 u h D k w *
        ((n123Pole2 u h D k).map fun p => p.1 * n123V h D k u (p.2 :: w)).sum).sum)) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) := by
    simpa [n123Z, hu] using hZ
  obtain ⟨C1, hC1⟩ : ∃ C, C = lkQ h D k / ((D + k) * k) := ⟨_, rfl⟩
  have nC1 : C1 ≠ 0 := by
    rw [hC1]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C, C = (h * (h + D) + u * lkQ h D k) / (lkQ h D k * u) := ⟨_, rfl⟩
  have nC2 : C2 ≠ 0 := by
    rw [hC2]; positivity
  set c := fun i => (n123Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, n123Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, n123Rat]
  have p1 : 0 < c 1 := by rw [c1]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  have a3 (t : ℝ) (ht : 0 < t) : (i1LastAffine (y t) 3).1 = (t + 1) ^ 2 * lkQ h D k / ((D + k) * k)
      := by
    simp [y, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r3 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 3 = (t + 1) * lkQ h D k / ((h + (D + k)) * k) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r12 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 12 = (t + 1) * (h * (h + D) + u * lkQ h D k) /
      ((h + (D + k)) * k * u) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have rd (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 12 - i1J3Ratio (y t) 3 = (t + 1) * (h + D) * h /
      ((h + (D + k)) * k * u) := by
    rw [r12 t ht, r3 t ht]; field_simp; simp only [lkQ]; ring
  have h1 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 2 / i1J3Ratio (y t) 12 =
      ((n123Pole1 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d2 hh hH hG hk hu ht, r12 t ht]
    simp only [n123Pole1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c0, c1,
      add_zero]
    field_simp
    ring
  have h2 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 2 / (i1J3Ratio (y t) 12 - i1J3Ratio
    (y t) 3) =
      ((n123Pole2 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d2 hh hH hG hk hu ht, rd t ht]
    simp only [n123Pole2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c0, c1,
      add_zero]
    field_simp
    ring
  have h3 (t : ℝ) (ht : 0 < t) : log ((i1LastAffine (y t) 3).1) =
      ([[], [1]].map fun w => n123Log1 h D k w * mword (w.map c) t).sum := by
    have e : (i1LastAffine (y t) 3).1 = C1 * linProd [(2, c 1)] t := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_ofNat]
      rw [a3 t ht, hC1, c1]; field_simp
    rw [e, log_linProd nC1 _ (by simp [p1]) ht]
    simp [n123Log1, hC1]
  have h4 (t : ℝ) (ht : 0 < t) : log (i1J3Ratio (y t) 12 / i1J3Ratio (y t) 3) =
      ([[], ].map fun w => n123Log2 u h D k w * mword (w.map c) t).sum := by
    have e : i1J3Ratio (y t) 12 / i1J3Ratio (y t) 3 = C2 * linProd [] t := by
      simp only [linProd, List.map_nil, List.prod_nil, mul_one]
      rw [r12 t ht, r3 t ht, hC2, ]; field_simp
    rw [e, log_linProd nC2 _ (by simp []) ht]
    simp [n123Log2, hC2]
  have k1 : ∀ w ∈ ([[], [1]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n123Pole1 u h D k, PvOk n123Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [1]] : List (List ℕ)), 3 ∉ w ∧ PvOk n123Tab 3 (0 :: w) ∧ PvOk n123Tab 3 (1
      :: w) := by
      unfold PvOk; decide
    simpa only [n123Pole1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have k2 : ∀ w ∈ ([[], ] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n123Pole2 u h D k, PvOk n123Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], ] : List (List ℕ)), 3 ∉ w ∧ PvOk n123Tab 3 (0 :: w) ∧ PvOk n123Tab 3 (1 ::
      w) := by
      unfold PvOk; decide
    simpa only [n123Pole2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have H := n_value (T := n123Tab) (c := fun i => (n123Rat h D k i).val) (d := 3) (u := u)
    (fun w hw => n123_fib hh hH hG hk hu hZ hw) ha (fun i hi hd => ?_) (Y := y) (row := 2) (P :=
      12) (i := 3)
    (n123Pole1 u h D k) (n123Pole2 u h D k) (n123Log1 h D k) (n123Log2 u h D k) [[], [1]] [[], ]
    k1 k2 (by simp [n123Pole1]) (by simp [n123Pole2]) h1 h2 h3 h4
  · exact (hasPVFP_neg H).congr (b := 0) ha fun t _ _ _ => by ring
  · simp only [n123Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [n123Rat]; positivity)

end QED.ThreeLoopE
