/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Chart

/-!
# The term `N(12;2)` of the `t` step

`n122_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `n122Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def n122Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | 3 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 4 => ⟨0, 0, [h + (D + k), h + (D + k)], [h, h + (D + k)]⟩
  | 5 => ⟨0, 0, [(h + D) * (h + (D + k)), (h + D) * (h + (D + k))], [h * (h + D), lkQ h D k]⟩
  | _ => ⟨0, 0, [lkQ h D k, lkQ h D k], [h * (h + D), lkQ h D k]⟩

/-- The table. -/
def n122Tab : MwordTable where
  gaps := [(0, 1, []), (0, 4, [(2, 1), (3, -1)]), (0, 5, [(2, 1), (4, -1)]), (0, 6, [(2, 1), (4,
    -1)]), (1, 4, [(3, -1)]), (1, 6, [(4, -1)]), (4, 5, [(0, 1), (2, 1), (3, -1), (4, -1)]), (5, 6,
    [(2, 1), (4, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 3), (0, 3), (0, 4)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + n122Root h D k i)`. -/
noncomputable def n122Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => 1
  | 3 => h / (h + (D + k))
  | 4 => h * (h + D) / lkQ h D k
  | _ => -((h + D) * (D + k) / (h * k))

/-- The positive roots of the kernels. -/
noncomputable def n122Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), (h + D) * (D + k) / (h * k)} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def n122Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | 3 => (h + (D + k)) / h
  | _ => lkQ h D k / (h * (h + D))

/-- A word at infinity in the letters `n122Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def n122V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib n122Tab w.length w).value 0 (n122Lim h D k) fun v =>
    mwordGlues 0 ((n122Z h D k).sort (· ≤ ·)) (v.map (n122Root h D k)) u

/-- The poles of the prefactor of `log a_2`. -/
noncomputable def n122Pole1 (u h D k : ℝ) : List (ℝ × ℕ) := [(h * (D + k) ^ 2 * k / (2 * (h + (D +
    k)) * (h * (h + D) + u * lkQ h D k) * (h + u * (D + k)) * u), 0), (-(h * (D + k) ^ 2 * k / (2 *
    (h + (D + k)) * (h * (h + D) + u * lkQ h D k) * (h + u * (D + k)) * u)), 1)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n122Log1 (u h D k : ℝ) : List ℕ → ℝ
  | [] => log (lkQ h D k * (1 + u) / ((D + k) * k))
  | [0] => 1
  | [1] => 1
  | [6] => 1
  | _ => 0

/-- The poles of the prefactor of `log (r_12 / r_2)`. -/
noncomputable def n122Pole2 (u h D k : ℝ) : List (ℝ × ℕ) := [((D + k) ^ 2 * k / (2 * (h + D) * (h +
    (D + k)) * (h + u * (D + k)) * u), 0), ((D + k) ^ 3 * k / (2 * (h + (D + k)) * (h + u * (D +
    k)) * (u * (h * k) - (h + D) * (D + k)) * u), 1), (-(h * (D + k) ^ 2 * k ^ 2 / (2 * (h + D) *
    (h + (D + k)) * (h + u * (D + k)) * (u * (h * k) - (h + D) * (D + k)))), 5)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n122Log2 (u h D k : ℝ) : List ℕ → ℝ
  | [] => log ((h * (h + D) + u * lkQ h D k) / (lkQ h D k * u))
  | [4] => 1
  | [6] => -1
  | _ => 0

variable {h D k u : ℝ}

theorem n122_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ n122Z h D k) {w : List ℕ} (hw : PvOk n122Tab 3 w) :
    pvWords (fun i => (n122Rat h D k i).val) 3 w u = n122V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = (h + D) * (D + k) / (h *
      k)) : x ∈ n122Z h D k := by
    simp only [n122Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | _ + 5, _ =>
      exact .inr (mZ (by simp only [n122Root, neg_neg]; positivity) (by simp [n122Root]))
    | 2, _ | 3, _ | 4, _ => exact .inl (by simp only [n122Root]; positivity)
  · sl_unfold [n122Rat]; field_simp; ring
  · sl_unfold [n122Rat]; positivity
  · simp only [n122Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [n122Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ (h + D) * (D + k) / (h * k) := by
      simpa [n122Z, hy] using hyZ
    simp only [n122Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg] <;> sl_unfold [n122Rat, n122Root] <;>
      field_simp
    all_goals (try simp only [lkQ]); ring1
  · simp only [n122Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n122Tab, n122Lim] <;> positivity
  · simp only [n122Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n122Tab, n122Rat, n122Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- **The term `d_2 N(12;2)`.** The finite part of its `t` integral is a sum of words in `u`. -/
theorem n122_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ n122Z h D k) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * (t * (1 + t) ^ 2 * (i1J3D y 2 * i1J3N y 12 2))) a
      (([[], [0], [1], [6]].map fun w => n122Log1 u h D k w *
        ((n122Pole1 u h D k).map fun p => p.1 * n122V h D k u (p.2 :: w)).sum).sum +
      ([[], [4], [6]].map fun w => n122Log2 u h D k w *
        ((n122Pole2 u h D k).map fun p => p.1 * n122V h D k u (p.2 :: w)).sum).sum) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ (h + D) * (D + k) / (h * k) := by
    simpa [n122Z, hu] using hZ
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  have nE0 : E0 ≠ 0 := fun e => hne.2 (by
    rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨C1, hC1⟩ : ∃ C, C = lkQ h D k * (1 + u) / ((D + k) * k) := ⟨_, rfl⟩
  have nC1 : C1 ≠ 0 := by
    rw [hC1]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C, C = (h * (h + D) + u * lkQ h D k) / (lkQ h D k * u) := ⟨_, rfl⟩
  have nC2 : C2 ≠ 0 := by
    rw [hC2]; positivity
  set c := fun i => (n122Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, n122Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, n122Rat]
  have c4 : c 4 = (h + (D + k)) * (1 + u) / (h + u * (h + (D + k))) := by
    sl_unfold [hc, n122Rat]
    congr 1; ring
  have c5 : c 5 = (h + D) * (h + (D + k)) * (1 + u) / (h * (h + D) + u * lkQ h D k) := by
    sl_unfold [hc, n122Rat]
    congr 1; ring
  have c6 : c 6 = lkQ h D k * (1 + u) / (h * (h + D) + u * lkQ h D k) := by
    sl_unfold [hc, n122Rat]
    congr 1; ring
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p4 : 0 < c 4 := by rw [c4]; positivity
  have p5 : 0 < c 5 := by rw [c5]; positivity
  have p6 : 0 < c 6 := by rw [c6]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  have a2 (t : ℝ) (ht : 0 < t) : (i1LastAffine (y t) 2).1 = (t * (h * (h + D) + u * lkQ h D k) +
      lkQ h D k * (1 + u)) * (t + 1) * t / ((D + k) * k) := by
    simp [y, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r2 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 2 = (t * (h * (h + D) + u * lkQ h D k) + lkQ h D k
      * (1 + u)) * (t + 1) / ((t * (h + u * (h + (D + k))) + (h + (D + k)) * (1 + u)) * k) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r12 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 12 = (t + 1) * (h * (h + D) + u * lkQ h D k) /
      ((h + (D + k)) * k * u) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have rd (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 12 - i1J3Ratio (y t) 2 = (t * (h * (h + D) + u *
      lkQ h D k) + (h + D) * (h + (D + k)) * (1 + u)) * (t + 1) * h / ((t * (h + u * (h + (D + k)))
      + (h + (D + k)) * (1 + u)) * (h + (D + k)) * k * u) := by
    rw [r12 t ht, r2 t ht]; field_simp; simp only [lkQ]; ring
  have h1 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 2 / i1J3Ratio (y t) 12 =
      ((n122Pole1 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d2 hh hH hG hk hu ht, r12 t ht]
    simp only [n122Pole1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c0, c1,
      add_zero]
    field_simp
    subst hE0; ring
  have h2 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 2 / (i1J3Ratio (y t) 12 - i1J3Ratio
    (y t) 2) =
      ((n122Pole2 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d2 hh hH hG hk hu ht, rd t ht]
    simp only [n122Pole2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c0, c1, c5,
      add_zero, ← hE0]
    field_simp
    subst hE0; simp only [lkQ]; ring
  have h3 (t : ℝ) (ht : 0 < t) : log ((i1LastAffine (y t) 2).1) =
      ([[], [0], [1], [6]].map fun w => n122Log1 u h D k w * mword (w.map c) t).sum := by
    have e : (i1LastAffine (y t) 2).1 = t * (C1 * linProd [(1, c 1), (1, c 6)] t) := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_one]
      rw [a2 t ht, hC1, c1, c6]; field_simp
    rw [e, log_mul ht.ne' (mul_ne_zero nC1 (linProd_facts (by simp [p1, p6]) ht.le).1.ne'),
      log_linProd nC1 _ (by simp [p1, p6]) ht, ← mword_zero_log]
    simp [n122Log1, hC1, c0]; ring
  have h4 (t : ℝ) (ht : 0 < t) : log (i1J3Ratio (y t) 12 / i1J3Ratio (y t) 2) =
      ([[], [4], [6]].map fun w => n122Log2 u h D k w * mword (w.map c) t).sum := by
    have e : i1J3Ratio (y t) 12 / i1J3Ratio (y t) 2 = C2 * linProd [(1, c 4), (-1, c 6)] t := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_one, zpow_neg]
      rw [r12 t ht, r2 t ht, hC2, c4, c6]; field_simp
    rw [e, log_linProd nC2 _ (by simp [p4, p6]) ht]
    simp [n122Log2, hC2]
  have k1 : ∀ w ∈ ([[], [0], [1], [6]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n122Pole1 u h D k, PvOk n122Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [0], [1], [6]] : List (List ℕ)), 3 ∉ w ∧ PvOk n122Tab 3 (0 :: w) ∧ PvOk
      n122Tab 3 (1 :: w) := by
      unfold PvOk; decide
    simpa only [n122Pole1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have k2 : ∀ w ∈ ([[], [4], [6]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n122Pole2 u h D k, PvOk n122Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [4], [6]] : List (List ℕ)), 3 ∉ w ∧ PvOk n122Tab 3 (0 :: w) ∧ PvOk n122Tab
      3 (1 :: w) ∧ PvOk n122Tab 3 (5 :: w) := by
      unfold PvOk; decide
    simpa only [n122Pole2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have H := n_value (T := n122Tab) (c := fun i => (n122Rat h D k i).val) (d := 3) (u := u)
    (fun w hw => n122_fib hh hH hG hk hu hZ hw) ha (fun i hi hd => ?_) (Y := y) (row := 2) (P :=
      12) (i := 2)
    (n122Pole1 u h D k) (n122Pole2 u h D k) (n122Log1 u h D k) (n122Log2 u h D k) [[], [0], [1],
      [6]] [[], [4], [6]]
    k1 k2 (by simp [n122Pole1]) (by simp [n122Pole2]) h1 h2 h3 h4
  · exact H
  · simp only [n122Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [n122Rat]; positivity)

end QED.ThreeLoopE
