/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1PoleTerm

/-!
# The term `N(8;2)` of the `t` step

`n82_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at the
roots `n82Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def n82Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | 3 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 4 => ⟨0, 0, [h + (D + k)], [h, D + k]⟩
  | 5 => ⟨0, 0, [h + (D + k), h + (D + k)], [h, h + (D + k)]⟩
  | 6 => ⟨0, 0, [(h + D) * (h + (D + k)), (h + D) * (h + (D + k))], [h * (h + D), lkQ h D k]⟩
  | _ => ⟨0, 0, [lkQ h D k, lkQ h D k], [h * (h + D), lkQ h D k]⟩

/-- The table. -/
def n82Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, []), (0, 4, [(2, -1)]), (0, 5, [(3, 1), (4, -1)]), (0, 6,
    [(3, 1), (5, -1)]), (0, 7, [(3, 1), (5, -1)]), (1, 4, [(6, 1), (2, -1)]), (1, 5, [(4, -1)]),
    (1, 7, [(5, -1)]), (2, 4, [(7, 1), (2, -1)]), (2, 5, [(8, 1), (4, -1)]), (2, 7, [(9, 1), (5,
    -1)]), (4, 6, [(0, 1), (7, 1), (2, -1), (5, -1)]), (5, 6, [(0, 1), (3, 1), (4, -1), (5, -1)]),
    (6, 7, [(3, 1), (5, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 4)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + n82Root h D k i)`. -/
noncomputable def n82Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => h / (D + k)
  | 3 => 1
  | 4 => h / (h + (D + k))
  | 5 => h * (h + D) / lkQ h D k
  | 6 => -1
  | 7 => -(h * k / ((h + D) * (D + k)))
  | 8 => -(h * k / (D * (h + (D + k))))
  | 9 => -(h * k * ((h + D) + h) / (D * lkQ h D k))
  | _ => -((h + D) * (D + k) / (h * k))

/-- The positive roots of the kernels. -/
noncomputable def n82Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), 1, h * k / ((h + D) * (D + k)), h * k / (D * (h + (D + k))), h * k
    * ((h + D) + h) / (D * lkQ h D k), (h + D) * (D + k) / (h * k)} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def n82Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | 3 => (h + (D + k)) / h
  | _ => lkQ h D k / (h * (h + D))

/-- A word at infinity in the letters `n82Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def n82V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib n82Tab w.length w).value 0 (n82Lim h D k) fun v =>
    mwordGlues 0 ((n82Z h D k).sort (· ≤ ·)) (v.map (n82Root h D k)) u

/-- The poles of the prefactor of `log a_2`. -/
noncomputable def n82Pole1 (u h D k : ℝ) : List (ℝ × ℕ) := [(-((D + k) ^ 2 * k * (h + (D + k) + u *
    (D + k)) / (2 * (h + (D + k)) * (h + u * (D + k)) * (u * ((h + D) * (D + k)) - h * k))), 0),
    (-((D + k) ^ 3 * k ^ 2 / (2 * D * (h + (D + k)) * (h + u * (D + k)) * (u * ((h + D) * (D + k))
    - h * k))), 1), (-((D + k) ^ 3 * k * (u * (D * (D + k)) - h * k) / (2 * D * h * (h + (D + k)) *
    (h + u * (D + k)) * (u * ((h + D) * (D + k)) - h * k))), 2)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n82Log1 (u h D k : ℝ) : List ℕ → ℝ
  | [] => log (lkQ h D k * (1 + u) / ((D + k) * k))
  | [0] => 1
  | [1] => 1
  | [7] => 1
  | _ => 0

/-- The poles of the prefactor of `log (r_8 / r_2)`. -/
noncomputable def n82Pole2 (u h D k : ℝ) : List (ℝ × ℕ) := [(-((D + k) ^ 2 * k / (2 * (h + D) * (h
    + (D + k)) * (h + u * (D + k)))), 0), ((D + k) ^ 3 * k ^ 2 / (2 * D * (h + (D + k)) * (h + u *
    (D + k)) * (u * (h * k) - (h + D) * (D + k))), 1), ((D + k) ^ 3 * k * (u * (D * (h + (D + k)))
    - h * k) / (2 * D * (h + D) * (h + (D + k)) * (h + u * (D + k)) * (u * ((h + D) * (D + k)) - h
    * k)), 2), (-(h * (D + k) ^ 2 * k ^ 2 * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k)
    * k)) * u / (2 * (h + D) * (h + (D + k)) * (h + u * (D + k)) * (u * ((h + D) * (D + k)) - h *
    k) * (u * (h * k) - (h + D) * (D + k)))), 6)]

/-- The coefficients of the words of this logarithm. -/
noncomputable def n82Log2 (u h D k : ℝ) : List ℕ → ℝ
  | [] => log (-((u * ((h + D) * (D + k)) - h * k) / (lkQ h D k)))
  | [4] => -1
  | [5] => 1
  | [7] => -1
  | _ => 0

variable {h D k u : ℝ}

theorem n82_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (hZ : u ∉ n82Z h D k) {w : List ℕ} (hw : PvOk n82Tab 3 w) :
    pvWords (fun i => (n82Rat h D k i).val) 3 w u = n82V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = 1 ∨ x = h * k / ((h + D)
      * (D + k)) ∨ x = h * k / (D * (h + (D + k))) ∨ x = h * k * ((h + D) + h) / (D * lkQ h D k) ∨
      x = (h + D) * (D + k) / (h * k)) : x ∈ n82Z h D k := by
    simp only [n82Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 6, _ | 7, _ | _ + 10, _ =>
      exact .inr (mZ (by simp only [n82Root, neg_neg]; positivity) (by simp [n82Root]))
    | 2, _ | 3, _ | 4, _ | 5, _ => exact .inl (by simp only [n82Root]; positivity)
    | 8, _ =>
      rcases hD.lt_or_gt with h' | h'
      · exact .inl (by simp only [n82Root]; exact neg_pos.2 (div_neg_of_pos_of_neg (by positivity)
          (mul_neg_of_neg_of_pos h' (by positivity))))
      · exact .inr (mZ (by simp only [n82Root, neg_neg]; positivity) (by simp [n82Root]))
    | 9, _ =>
      rcases hD.lt_or_gt with h' | h'
      · exact .inl (by simp only [n82Root]; exact neg_pos.2 (div_neg_of_pos_of_neg (by positivity)
          (mul_neg_of_neg_of_pos h' (by positivity))))
      · exact .inr (mZ (by simp only [n82Root, neg_neg]; positivity) (by simp [n82Root]))
  · sl_unfold [n82Rat]; field_simp; ring
  · sl_unfold [n82Rat]; positivity
  · simp only [n82Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [n82Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ 1 ∧ y ≠ h * k / ((h + D) * (D + k)) ∧ y ≠ h *
        k / (D * (h + (D + k))) ∧ y ≠ h * k * ((h + D) + h) / (D * lkQ h D k) ∧ y ≠ (h + D) * (D +
        k) / (h * k) := by
      simpa [n82Z, hy] using hyZ
    have n6 : y + -1 ≠ 0 := fun h => hne.2.1 (by linarith)
    obtain ⟨Δ7, hΔ7⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
    have n7 : Δ7 ≠ 0 := fun h => hne.2.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e7 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ7 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ7]; field_simp; ring
    obtain ⟨Δ8, hΔ8⟩ : ∃ Δ, Δ = y * (D * (h + (D + k))) - h * k := ⟨_, rfl⟩
    have n8 : Δ8 ≠ 0 := fun h => hne.2.2.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e8 : (y + -(h * k / (D * (h + (D + k)))))⁻¹ = (D * (h + (D + k))) / Δ8 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ8]; field_simp; ring
    obtain ⟨Δ9, hΔ9⟩ : ∃ Δ, Δ = y * (D * lkQ h D k) - h * k * ((h + D) + h) := ⟨_, rfl⟩
    have n9 : Δ9 ≠ 0 := fun h => hne.2.2.2.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e9 : (y + -(h * k * ((h + D) + h) / (D * lkQ h D k)))⁻¹ = (D * lkQ h D k) / Δ9 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ9]; field_simp; ring
    simp only [n82Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg] <;> sl_unfold [n82Rat, n82Root] <;>
      (try simp only [e7, e8, e9]) <;> field_simp
    all_goals subst hΔ7 hΔ8 hΔ9; (try simp only [lkQ]); ring1
  · simp only [n82Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n82Tab, n82Lim] <;> positivity
  · simp only [n82Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [n82Tab, n82Rat, n82Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- **The term `-d_0 N(8;2)`.** The finite part of its `t` integral is a sum of words in `u`. -/
theorem n82_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hD : D ≠ 0) (hu : 0 < u) (hZ : u ∉ n82Z h D k) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * (t * (1 + t) ^ 2 * -(i1J3D y 0 * i1J3N y 8 2))) a
      (-(([[], [0], [1], [7]].map fun w => n82Log1 u h D k w *
        ((n82Pole1 u h D k).map fun p => p.1 * n82V h D k u (p.2 :: w)).sum).sum +
      ([[], [4], [5], [7]].map fun w => n82Log2 u h D k w *
        ((n82Pole2 u h D k).map fun p => p.1 * n82V h D k u (p.2 :: w)).sum).sum)) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ 1 ∧ u ≠ h * k / ((h + D) * (D + k)) ∧ u ≠ h * k
      / (D * (h + (D + k))) ∧ u ≠ h * k * ((h + D) + h) / (D * lkQ h D k) ∧ u ≠ (h + D) * (D + k) /
      (h * k) := by
    simpa [n82Z, hu] using hZ
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have nE0 : E0 ≠ 0 := fun e => hne.2.2.1 (by
    rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨E1, hE1⟩ : ∃ E, E = u * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
  have nE1 : E1 ≠ 0 := fun e => hne.2.2.2.2.2 (by
    rw [hE1] at e; rw [eq_div_iff (by positivity)]; linarith)
  obtain ⟨C1, hC1⟩ : ∃ C, C = lkQ h D k * (1 + u) / ((D + k) * k) := ⟨_, rfl⟩
  have nC1 : C1 ≠ 0 := by
    rw [hC1]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C, C = -((u * ((h + D) * (D + k)) - h * k) / (lkQ h D k)) := ⟨_, rfl⟩
  have nC2 : C2 ≠ 0 := by
    rw [hC2]; simp only [← hE0]; exact neg_ne_zero.2 (by positivity)
  set c := fun i => (n82Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, n82Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, n82Rat]
  have c2 : c 2 = (h + D) / h := by sl_unfold [hc, n82Rat]
  have c4 : c 4 = (h + (D + k)) / (h + u * (D + k)) := by sl_unfold [hc, n82Rat]
  have c5 : c 5 = (h + (D + k)) * (1 + u) / (h + u * (h + (D + k))) := by
    sl_unfold [hc, n82Rat]
    congr 1; ring
  have c6 : c 6 = (h + D) * (h + (D + k)) * (1 + u) / (h * (h + D) + u * lkQ h D k) := by
    sl_unfold [hc, n82Rat]
    congr 1; ring
  have c7 : c 7 = lkQ h D k * (1 + u) / (h * (h + D) + u * lkQ h D k) := by
    sl_unfold [hc, n82Rat]
    congr 1; ring
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p2 : 0 < c 2 := by rw [c2]; positivity
  have p4 : 0 < c 4 := by rw [c4]; positivity
  have p5 : 0 < c 5 := by rw [c5]; positivity
  have p6 : 0 < c 6 := by rw [c6]; positivity
  have p7 : 0 < c 7 := by rw [c7]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  have a2 (t : ℝ) (ht : 0 < t) : (i1LastAffine (y t) 2).1 = (t * (h * (h + D) + u * lkQ h D k) +
      lkQ h D k * (1 + u)) * (t + 1) * t / ((D + k) * k) := by
    simp [y, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r2 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 2 = (t * (h * (h + D) + u * lkQ h D k) + lkQ h D k
      * (1 + u)) * (t + 1) / ((t * (h + u * (h + (D + k))) + (h + (D + k)) * (1 + u)) * k) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r8 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 8 = -((t + 1) * (u * ((h + D) * (D + k)) - h * k)
      / ((t * (h + u * (D + k)) + (h + (D + k))) * k)) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have rd (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 8 - i1J3Ratio (y t) 2 = -((t * (h * (h + D) + u *
      lkQ h D k) + (h + D) * (h + (D + k)) * (1 + u)) * (t * (h + u * (D + k)) + (h + (D + k) + u *
      (D + k))) * (t + 1) / ((t * (h + u * (D + k)) + (h + (D + k))) * (t * (h + u * (h + (D + k)))
      + (h + (D + k)) * (1 + u)) * k)) := by
    rw [r8 t ht, r2 t ht]; field_simp; simp only [lkQ]; ring
  have h1 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 0 / i1J3Ratio (y t) 8 =
      ((n82Pole1 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d0 hh hH hG hk hu ht, r8 t ht]
    simp only [n82Pole1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c0, c1, c2,
      add_zero, ← hE0]
    field_simp
    subst hE0 hE1; ring
  have h2 (t : ℝ) (ht : 0 < t) : t * (1 + t) ^ 2 * i1J3D (y t) 0 / (i1J3Ratio (y t) 8 - i1J3Ratio
    (y t) 2) =
      ((n82Pole2 u h D k).map fun p => p.1 * (t + c p.2)⁻¹).sum := by
    rw [chart_d0 hh hH hG hk hu ht, rd t ht]
    simp only [n82Pole2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c0, c1, c2, c6,
      add_zero, ← hE0, ← hE1]
    field_simp
    subst hE0 hE1; simp only [lkQ]; ring
  have h3 (t : ℝ) (ht : 0 < t) : log ((i1LastAffine (y t) 2).1) =
      ([[], [0], [1], [7]].map fun w => n82Log1 u h D k w * mword (w.map c) t).sum := by
    have e : (i1LastAffine (y t) 2).1 = t * (C1 * linProd [(1, c 1), (1, c 7)] t) := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_one]
      rw [a2 t ht, hC1, c1, c7]; field_simp
    rw [e, log_mul ht.ne' (mul_ne_zero nC1 (linProd_facts (by simp [p1, p7]) ht.le).1.ne'),
      log_linProd nC1 _ (by simp [p1, p7]) ht, ← mword_zero_log]
    simp [n82Log1, hC1, c0]; ring
  have h4 (t : ℝ) (ht : 0 < t) : log (i1J3Ratio (y t) 8 / i1J3Ratio (y t) 2) =
      ([[], [4], [5], [7]].map fun w => n82Log2 u h D k w * mword (w.map c) t).sum := by
    have e : i1J3Ratio (y t) 8 / i1J3Ratio (y t) 2 = C2 * linProd [(-1, c 4), (1, c 5), (-1, c 7)]
      t := by
      simp only [linProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        zpow_one, zpow_neg]
      rw [r8 t ht, r2 t ht, hC2, c4, c5, c7]; field_simp
    rw [e, log_linProd nC2 _ (by simp [p4, p5, p7]) ht]
    simp [n82Log2, hC2]
  have k1 : ∀ w ∈ ([[], [0], [1], [7]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n82Pole1 u h D k, PvOk n82Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [0], [1], [7]] : List (List ℕ)), 3 ∉ w ∧ PvOk n82Tab 3 (0 :: w) ∧ PvOk
      n82Tab 3 (1 :: w) ∧ PvOk n82Tab 3 (2 :: w) := by
      unfold PvOk; decide
    simpa only [n82Pole1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have k2 : ∀ w ∈ ([[], [4], [5], [7]] : List (List ℕ)), 3 ∉ w ∧
      ∀ q ∈ n82Pole2 u h D k, PvOk n82Tab 3 (q.2 :: w) := by
    have k : ∀ w ∈ ([[], [4], [5], [7]] : List (List ℕ)), 3 ∉ w ∧ PvOk n82Tab 3 (0 :: w) ∧ PvOk
      n82Tab 3 (1 :: w) ∧ PvOk n82Tab 3 (2 :: w) ∧ PvOk n82Tab 3 (6 :: w) := by
      unfold PvOk; decide
    simpa only [n82Pole2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using k
  have H := n_value (T := n82Tab) (c := fun i => (n82Rat h D k i).val) (d := 3) (u := u)
    (fun w hw => n82_fib hh hH hG hk hD hu hZ hw) ha (fun i hi hd => ?_) (Y := y) (row := 0) (P :=
      8) (i := 2)
    (n82Pole1 u h D k) (n82Pole2 u h D k) (n82Log1 u h D k) (n82Log2 u h D k) [[], [0], [1], [7]]
      [[], [4], [5], [7]]
    k1 k2 (by simp [n82Pole1]) (by simp [n82Pole2]) h1 h2 h3 h4
  · exact (hasPVFP_neg H).congr (b := 0) ha fun t _ _ _ => by ring
  · simp only [n82Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [n82Rat]; positivity)

end QED.ThreeLoopE
