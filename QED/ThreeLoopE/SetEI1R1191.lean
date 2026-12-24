/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1PoleTerm

/-!
# The term `T(11,9;1)` of the `t` step

`r1191_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `r1191Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def r1191Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | 3 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 4 => ⟨0, 0, [h], [h, D + k]⟩
  | _ => ⟨0, 0, [h + (D + k)], [h, D + k]⟩

/-- The table. -/
def r1191Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, []), (0, 4, [(2, -1)]), (0, 5, [(2, -1)]), (1, 4, [(0,
    1), (2, -1)]), (1, 5, [(4, 1), (2, -1)]), (2, 4, [(3, 1), (2, -1)]), (2, 5, [(5, 1), (2, -1)]),
    (4, 5, [(2, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 1), (0, 3)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + r1191Root h D k i)`. -/
noncomputable def r1191Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => h / (D + k)
  | 3 => D * h / ((h + D) * (D + k))
  | 4 => -1
  | _ => -(h * k / ((h + D) * (D + k)))

/-- The positive roots of the kernels. -/
noncomputable def r1191Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), -(D * h / ((h + D) * (D + k))), 1, h * k / ((h + D) * (D + k))} :
    Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def r1191Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | _ => (h + (D + k)) / h

/-- A word at infinity in the letters `r1191Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def r1191V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib r1191Tab w.length w).value 0 (r1191Lim h D k) fun v =>
    mwordGlues 0 ((r1191Z h D k).sort (· ≤ ·)) (v.map (r1191Root h D k)) u

/-- The words in `t` of `T(11,9;1)`. -/
def r1191Words : List (List ℕ) := [[4], [5], [1, 4], [1, 5], [4, 1], [5, 1], [5, 4], [5, 5]]

/-- Their coefficients, from the logarithms and dilogarithms of the constants. -/
def r1191Coef (lA lP : ℝ) : List ℕ → ℝ
  | [4] => -lA
  | [5] => lA + lP
  | [1, 4] => -1
  | [1, 5] => 1
  | [4, 1] => -1
  | [5, 1] => 1
  | [5, 4] => 1
  | [5, 5] => -1
  | _ => 0

/-- The constant of `a_1`. -/
noncomputable def r1191A (h D k : ℝ) : ℝ := (h + (D + k)) / k

/-- The constant of `r_11 / r_1` and of `r_9 / r_1`. -/
noncomputable def r1191CP (h D k : ℝ) : ℝ := h / (h + (D + k))

/-- The coefficients of the words. -/
noncomputable def r1191K (h D k : ℝ) : List ℕ → ℝ := r1191Coef (log (r1191A h D k)) (log (r1191CP h
    D k))

variable {h D k u : ℝ}

theorem r1191_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (hZ : u ∉ r1191Z h D k) {w : List ℕ} (hw : PvOk r1191Tab 3 w) :
    pvWords (fun i => (r1191Rat h D k i).val) 3 w u = r1191V h D k u w := by
  have hN3 : D * h ≠ 0 := mul_ne_zero hD hh.ne'
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = -(D * h / ((h + D) * (D +
      k))) ∨ x = 1 ∨ x = h * k / ((h + D) * (D + k))) : x ∈ r1191Z h D k := by
    simp only [r1191Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 4, _ | _ + 5, _ =>
      exact .inr (mZ (by simp only [r1191Root, neg_neg]; positivity) (by simp [r1191Root]))
    | 2, _ => exact .inl (by simp only [r1191Root]; positivity)
    | 3, _ =>
      rcases hN3.lt_or_gt with h' | h'
      · exact .inr (mZ (by simp only [r1191Root]; exact neg_pos.2 (div_neg_of_neg_of_pos h'
          (by positivity))) (by simp [r1191Root]))
      · exact .inl (by simp only [r1191Root]; exact div_pos h' (by positivity))
  · sl_unfold [r1191Rat]; field_simp; ring
  · sl_unfold [r1191Rat]; positivity
  · simp only [r1191Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [r1191Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ -(D * h / ((h + D) * (D + k))) ∧ y ≠ 1 ∧ y ≠ h
        * k / ((h + D) * (D + k)) := by
      simpa [r1191Z, hy] using hyZ
    obtain ⟨Δ3, hΔ3⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) + D * h := ⟨_, rfl⟩
    have n3 : Δ3 ≠ 0 := fun h => hne.2.1 (by
      rw [eq_neg_iff_add_eq_zero]; field_simp; linarith)
    have e3 : (y + D * h / ((h + D) * (D + k)))⁻¹ = ((h + D) * (D + k)) / Δ3 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ3]; field_simp
    have n4 : y + -1 ≠ 0 := fun h => hne.2.2.1 (by linarith)
    obtain ⟨Δ5, hΔ5⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
    have n5 : Δ5 ≠ 0 := fun h => hne.2.2.2 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e5 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ5 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ5]; field_simp; ring
    simp only [r1191Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg] <;> sl_unfold [r1191Rat, r1191Root] <;>
      (try simp only [e3, e5]) <;> field_simp
    all_goals subst hΔ3 hΔ5; ring1
  · simp only [r1191Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r1191Tab, r1191Lim] <;> positivity
  · simp only [r1191Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r1191Tab, r1191Rat, r1191Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- The term as a sum of words in `t`. -/
theorem r1191_words (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ r1191Z h D k) {t : ℝ} (ht : 0 < t) :
    i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 11 9 1 = (r1191Words.map fun w =>
      r1191K h D k w * mword (w.map fun i => (r1191Rat h D k i).val u) t).sum := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ -(D * h / ((h + D) * (D + k))) ∧ u ≠ 1 ∧ u ≠ h *
      k / ((h + D) * (D + k)) := by
    simpa [r1191Z, hu] using hZ
  obtain ⟨A, hA⟩ : ∃ C, C = r1191A h D k := ⟨_, rfl⟩
  have nA : A ≠ 0 := by
    rw [hA, r1191A]; positivity
  obtain ⟨CP, hCP⟩ : ∃ C, C = r1191CP h D k := ⟨_, rfl⟩
  have nCP : CP ≠ 0 := by
    rw [hCP, r1191CP]; positivity
  have mCP : 1 - CP = (D + k) / (h + (D + k)) := by
    rw [hCP, r1191CP]; field_simp; ring
  have oCP : CP ≠ 1 := fun e => by
    rw [e, sub_self] at mCP; exact absurd mCP (ne_of_lt (by positivity))
  set c := fun i => (r1191Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, r1191Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, r1191Rat]
  have c4 : c 4 = h / (h + u * (D + k)) := by sl_unfold [hc, r1191Rat]
  have c5 : c 5 = (h + (D + k)) / (h + u * (D + k)) := by sl_unfold [hc, r1191Rat]
  have p1 : 0 < c 1 := by rw [c1]; positivity
  have p4 : 0 < c 4 := by rw [c4]; positivity
  have p5 : 0 < c 5 := by rw [c5]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  have a1 : (i1LastAffine y 1).1 = (t + 1) * (h + (D + k)) / k := by
    simp [y, i1LastAffine, i1UChart]; field_simp; ring
  have r1 : i1J3Ratio y 1 = (t + 1) * (h + (D + k)) / k := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r11 : i1J3Ratio y 11 = (t * (h + u * (D + k)) + h) * (t + 1) * (h + (D + k)) / ((t * (h + u
      * (D + k)) + (h + (D + k))) * k) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r9 : i1J3Ratio y 9 = (t + 1) * h / k := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have ea : (i1LastAffine y 1).1 = t ^ 0 * (A * linProd [(1, c 1)] t) := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one]
    rw [a1, hA, r1191A, c1]; field_simp
  have eP : i1J3Ratio y 11 / i1J3Ratio y 1 = CP * linProd [(1, c 4), (-1, c 5)] t := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [r11, r1, hCP, r1191CP, c4, c5]; field_simp
  have eQ : i1J3Ratio y 9 / i1J3Ratio y 1 = CP * linProd [] t := by
    simp only [linProd, List.map_nil, List.prod_nil, mul_one]
    rw [r9, r1, hCP, r1191CP]; field_simp
  have dCP : ∀ t, 0 ≤ t → 1 - CP * linProd [(1, c 4), (-1, c 5)] t = (1 - CP) * linProd [(-1, c 5)]
      t := by
    intro t ht
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_one, zpow_neg]
    rw [mCP, hCP, r1191CP, c4, c5]; field_simp; ring
  have dCQ : ∀ t : ℝ, 0 ≤ t → 1 - CP * linProd [] t = (1 - CP) * linProd [] t := by
    simp [linProd]
  have hi : i1J3Ratio y 1 ≠ 0 := by rw [r1]; positivity
  have H := t_split 0 ht nA ⟨nCP, nCP⟩ ⟨oCP, oCP⟩ [(1, c 1)] [(1, c 4), (-1, c 5)] [] [(-1, c 5)]
    [] (by simp [p1]) (by simp [p4, p5]) (by simp) (by simp [p5]) (by simp) ea eP eQ hi dCP dCQ
  refine H.trans ?_
  have m0 := mword_mul_one (x := c 1) (y := c 4) (p1.le) (p4.le) ht
  have m1 := mword_mul_one (x := c 1) (y := c 5) (p1.le) (p5.le) ht
  clear H
  simp only [r1191Words, r1191K, r1191Coef, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, ← hA, ← hCP]
  push_cast
  linear_combination (-1) * m0 + m1

/-- **The term `-T(11,9;1)` without the pole `δ`.** The finite part of its `t` integral is a sum of
words in `u` glued at the roots. -/
theorem r1191_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hD : D ≠ 0) (hu : 0 < u) (hZ : u ∉ r1191Z h D k) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * (t * (1 + t) ^ 2 * -(y 2 * (i1J3Alpha y + i1J3Beta y) /
        (2 * (i1J3Alpha y * i1J3Beta y) ^ 2) * i1J3T y 11 9 1))) a
      (-(r1191Words.map fun w => r1191K h D k w * (rPf u h D k 0 * r1191V h D k u (0 :: w) +
        rPf u h D k 1 * r1191V h D k u (1 :: w) + rPf u h D k 2 * r1191V h D k u (2 :: w) +
        rPf u h D k 3 * if w = [] then (lkTb h D)⁻¹ else (r1191V h D k u w - r1191V h D k u (2 ::
          w.tail)) /
          (lkTb h D - (r1191Rat h D k (w.headD 0)).val u))).sum) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ -(D * h / ((h + D) * (D + k))) ∧ u ≠ 1 ∧ u ≠ h *
      k / ((h + D) * (D + k)) := by
    simpa [r1191Z, hu] using hZ
  have H := r_value (T := r1191Tab) (c := fun i => (r1191Rat h D k i).val) (d := 3) (m := 2) hh hH
    hG hk
    hD hu (fun w hw => r1191_fib hh hH hG hk hD hu hZ hw) ha (fun i hi hd => ?_) (by sl_unfold
      [r1191Rat]) (by sl_unfold [r1191Rat])
    (by sl_unfold [r1191Rat, lkTb]) (by decide) (r1191K h D k) r1191Words (by unfold PvOk; decide)
    ?_ (fun t ht => r1191_words hh hH hG hk hu hZ ht)
  · exact (hasPVFP_neg H).congr (b := 0) ha fun t _ _ _ => by ring
  · simp only [r1191Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [r1191Rat]; positivity)
  · have e0 : ∀ w ∈ r1191Words, ∀ x ∈ w.head?, x = 1 ∨ x = 4 ∨ x = 5 := by decide
    intro w hw x hx
    rcases e0 w hw x hx with rfl | rfl | rfl
    · intro e0
      have e : (r1191Rat h D k 1).val u - lkTb h D = -(D / h) := by
        sl_unfold [r1191Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (r1191Rat h D k 4).val u - lkTb h D = -((D * h + u * ((h + D) * (D + k))) / (h * (h
        + u * (D + k)))) := by
        sl_unfold [r1191Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      obtain ⟨E0, hE0⟩ : ∃ E, E = D * h + u * ((h + D) * (D + k)) := ⟨_, rfl⟩
      have nE0 : E0 ≠ 0 := fun e => hne.2.1 (by
        rw [hE0] at e; rw [eq_neg_iff_add_eq_zero]; field_simp; linarith)
      simp only [← hE0] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (r1191Rat h D k 5).val u - lkTb h D = -((u * ((h + D) * (D + k)) - h * k) / (h * (h
        + u * (D + k)))) := by
        sl_unfold [r1191Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
      have nE0 : E0 ≠ 0 := fun e => hne.2.2.2 (by
        rw [hE0] at e; rw [eq_div_iff (by positivity)]; linarith)
      simp only [← hE0] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))

end QED.ThreeLoopE
