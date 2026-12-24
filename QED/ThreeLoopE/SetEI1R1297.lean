/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Chart

/-!
# The term `T(12,9;7)` of the `t` step

`r1297_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `r1297Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def r1297Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | _ => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩

/-- The table. -/
def r1297Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, [])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + r1297Root h D k i)`. -/
noncomputable def r1297Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | _ => -(h * (h + D) / ((D + k) * k))

/-- The positive roots of the kernels. -/
noncomputable def r1297Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k)} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def r1297Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | _ => (h + (D + k)) / h

/-- A word at infinity in the letters `r1297Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def r1297V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib r1297Tab w.length w).value 0 (r1297Lim h D k) fun v =>
    mwordGlues 0 ((r1297Z h D k).sort (· ≤ ·)) (v.map (r1297Root h D k)) u

/-- The words in `t` of `T(12,9;7)`. -/
def r1297Words : List (List ℕ) := [[], [1]]

/-- Their coefficients, from the logarithms and dilogarithms of the constants. -/
def r1297Coef (lA lP lQ dP dQ : ℝ) : List ℕ → ℝ
  | [] => lA * lQ - lA * lP + dP - dQ
  | [1] => 3 * lQ - 3 * lP
  | _ => 0

/-- The constant of `a_7`. -/
noncomputable def r1297A (h D k : ℝ) : ℝ := (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) / ((D +
    k) ^ 2 * k ^ 2)

/-- The constant of `r_12 / r_7`. -/
noncomputable def r1297CP (u h D k : ℝ) : ℝ := k * (h * (h + D) + u * lkQ h D k) / ((h + (D + k)) *
    ((h + D) * (D + k) + h * k) * u)

/-- The constant of `r_9 / r_7`. -/
noncomputable def r1297CQ (h D k : ℝ) : ℝ := h * k / ((h + D) * (D + k) + h * k)

/-- The coefficients of the words. -/
noncomputable def r1297K (u h D k : ℝ) : List ℕ → ℝ := r1297Coef (log (r1297A h D k)) (log (r1297CP
    u h D k)) (log (r1297CQ h D k)) (dilogI (1 - r1297CP u h D k)) (dilogI (1 - r1297CQ h D k))

variable {h D k u : ℝ}

theorem r1297_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ r1297Z h D k) {w : List ℕ} (hw : PvOk r1297Tab 3 w) :
    pvWords (fun i => (r1297Rat h D k i).val) 3 w u = r1297V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k)) : x ∈ r1297Z h D k := by
    simp only [r1297Z, Finset.mem_filter, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | _ + 1, _ =>
      exact .inr (mZ (by simp only [r1297Root, neg_neg]; positivity) (by simp [r1297Root]))
  · sl_unfold [r1297Rat]; field_simp; ring
  · sl_unfold [r1297Rat]; positivity
  · simp only [r1297Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [r1297Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) := by
      simpa [r1297Z, hy] using hyZ
    simp only [r1297Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp only [SlGap, List.map_nil, List.sum_nil
      ] <;> sl_unfold [r1297Rat, r1297Root]
  · simp only [r1297Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r1297Tab, r1297Lim] <;> positivity
  · simp only [r1297Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r1297Tab, r1297Rat, r1297Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- The term as a sum of words in `t`. -/
theorem r1297_words (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ r1297Z h D k) (hF0 : u * ((h + D) * (D + k)) - h * k ≠ 0) {t : ℝ} (ht :
      0 < t) :
    i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 12 9 7 = (r1297Words.map fun w =>
      r1297K u h D k w * mword (w.map fun i => (r1297Rat h D k i).val u) t).sum := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) := by
    simpa [r1297Z, hu] using hZ
  obtain ⟨E0, hE0⟩ : ∃ E, E = u * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
  have nE0 : E0 ≠ 0 := hE0 ▸ hF0
  obtain ⟨A, hA⟩ : ∃ C, C = r1297A h D k := ⟨_, rfl⟩
  have nA : A ≠ 0 := by
    rw [hA, r1297A]; positivity
  obtain ⟨CP, hCP⟩ : ∃ C, C = r1297CP u h D k := ⟨_, rfl⟩
  have nCP : CP ≠ 0 := by
    rw [hCP, r1297CP]; positivity
  obtain ⟨CQ, hCQ⟩ : ∃ C, C = r1297CQ h D k := ⟨_, rfl⟩
  have nCQ : CQ ≠ 0 := by
    rw [hCQ, r1297CQ]; positivity
  have mCP : 1 - CP = (h + D) * (u * ((h + D) * (D + k)) - h * k) / ((h + (D + k)) * ((h + D) * (D
      + k) + h * k) * u) := by
    rw [hCP, r1297CP]; field_simp; simp only [lkQ]; ring
  have oCP : CP ≠ 1 := fun e => by
    rw [e, sub_self] at mCP; simp only [← hE0] at mCP; exact absurd mCP.symm (by positivity)
  have mCQ : 1 - CQ = (h + D) * (D + k) / ((h + D) * (D + k) + h * k) := by
    rw [hCQ, r1297CQ]; field_simp; ring
  have oCQ : CQ ≠ 1 := fun e => by
    rw [e, sub_self] at mCQ; exact absurd mCQ (ne_of_lt (by positivity))
  set c := fun i => (r1297Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, r1297Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, r1297Rat]
  have p1 : 0 < c 1 := by rw [c1]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  have a7 : (i1LastAffine y 7).1 = (t + 1) ^ 3 * ((h + D) * (D + k) + h * k) * (h + (D + k)) ^ 2 /
      ((D + k) ^ 2 * k ^ 2) := by
    simp [y, i1LastAffine, i1UChart]; field_simp; ring
  have r7 : i1J3Ratio y 7 = (t + 1) * ((h + D) * (D + k) + h * k) / (k ^ 2) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r12 : i1J3Ratio y 12 = (t + 1) * (h * (h + D) + u * lkQ h D k) / ((h + (D + k)) * k * u) :=
      by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r9 : i1J3Ratio y 9 = (t + 1) * h / k := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have ea : (i1LastAffine y 7).1 = t ^ 0 * (A * linProd [(3, c 1)] t) := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_ofNat]
    rw [a7, hA, r1297A, c1]; field_simp
  have eP : i1J3Ratio y 12 / i1J3Ratio y 7 = CP * linProd [] t := by
    simp only [linProd, List.map_nil, List.prod_nil, mul_one]
    rw [r12, r7, hCP, r1297CP]; field_simp
  have eQ : i1J3Ratio y 9 / i1J3Ratio y 7 = CQ * linProd [] t := by
    simp only [linProd, List.map_nil, List.prod_nil, mul_one]
    rw [r9, r7, hCQ, r1297CQ]; field_simp
  have dCP : ∀ t : ℝ, 0 ≤ t → 1 - CP * linProd [] t = (1 - CP) * linProd [] t := by
    simp [linProd]
  have dCQ : ∀ t : ℝ, 0 ≤ t → 1 - CQ * linProd [] t = (1 - CQ) * linProd [] t := by
    simp [linProd]
  have hi : i1J3Ratio y 7 ≠ 0 := by rw [r7]; positivity
  have H := t_split 0 ht nA ⟨nCP, nCQ⟩ ⟨oCP, oCQ⟩ [(3, c 1)] [] [] [] [] (by simp [p1]) (by simp)
    (by simp) (by simp) (by simp) ea eP eQ hi dCP dCQ
  refine H.trans ?_
  clear H
  simp only [r1297Words, r1297K, r1297Coef, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, mword_nil, ← hA, ← hCP, ← hCQ]
  push_cast
  linear_combination 

/-- **The term `-T(12,9;7)` without the pole `δ`.** The finite part of its `t` integral is a sum of
words in `u` glued at the roots. -/
theorem r1297_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hD : D ≠ 0) (hu : 0 < u) (hZ : u ∉ r1297Z h D k) (hF0 : u * ((h + D) * (D + k)) - h * k ≠ 0)
      {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u
      t * (t * (1 + t) ^ 2 * -(y 2 * (i1J3Alpha y + i1J3Beta y) /
        (2 * (i1J3Alpha y * i1J3Beta y) ^ 2) * i1J3T y 12 9 7))) a
      (-(r1297Words.map fun w => r1297K u h D k w * (rPf u h D k 0 * r1297V h D k u (0 :: w) +
        rPf u h D k 1 * r1297V h D k u (1 :: w) + rPf u h D k 2 * r1297V h D k u (2 :: w) +
        rPf u h D k 3 * if w = [] then (lkTb h D)⁻¹ else (r1297V h D k u w - r1297V h D k u (2 ::
          w.tail)) /
          (lkTb h D - (r1297Rat h D k (w.headD 0)).val u))).sum) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) := by
    simpa [r1297Z, hu] using hZ
  have H := r_value (T := r1297Tab) (c := fun i => (r1297Rat h D k i).val) (d := 3) (m := 2) hh hH
    hG hk
    hD hu (fun w hw => r1297_fib hh hH hG hk hu hZ hw) ha (fun i hi hd => ?_) (by sl_unfold
      [r1297Rat]) (by sl_unfold [r1297Rat])
    (by sl_unfold [r1297Rat, lkTb]) (by decide) (r1297K u h D k) r1297Words (by unfold PvOk; decide)
    ?_ (fun t ht => r1297_words hh hH hG hk hu hZ hF0 ht)
  · exact (hasPVFP_neg H).congr (b := 0) ha fun t _ _ _ => by ring
  · simp only [r1297Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [r1297Rat]; positivity)
  · have e0 : ∀ w ∈ r1297Words, ∀ x ∈ w.head?, x = 1 := by decide
    intro w hw x hx
    rcases e0 w hw x hx with rfl
    · intro e0
      have e : (r1297Rat h D k 1).val u - lkTb h D = -(D / h) := by
        sl_unfold [r1297Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))

end QED.ThreeLoopE
