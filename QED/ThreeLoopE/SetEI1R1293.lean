/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Chart

/-!
# The term `T(12,9;3)` of the `t` step

`r1293_value`: the finite part of the `t` integral in the chart is a sum of words in `u` glued at
the roots `r1293Z`. The letters are rational in `u`; the letter `lkTd` is not used in a word.
This file is generated from the affine forms `i1LastAffine`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def r1293Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | _ => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩

/-- The table. -/
def r1293Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, [])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + r1293Root h D k i)`. -/
noncomputable def r1293Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | _ => -(h * (h + D) / ((D + k) * k))

/-- The positive roots of the kernels. -/
noncomputable def r1293Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k)} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def r1293Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | _ => (h + (D + k)) / h

/-- A word at infinity in the letters `r1293Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def r1293V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib r1293Tab w.length w).value 0 (r1293Lim h D k) fun v =>
    mwordGlues 0 ((r1293Z h D k).sort (· ≤ ·)) (v.map (r1293Root h D k)) u

/-- The words in `t` of `T(12,9;3)`. -/
def r1293Words : List (List ℕ) := [[], [1]]

/-- Their coefficients, from the logarithms and dilogarithms of the constants. -/
def r1293Coef (lA lP lQ dP dQ : ℝ) : List ℕ → ℝ
  | [] => lA * lQ - lA * lP + dP - dQ
  | [1] => 2 * lQ - 2 * lP
  | _ => 0

/-- The constant of `a_3`. -/
noncomputable def r1293A (h D k : ℝ) : ℝ := lkQ h D k / ((D + k) * k)

/-- The constant of `r_12 / r_3`. -/
noncomputable def r1293CP (u h D k : ℝ) : ℝ := (h * (h + D) + u * lkQ h D k) / (lkQ h D k * u)

/-- The constant of `r_9 / r_3`. -/
noncomputable def r1293CQ (h D k : ℝ) : ℝ := h * (h + (D + k)) / (lkQ h D k)

/-- The coefficients of the words. -/
noncomputable def r1293K (u h D k : ℝ) : List ℕ → ℝ := r1293Coef (log (r1293A h D k)) (log (r1293CP
    u h D k)) (log (r1293CQ h D k)) (dilogI (1 - r1293CP u h D k)) (dilogI (1 - r1293CQ h D k))

variable {h D k u : ℝ}

theorem r1293_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ r1293Z h D k) {w : List ℕ} (hw : PvOk r1293Tab 3 w) :
    pvWords (fun i => (r1293Rat h D k i).val) 3 w u = r1293V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k)) : x ∈ r1293Z h D k := by
    simp only [r1293Z, Finset.mem_filter, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | _ + 1, _ =>
      exact .inr (mZ (by simp only [r1293Root, neg_neg]; positivity) (by simp [r1293Root]))
  · sl_unfold [r1293Rat]; field_simp; ring
  · sl_unfold [r1293Rat]; positivity
  · simp only [r1293Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [r1293Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) := by
      simpa [r1293Z, hy] using hyZ
    simp only [r1293Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    and_intros <;> simp only [SlGap, List.map_nil, List.sum_nil
      ] <;> sl_unfold [r1293Rat, r1293Root]
  · simp only [r1293Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r1293Tab, r1293Lim] <;> positivity
  · simp only [r1293Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [r1293Tab, r1293Rat, r1293Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- The term as a sum of words in `t`. -/
theorem r1293_words (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (hZ : u ∉ r1293Z h D k) {t : ℝ} (ht : 0 < t) :
    i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 12 9 3 = (r1293Words.map fun w =>
      r1293K u h D k w * mword (w.map fun i => (r1293Rat h D k i).val u) t).sum := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) := by
    simpa [r1293Z, hu] using hZ
  obtain ⟨A, hA⟩ : ∃ C, C = r1293A h D k := ⟨_, rfl⟩
  have nA : A ≠ 0 := by
    rw [hA, r1293A]; positivity
  obtain ⟨CP, hCP⟩ : ∃ C, C = r1293CP u h D k := ⟨_, rfl⟩
  have nCP : CP ≠ 0 := by
    rw [hCP, r1293CP]; positivity
  obtain ⟨CQ, hCQ⟩ : ∃ C, C = r1293CQ h D k := ⟨_, rfl⟩
  have nCQ : CQ ≠ 0 := by
    rw [hCQ, r1293CQ]; positivity
  have mCP : 1 - CP = -(h * (h + D) / (lkQ h D k * u)) := by
    rw [hCP, r1293CP]; field_simp; simp only [lkQ]; ring
  have oCP : CP ≠ 1 := fun e => by
    rw [e, sub_self] at mCP; exact absurd mCP (neg_ne_zero.2 (by positivity)).symm
  have mCQ : 1 - CQ = (h + D) * (D + k) / (lkQ h D k) := by
    rw [hCQ, r1293CQ]; field_simp; simp only [lkQ]; ring
  have oCQ : CQ ≠ 1 := fun e => by
    rw [e, sub_self] at mCQ; exact absurd mCQ (ne_of_lt (by positivity))
  set c := fun i => (r1293Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, r1293Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, r1293Rat]
  have p1 : 0 < c 1 := by rw [c1]; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) t u
  have a3 : (i1LastAffine y 3).1 = (t + 1) ^ 2 * lkQ h D k / ((D + k) * k) := by
    simp [y, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r3 : i1J3Ratio y 3 = (t + 1) * lkQ h D k / ((h + (D + k)) * k) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r12 : i1J3Ratio y 12 = (t + 1) * (h * (h + D) + u * lkQ h D k) / ((h + (D + k)) * k * u) :=
      by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r9 : i1J3Ratio y 9 = (t + 1) * h / k := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have ea : (i1LastAffine y 3).1 = t ^ 0 * (A * linProd [(2, c 1)] t) := by
    simp only [linProd, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      zpow_ofNat]
    rw [a3, hA, r1293A, c1]; field_simp
  have eP : i1J3Ratio y 12 / i1J3Ratio y 3 = CP * linProd [] t := by
    simp only [linProd, List.map_nil, List.prod_nil, mul_one]
    rw [r12, r3, hCP, r1293CP]; field_simp
  have eQ : i1J3Ratio y 9 / i1J3Ratio y 3 = CQ * linProd [] t := by
    simp only [linProd, List.map_nil, List.prod_nil, mul_one]
    rw [r9, r3, hCQ, r1293CQ]; field_simp
  have dCP : ∀ t : ℝ, 0 ≤ t → 1 - CP * linProd [] t = (1 - CP) * linProd [] t := by
    simp [linProd]
  have dCQ : ∀ t : ℝ, 0 ≤ t → 1 - CQ * linProd [] t = (1 - CQ) * linProd [] t := by
    simp [linProd]
  have hi : i1J3Ratio y 3 ≠ 0 := by rw [r3]; positivity
  have H := t_split 0 ht nA ⟨nCP, nCQ⟩ ⟨oCP, oCQ⟩ [(2, c 1)] [] [] [] [] (by simp [p1]) (by simp)
    (by simp) (by simp) (by simp) ea eP eQ hi dCP dCQ
  refine H.trans ?_
  clear H
  simp only [r1293Words, r1293K, r1293Coef, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, mword_nil, ← hA, ← hCP, ← hCQ]
  push_cast
  linear_combination 

/-- **The term `T(12,9;3)` without the pole `δ`.** The finite part of its `t` integral is a sum of
words in `u` glued at the roots. -/
theorem r1293_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hD : D ≠ 0) (hu : 0 < u) (hZ : u ∉ r1293Z h D k) {a : ℝ} (ha : 0 < a) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u
      t * (t * (1 + t) ^ 2 * (y 2 * (i1J3Alpha y + i1J3Beta y) /
        (2 * (i1J3Alpha y * i1J3Beta y) ^ 2) * i1J3T y 12 9 3))) a
      ((r1293Words.map fun w => r1293K u h D k w * (rPf u h D k 0 * r1293V h D k u (0 :: w) +
        rPf u h D k 1 * r1293V h D k u (1 :: w) + rPf u h D k 2 * r1293V h D k u (2 :: w) +
        rPf u h D k 3 * if w = [] then (lkTb h D)⁻¹ else (r1293V h D k u w - r1293V h D k u (2 ::
          w.tail)) /
          (lkTb h D - (r1293Rat h D k (w.headD 0)).val u))).sum) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) := by
    simpa [r1293Z, hu] using hZ
  have H := r_value (T := r1293Tab) (c := fun i => (r1293Rat h D k i).val) (d := 3) (m := 2) hh hH
    hG hk
    hD hu (fun w hw => r1293_fib hh hH hG hk hu hZ hw) ha (fun i hi hd => ?_) (by sl_unfold
      [r1293Rat]) (by sl_unfold [r1293Rat])
    (by sl_unfold [r1293Rat, lkTb]) (by decide) (r1293K u h D k) r1293Words (by unfold PvOk; decide)
    ?_ (fun t ht => r1293_words hh hH hG hk hu hZ ht)
  · exact H
  · simp only [r1293Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl hd | (sl_unfold [r1293Rat]; positivity)
  · have e0 : ∀ w ∈ r1293Words, ∀ x ∈ w.head?, x = 1 := by decide
    intro w hw x hx
    rcases e0 w hw x hx with rfl
    · intro e0
      have e : (r1293Rat h D k 1).val u - lkTb h D = -(D / h) := by
        sl_unfold [r1293Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))

end QED.ThreeLoopE
