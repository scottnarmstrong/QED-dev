/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Pair1
public import QED.ThreeLoopE.SetEI1PoleTerm

/-!
# The regrouped pair `i = 5`

The `t` integral of `-T(11,13;5) / β²` with the pole `δ`, on both sides of the zero of the leading
coefficient of `δ`, is a sum of words in `u` (`g5_value`, with the value `i1BValG5`). Here
`r₅ = 0` in Lean, so `T(11,13;5) = log a₅ log (r₁₃/r₁₁)`, a product of logarithms of linear factors
in `t`. Notation as in `SetEI1Link`; one proof serves both charts.

Generated from the exact data of the term.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The letters. -/
def g5Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + D], [h]⟩
  | 3 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 4 => ⟨0, 0, [h], [h, D + k]⟩
  | _ => ⟨0, 0, [(h + (D + k)) * ((h + D) * (D + k) + h * k)], [h * (k ^ 2 + (h + D) * k + (h + D)
      * (D + k)), h * (D + k) * k]⟩

/-- The table. -/
def g5Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (1, 2, []), (0, 3, [(1, -1)]), (0, 4, [(2, -1)]), (0, 5, [(3,
    -1)]), (1, 3, [(4, 1), (1, -1)]), (1, 4, [(0, 1), (2, -1)]), (1, 5, [(7, 1), (3, -1)]), (2, 4,
    [(5, 1), (2, -1)]), (2, 5, [(8, 1), (3, -1)]), (3, 4, [(6, 1), (2, -1), (1, -1)]), (3, 5, [(6,
    1), (3, -1), (1, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 1), (0, 4)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + g5Root h D k i)`. -/
noncomputable def g5Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => h / (D + k)
  | 3 => (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k)
  | 4 => (h + D) / k
  | 5 => D * h / ((h + D) * (D + k))
  | 6 => h * (h + D) / lkQ h D k
  | 7 => -((h + D) * (D + k) / (h * k))
  | _ => -(h * k / ((h + D) * (D + k)))

/-- The positive roots of the kernels. -/
noncomputable def g5Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), -(D * h / ((h + D) * (D + k))), (h + D) * (D + k) / (h * k), h * k
    / ((h + D) * (D + k))} : Finset ℝ).filter (0 < ·)

/-- The leading coefficients at `u = 0`. -/
noncomputable def g5Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + D) / h
  | 3 => (h + (D + k)) / h
  | _ => (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 + (h + D) * k + (h + D) * (D +
      k)))

/-- A word at infinity in the letters `g5Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def g5V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib g5Tab w.length w).value 0 (g5Lim h D k) fun v =>
    mwordGlues 0 ((g5Z h D k).sort (· ≤ ·)) (v.map (g5Root h D k)) u

/-- The words in `t` of `T(11,13;5)`. -/
def g5Words : List (List ℕ) := [[], [1], [4], [5], [1, 4], [1, 5], [4, 1], [5, 1]]

/-- Their coefficients. -/
noncomputable def g5Coef (h D k : ℝ) : List ℕ → ℝ
  | [] => log ((h + (D + k)) ^ 2 / (k ^ 2)) * log (((h + D) * (D + k) + h * k) / (h * k))
  | [1] => 2 * log (((h + D) * (D + k) + h * k) / (h * k))
  | [4] => -log ((h + (D + k)) ^ 2 / (k ^ 2))
  | [5] => log ((h + (D + k)) ^ 2 / (k ^ 2))
  | [1, 4] => -2
  | [1, 5] => 2
  | [4, 1] => -2
  | [5, 1] => 2
  | _ => 0

variable {h D k u : ℝ}

theorem g5_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (hZ : u ∉ g5Z h D k) {w : List ℕ} (hw : PvOk g5Tab 3 w) :
    pvWords (fun i => (g5Rat h D k i).val) 3 w u = g5V h D k u w := by
  have hN5 : D * h ≠ 0 := mul_ne_zero hD hh.ne'
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = -(D * h / ((h + D) * (D +
      k))) ∨ x = (h + D) * (D + k) / (h * k) ∨ x = h * k / ((h + D) * (D + k))) :
      x ∈ g5Z h D k := by
    simp only [g5Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (by simp)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 7, _ | _ + 8, _ =>
      exact .inr (mZ (by simp only [g5Root, neg_neg]; positivity) (by simp [g5Root]))
    | 2, _ | 3, _ | 4, _ | 6, _ => exact .inl (by simp only [g5Root]; positivity)
    | 5, _ =>
      rcases hN5.lt_or_gt with h' | h'
      · exact .inr (mZ (by simp only [g5Root]; exact neg_pos.2 (div_neg_of_neg_of_pos h'
          (by positivity))) (by simp [g5Root]))
      · exact .inl (by simp only [g5Root]; exact div_pos h' (by positivity))
  · sl_unfold [g5Rat]; field_simp; ring
  · sl_unfold [g5Rat]; positivity
  · simp only [g5Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [g5Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ -(D * h / ((h + D) * (D + k))) ∧ y ≠ (h + D) *
        (D + k) / (h * k) ∧ y ≠ h * k / ((h + D) * (D + k)) := by
      simpa [g5Z, hy] using hyZ
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = h * (h + D) + y * -((D + k) * k) := ⟨_, rfl⟩
    have n1 : Δ ≠ 0 := fun h => hne.1 (by rw [eq_div_iff (by positivity)]; linarith)
    have e1 : (y + -(h * (h + D) / ((D + k) * k)))⁻¹ = -((D + k) * k) / Δ := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ]; field_simp; ring
    obtain ⟨Δ5, hΔ5⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) + D * h := ⟨_, rfl⟩
    have n5 : Δ5 ≠ 0 := fun h => hne.2.1 (by
      rw [eq_neg_iff_add_eq_zero]; field_simp; linarith)
    have e5 : (y + D * h / ((h + D) * (D + k)))⁻¹ = ((h + D) * (D + k)) / Δ5 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ5]; field_simp
    obtain ⟨Δ7, hΔ7⟩ : ∃ Δ, Δ = y * (h * k) - (h + D) * (D + k) := ⟨_, rfl⟩
    have n7 : Δ7 ≠ 0 := fun h => hne.2.2.1 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e7 : (y + -((h + D) * (D + k) / (h * k)))⁻¹ = (h * k) / Δ7 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ7]; field_simp; ring
    obtain ⟨Δ8, hΔ8⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
    have n8 : Δ8 ≠ 0 := fun h => hne.2.2.2 (by
      rw [eq_div_iff (by positivity)]; linarith)
    have e8 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = ((h + D) * (D + k)) / Δ8 := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ8]; field_simp; ring
    simp only [g5Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg] <;> sl_unfold [g5Rat, g5Root] <;>
      (try simp only [e1, e5, e7, e8, ← hΔ]) <;> field_simp
    all_goals subst hΔ hΔ5 hΔ7 hΔ8; (try simp only [lkQ]); ring1
  · simp only [g5Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [g5Tab, g5Lim] <;> positivity
  · simp only [g5Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [g5Tab, g5Rat, g5Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- The term as a sum of words in `t`: `r₅ = 0`, so both dilogarithms are `dilogI 1`. -/
theorem g5_words (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    {t : ℝ} (ht : 0 < t) : i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 11 13 5 =
      (g5Words.map fun w => g5Coef h D k w * mword (w.map fun i => (g5Rat h D k i).val u) t).sum
        := by
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  set c := fun i => (g5Rat h D k i).val u with hc
  have c1 : c 1 = 1 := by sl_unfold [hc, g5Rat]
  have c4 : c 4 = h / (h + u * (D + k)) := by
    sl_unfold [hc, g5Rat]
  have c5 : c 5 = (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 + (h + D) * k + (h + D)
    * (D + k) + u * ((D + k) * k))) := by
    sl_unfold [hc, g5Rat]; congr 1; ring
  have p4 : 0 < c 4 := by rw [c4]; positivity
  have p5 : 0 < c 5 := by rw [c5]; positivity
  have a : (i1LastAffine (y t) 5).1 = (t + 1) ^ 2 * ((h + (D + k)) ^ 2 / (k ^ 2)) := by
    simp [y, i1LastAffine, i1UChart]; field_simp; ring
  have r13 : i1J3Ratio (y t) 13 = (t + 1) * (t * (h * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u
    * ((D + k) * k))) + ((h + (D + k)) * ((h + D) * (D + k) + h * k))) / ((t * (h + u * (D + k)) +
    (h + (D + k))) * k ^ 2) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r11 : i1J3Ratio (y t) 11 = (t + 1) * (t * (h + u * (D + k)) + (h)) * (h + (D + k)) / ((t *
    (h + u * (D + k)) + (h + (D + k))) * k) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have r5 : i1J3Ratio (y t) 5 = 0 := by simp [y, i1J3Ratio, i1LastAffine, i1UChart]
  have q : i1J3Ratio (y t) 13 / i1J3Ratio (y t) 11 = (t / c 5 + 1) / (t / c 4 + 1) * (((h + D) * (D
    + k) + h * k) / (h * k)) := by
    rw [r13, r11, c5, c4]; field_simp
  have hl : log ((t / c 5 + 1) / (t / c 4 + 1)) = mword [c 5] t - mword [c 4] t := by
    rw [log_div (by positivity) (by positivity), lk_log p5 ht, lk_log p4 ht]
  change log (i1LastAffine (y t) 5).1 * log (i1J3Ratio (y t) 13 / i1J3Ratio (y t) 11) +
    dilogI (1 - i1J3Ratio (y t) 11 / i1J3Ratio (y t) 5) -
      dilogI (1 - i1J3Ratio (y t) 13 / i1J3Ratio (y t) 5) = _
  rw [r5, div_zero, div_zero, add_sub_cancel_right, a, q, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, hl,
    show t + 1 = t / 1 + 1 by simp, lk_log one_pos ht]
  have mA := mword_mul_one one_pos.le p5.le ht
  have mB := mword_mul_one one_pos.le p4.le ht
  simp [g5Words, g5Coef, c1]
  linear_combination 2 * mA - 2 * mB

/-- The `π ^ 2` terms of the pole `d` cancel. -/
theorem g5_corr (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    (hn : -lkTd u h D k > 0) : (g5Words.map fun w => g5Coef h D k w *
      pvCorr (-lkTd u h D k) (w.map fun i => (g5Rat h D k i).val u)).sum = 0 := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨E, hE⟩ : ∃ E, E = u * (D + k) * k - h * (h + D) := ⟨_, rfl⟩
  have e : -lkTd u h D k = (h + D) * (h + (D + k)) / E := by rw [lkTd, ← div_neg, hE, neg_sub]
  have hE0 : 0 < E := (div_pos_iff_of_pos_left (by positivity)).1 (e ▸ hn)
  have c1 : (g5Rat h D k 1).val u = 1 := by sl_unfold [g5Rat]
  have c4 : (g5Rat h D k 4).val u = h / (h + u * (D + k)) := by
    sl_unfold [g5Rat]
  have a4 : -lkTd u h D k + h / (h + u * (D + k)) = (D + k) * (h * (h + D) + u * lkQ h D k) / ((h +
      u * (D + k)) * E) := by
    rw [e]; field_simp; rw [hE]; simp only [lkQ]; ring
  have c5 : (g5Rat h D k 5).val u = (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 + (h
      + D) * k + (h + D) * (D + k) + u * ((D + k) * k))) := by
    sl_unfold [g5Rat]; congr 1; ring
  have a5 : -lkTd u h D k + (h + (D + k)) * ((h + D) * (D + k) + h * k) / (h * (k ^ 2 + (h + D) * k
      + (h + D) * (D + k) + u * ((D + k) * k))) = (D + k) * (h + (D + k)) * k * (h * (h + D) + u *
      lkQ h D k) / (h * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)) * E) := by
    rw [e]; field_simp; rw [hE]; simp only [lkQ]; ring
  simp only [g5Words, g5Coef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pvCorr, c1,
    c4, c5, mwordInf_c1, a4, a5]
  simp (disch := positivity) only [mwordInf_singleton, log_div, log_mul]
  ring

/-- The value of the term `T(11,13;5)/δ`; the sign of the term in `i1J3_terms` is included. -/
noncomputable def i1BValG5 (h D k u : ℝ) : ℝ :=
  (g5Words.map fun w => g5Coef h D k w * (lkPf u h D k 0 * g5V h D k u (1 :: w) + lkPf u h D k 1 *
    g5V h D k u (3 :: w) - (lkPf u h D k 0 + lkPf u h D k 1) * g5V h D k u (2 :: w) + lkPf u h D k
    2 * if w = [] then (lkTb h D)⁻¹ else (g5V h D k u w - g5V h D k u (2 :: w.tail)) / (lkTb h D -
    (g5Rat h D k (w.headD 0)).val u))).sum

/-- **The term `T(11,13;5)`.** Its `t` integral is a sum of words in `u` glued at the roots. -/
theorem g5_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (hZ : u ∉ g5Z h D k) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * -(t * (1 + t) ^ 2 * (y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) *
        (i1J3T y 11 13 5 / i1J3Beta y ^ 2)))) |lkTd u h D k| (i1BValG5 h D k u) := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ -(D * h / ((h + D) * (D + k))) ∧ u ≠ (h + D) *
      (D + k) / (h * k) ∧ u ≠ h * k / ((h + D) * (D + k)) := by
    simpa [g5Z, hu] using hZ
  have hd : h * (h + D) - u * (D + k) * k ≠ 0 := fun e => hne.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have c1 : (g5Rat h D k 1).val u = 1 := by sl_unfold [g5Rat]
  have c2 : (g5Rat h D k 2).val u = lkTb h D := by sl_unfold [g5Rat, lkTb]
  have c3 : (g5Rat h D k 3).val u = lkTd u h D k := by
    rw [lkTd]; sl_unfold [g5Rat]; congr 1; ring
  have p2 : 0 < lkTb h D := by unfold lkTb; positivity
  have hc : lkTd u h D k ≠ 0 := div_ne_zero (by positivity) hd
  unfold i1BValG5
  have H := term_value (T := g5Tab) (c := fun i => (g5Rat h D k i).val) (d := 3) (e := 1) (m := 2)
    (y := u) (fun w hw => g5_fib hh hH hG hk hD hu hZ hw) (lkPf u h D k 0) (lkPf u h D k 1)
    (-(lkPf u h D k 0 + lkPf u h D k 1)) (lkPf u h D k 2) (fun w => g5Coef h D k w) g5Words
    (by unfold PvOk; decide) (fun i hi h5 => ?_) (c3 ▸ hc) c1 (by decide) (c2 ▸ p2) (by decide)
    ?_ (fun hn => c3 ▸ ?_)
  · simp only [c2, c3] at H
    convert H.congr (b := 0) (abs_pos.2 hc) fun t ht hne _ => ?_ using 1
    · exact congrArg List.sum (List.map_congr_left fun w _ => by ring)
    · have h0 : t + lkTd u h D k ≠ 0 := fun h => hne (by
        rw [← abs_neg, ← eq_neg_of_add_eq_zero_left h, abs_of_pos ht])
      exact (congrArg (t * ·) (lk_pf hu hh hD hH hG hk hd ht h0 _)).trans (by
        rw [g5_words hh hH hG hk hu ht]
        simp only [g5Words, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring)
  · simp only [g5Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 | (sl_unfold [g5Rat]; positivity)
  · have e0 : ∀ w ∈ g5Words, ∀ x ∈ w.head?, x = 1 ∨ x = 4 ∨ x = 5 := by decide
    intro w hw x hx
    rw [c2]
    rcases e0 w hw x hx with rfl | rfl | rfl
    · intro e0
      have e : (g5Rat h D k 1).val u - lkTb h D = -(D / h) := by
        sl_unfold [g5Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
    · intro e0
      have e : (g5Rat h D k 4).val u - lkTb h D = -((D * h + u * ((h + D) * (D + k))) / (h * (h + u
        * (D + k)))) := by
        sl_unfold [g5Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      have n0 : u * ((h + D) * (D + k)) + D * h ≠ 0 := fun e => hne.2.1 (by
        rw [eq_neg_iff_add_eq_zero]; field_simp; linarith)
      exact absurd e.symm (neg_ne_zero.2 (div_ne_zero (by rwa [add_comm]) (by positivity)))
    · intro e0
      have e : (g5Rat h D k 5).val u - lkTb h D = -(k * (u * ((h + D) * (D + k)) - h * k) / (h * (k
        ^ 2 + (h + D) * k + (h + D) * (D + k) + u * ((D + k) * k)))) := by
        sl_unfold [g5Rat, lkTb]; field_simp; ring
      rw [e0, sub_self] at e
      have n0 : u * ((h + D) * (D + k)) - h * k ≠ 0 := fun e => hne.2.2.2 (by
        rw [eq_div_iff (by positivity)]; linarith)
      exact absurd e.symm (neg_ne_zero.2 (by positivity))
  · have := g5_corr hh hH hG hk hu (by simpa [c3] using hn)
    simpa using this

end QED.ThreeLoopE
