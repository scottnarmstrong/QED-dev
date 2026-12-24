/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Term

/-!
# The regrouped pair `i = 3`

The terms `T(9,10;3) / β²` and `T(12,9;3) / α²` of `J₃` have the sum `T(12,10;3) / β²` plus a term
without the pole `δ`. The `t` integral of the first part is a sum of words in `u`, on both sides of
the zero of the leading coefficient of `δ`, without `π ^ 2`.
Notation as in `SetEI1Link`: `h = s g²`, `D = 2 g + 1`, `k = g²`. In the other chart `p > q` one has
`h = s (1 + g)² + 2 g + 1`, `D = -(2 g + 1)`, `k = (1 + g)²`, so `D` may have either sign.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI dilogI_zero)

namespace QED.ThreeLoopE

/-- The letters: `0`, `1`, the letters of the words, `lkTb`, `lkTd`, and one for a logarithm. -/
def p3Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + (D + k)], [h]⟩
  | 3 => ⟨0, 0, [lkQ h D k], [h * (h + (D + k))]⟩
  | 4 => ⟨0, 0, [h + D], [h]⟩
  | 5 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | _ => ⟨0, 1, [h * (h + D), lkQ h D k], [lkQ h D k]⟩

/-- The table. -/
def p3Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (0, 3, []), (0, 4, []), (1, 2, []), (1, 3, []), (1, 4, []),
    (2, 3, []), (2, 4, []), (3, 4, []), (0, 5, [(1, -1)]), (1, 5, [(2, 1), (1, -1)]),
    (2, 5, [(0, 1), (1, -1)]), (3, 5, [(3, 1), (1, -1)]), (4, 5, [(4, 1), (1, -1)]),
    (0, 6, [(3, 1), (0, -1)]), (1, 6, [(0, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 2), (-1, 5)]
  scales := [-1, 0]
  atoms := []

/-- The kernels in `u` are `1 / (u + p3Root h D k i)`. -/
noncomputable def p3Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => (h + D) / k
  | 3 => h * (h + D) / lkQ h D k
  | _ => h / (D + k)

/-- The leading coefficients at `u = 0`. -/
noncomputable def p3Lim (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (h + (D + k)) / h
  | 3 => lkQ h D k / (h * (h + (D + k)))
  | 4 => (h + D) / h
  | _ => h * (h + D) / lkQ h D k

/-- A word at infinity in the letters `p3Rat`, as a sum of words in `u`. -/
noncomputable def p3V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib p3Tab w.length w).value 0 (p3Lim h D k) fun w =>
    mwordGlue (h * (h + D) / ((D + k) * k)) mword (w.map (p3Root h D k)) u

/-- The words in `t` of `T(12,10;3)`. -/
def p3Words : List (List ℕ) :=
  [[], [1], [2], [3], [1, 3], [3, 1], [1, 2], [2, 1], [0, 3], [0, 2], [2, 3], [2, 2]]

/-- Their coefficients. -/
noncomputable def p3Coef (h D k u : ℝ) : List ℕ → ℝ
  | [] => log (lkQ h D k / (k * (D + k))) * p3V h D k u [6] - p3V h D k u [1, 6]
  | [1] => 2 * p3V h D k u [6]
  | [2] => -log (lkQ h D k / (k * (D + k)))
  | [3] => log (lkQ h D k / (k * (D + k)))
  | [1, 3] | [3, 1] => 2
  | [1, 2] | [2, 1] => -2
  | [0, 3] | [2, 2] => 1
  | _ => -1

/-- **Regrouping.** The two terms with `v₃` and the pole `δ` as in `i1J3GroupRest`; only the first
term on the right has the pole. -/
theorem p3_regroup {y : Fin 8 → ℝ} (hα : i1J3Alpha y ≠ 0) (hβ : i1J3Beta y ≠ 0)
    (hδ : i1J3Alpha y - i1J3Beta y ≠ 0) (h9 : i1J3Ratio y 9 ≠ 0) (h10 : i1J3Ratio y 10 ≠ 0)
    (h12 : i1J3Ratio y 12 ≠ 0) : y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) *
      (-i1J3T y 9 10 3 / i1J3Beta y ^ 2 + -i1J3T y 12 9 3 / i1J3Alpha y ^ 2) =
    -(y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) * (i1J3T y 12 10 3 / i1J3Beta y ^ 2)) +
      y 2 * (i1J3Alpha y + i1J3Beta y) / (2 * (i1J3Alpha y * i1J3Beta y) ^ 2) * i1J3T y 12 9 3 := by
  have e : i1J3T y 12 10 3 = i1J3T y 9 10 3 + i1J3T y 12 9 3 := by
    simp only [i1J3T, log_div h10 h12, log_div h10 h9, log_div h9 h12]; ring
  rw [e]
  field_simp
  ring

variable {h D k u : ℝ}

theorem lkQ_pos (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) : 0 < lkQ h D k := by
  rw [show lkQ h D k = (h + D) * (D + k) + h * (h + (D + k)) by rw [lkQ]; ring]; positivity

theorem p3_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    (hd : h * (h + D) - u * (D + k) * k ≠ 0) {w : List ℕ} (hw : PvOk p3Tab 5 w) :
    pvWords (fun i => (p3Rat h D k i).val) 5 w u = p3V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  refine rat_fib (κ := (D + k) * k) (by positivity) rfl (fun i hi => ?_) (by decide) (by decide)
    (by decide) rfl (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_)
    ⟨rfl, rfl⟩ (fun y hy hyb => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu
    (fun e => hd ?_) hw
  · match i, hi with
    | 1, _ => exact .inr rfl
    | 2, _ | 3, _ | _ + 4, _ => exact .inl (by simp only [p3Root]; positivity)
  · sl_unfold [p3Rat]; field_simp; ring
  · sl_unfold [p3Rat]; positivity
  · simp only [p3Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [p3Rat]; constructor <;> positivity)
  · obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = h * (h + D) + y * -((D + k) * k) := ⟨_, rfl⟩
    have h1 : Δ ≠ 0 := fun h => hyb (by rw [eq_div_iff (by positivity)]; linarith)
    have h2 : (y + -(h * (h + D) / ((D + k) * k)))⁻¹ = -((D + k) * k) / Δ := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ]; field_simp; ring
    simp only [p3Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg] <;> sl_unfold [p3Rat, p3Root] <;>
      (try simp only [h2, ← hΔ]) <;> first | (field_simp; done) | (field_simp; ring1) |
        (field_simp; simp only [hΔ, lkQ]; ring1)
  · simp only [p3Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [p3Tab, p3Lim] <;> positivity
  · simp only [p3Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [p3Tab, p3Rat, p3Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp
  · rw [e]; field_simp; ring

theorem p3_log (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    (hd : h * (h + D) - u * (D + k) * k ≠ 0) : 0 < (p3Rat h D k 6).val u ∧
      (p3Rat h D k 6).val u = (h * (h + D) + u * lkQ h D k) / (u * lkQ h D k) ∧
        p3V h D k u [6] = -log ((p3Rat h D k 6).val u) := by
  have hQ := lkQ_pos hh hH hG
  have c6 : (p3Rat h D k 6).val u = (h * (h + D) + u * lkQ h D k) / (u * lkQ h D k) := by
    sl_unfold [p3Rat]
  have p6 : 0 < (p3Rat h D k 6).val u := by rw [c6]; positivity
  refine ⟨p6, c6, ?_⟩
  rw [← p3_fib hh hH hG hk hu hd (by unfold PvOk; decide), ← mwordInf_singleton p6]; simp [pvWords]

/-- The term as a sum of words in `t`. -/
theorem p3_words (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    (hd : h * (h + D) - u * (D + k) * k ≠ 0) {t : ℝ} (ht : 0 < t) :
    i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 12 10 3 = (p3Words.map fun w =>
      p3Coef h D k u w * mword (w.map fun i => (p3Rat h D k i).val u) t).sum := by
  have hQ := lkQ_pos hh hH hG
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  set c := fun i => (p3Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, p3Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, p3Rat]
  have c2 : c 2 = (h + (D + k)) / h := by sl_unfold [hc, p3Rat]
  have c3 : c 3 = lkQ h D k / (h * (h + (D + k))) := by sl_unfold [hc, p3Rat]
  obtain ⟨p6, c6, v6⟩ : 0 < c 6 ∧ c 6 = _ ∧ _ := p3_log hh hH hG hk hu hd
  have p2 : 0 < c 2 := by rw [c2]; positivity
  have p3 : 0 < c 3 := by rw [c3]; positivity
  have v16 : p3V h D k u [1, 6] = mwordInf [1, c 6] := by
    rw [← p3_fib hh hH hG hk hu hd (by unfold PvOk; decide), ← c1]; simp [pvWords, hc]
  have a3 (t : ℝ) (ht : 0 < t) : (i1LastAffine (y t) 3).1 =
      (t + 1) ^ 2 * (lkQ h D k / (k * (D + k))) := by
    simp [y, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r3 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 3 = (t + 1) * lkQ h D k / (k * (h + (D + k))) := by
    rw [i1J3Ratio, a3 t ht]; simp [y, i1LastAffine, i1UChart]; field_simp; ring
  have r10 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 10 = (t + 1) *
      (t * h * (h + (D + k)) + lkQ h D k) / (k * (h + (D + k) + t * h)) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r12 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 12 = (t + 1) *
      (h * (h + D) + u * lkQ h D k) / (k * u * (h + (D + k))) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have q1 : i1J3Ratio (y t) 12 / i1J3Ratio (y t) 3 = c 6 := by
    rw [r12 t ht, r3 t ht, c6]; field_simp
  have q2 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 10 / i1J3Ratio (y t) 3 =
      (t / c 3 + 1) / (t / c 2 + 1) := by
    rw [r10 t ht, r3 t ht, c2, c3]; field_simp; ring
  have h23 : c 3 ≠ c 2 := by
    rw [c2, c3, ← sub_ne_zero, show lkQ h D k / (h * (h + (D + k))) - (h + (D + k)) / h =
      -((D + k) * k / (h * (h + (D + k)))) by field_simp; simp only [lkQ]; ring]
    exact neg_ne_zero.2 (by positivity)
  have q3 : i1J3Ratio (y t) 10 / i1J3Ratio (y t) 12 = (t / c 3 + 1) / (t / c 2 + 1) / c 6 := by
    rw [← q1, ← q2 t ht, div_div_div_cancel_right₀]; rw [r3 t ht]; positivity
  have hl : log ((t / c 3 + 1) / (t / c 2 + 1)) = mword [c 3] t - mword [c 2] t := by
    rw [log_div (by positivity) (by positivity), lk_log p3 ht, lk_log p2 ht]
  have m (x : ℝ) (hx : 0 < x) := mword_mul [1] [x] (by simp) (by simp [hx.le]) ht
  change log (i1LastAffine (y t) 3).1 * log (i1J3Ratio (y t) 10 / i1J3Ratio (y t) 12) +
    dilogI (1 - i1J3Ratio (y t) 12 / i1J3Ratio (y t) 3) -
      dilogI (1 - i1J3Ratio (y t) 10 / i1J3Ratio (y t) 3) = _
  rw [q1, q2 t ht, q3, dilog_inf p6, dilog_ratio p3 p2 h23 ht, a3 t ht, log_mul (by positivity)
    (by positivity), log_pow, show t + 1 = t / 1 + 1 by simp, lk_log one_pos ht, log_div
    (by positivity) p6.ne', hl]
  have m2 := m _ p2
  have m3 := m _ p3
  simp [HPL.shuffle, HPL.shuffleAux] at m2 m3
  simp [p3Words, p3Coef, v6, v16, c0, c1]
  linear_combination 2 * m3 - 2 * m2

/-- **The pair `i = 3`.** The `t` integral of `-y₂ T(12,10;3) / (2 δ β²)` in the chart is a sum of
words in `u` on both sides of the zero of the leading coefficient of `δ`; behind it the integral is
a principal value, and no `π ^ 2` occurs. -/
theorem p3_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u)
    (hd : h * (h + D) - u * (D + k) * k ≠ 0) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * -(t * (1 + t) ^ 2 * (y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) *
        (i1J3T y 12 10 3 / i1J3Beta y ^ 2)))) |lkTd u h D k|
      (p3Words.map fun w => p3Coef h D k u w * (lkPf u h D k 0 * p3V h D k u (1 :: w) +
        lkPf u h D k 1 * p3V h D k u (5 :: w) -
        (lkPf u h D k 0 + lkPf u h D k 1) * p3V h D k u (4 :: w) + lkPf u h D k 2 *
          if w = [] then (lkTb h D)⁻¹ else (p3V h D k u w - p3V h D k u (4 :: w.tail)) /
            (lkTb h D - (p3Rat h D k (w.headD 0)).val u))).sum := by
  have hQ := lkQ_pos hh hH hG
  have c1 : (p3Rat h D k 1).val u = 1 := by sl_unfold [p3Rat]
  have c2 : (p3Rat h D k 2).val u = (h + (D + k)) / h := by sl_unfold [p3Rat]
  have c3 : (p3Rat h D k 3).val u = lkQ h D k / (h * (h + (D + k))) := by sl_unfold [p3Rat]
  have c4 : (p3Rat h D k 4).val u = lkTb h D := by sl_unfold [p3Rat, lkTb]
  have c5 : (p3Rat h D k 5).val u = lkTd u h D k := by
    rw [lkTd]; sl_unfold [p3Rat]; congr 1; ring
  have p4 : 0 < lkTb h D := by unfold lkTb; positivity
  have hc : lkTd u h D k ≠ 0 := div_ne_zero (by positivity) hd
  have H := term_value (T := p3Tab) (c := fun i => (p3Rat h D k i).val) (d := 5) (e := 1) (m := 4)
    (y := u) (fun w hw => p3_fib hh hH hG hk hu hd hw) (lkPf u h D k 0) (lkPf u h D k 1)
    (-(lkPf u h D k 0 + lkPf u h D k 1)) (lkPf u h D k 2) (p3Coef h D k u) p3Words
    (by unfold PvOk; decide) (fun i hi h5 => ?_) (c5 ▸ hc) c1 (by decide) (c4 ▸ p4) (by decide)
    ?_ (fun hn => ?_)
  · simp only [c4, c5] at H
    convert H.congr (b := 0) (abs_pos.2 hc) fun t ht hne _ => ?_ using 1
    · exact congrArg List.sum (List.map_congr_left fun w _ => by ring)
    · have h0 : t + lkTd u h D k ≠ 0 := fun h => hne (by
        rw [← abs_neg, ← eq_neg_of_add_eq_zero_left h, abs_of_pos ht])
      exact (congrArg (t * ·) (lk_pf hu hh hD hH hG hk hd ht h0 _)).trans (by
        rw [p3_words hh hH hG hk hu hd ht]; ring)
  · simp only [p3Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 | (sl_unfold [p3Rat]; positivity)
  · have e2 : (h + (D + k)) / h - lkTb h D = k / h := by rw [lkTb]; field_simp; ring
    have e3 : lkQ h D k / (h * (h + (D + k))) - lkTb h D = k / (h + (D + k)) := by
      rw [lkTb]; field_simp; simp only [lkQ]; ring
    have e1 : 1 - lkTb h D = -(D / h) := by rw [lkTb]; field_simp; ring
    have e0 : ∀ w ∈ p3Words, ∀ x ∈ w.head?, x < 4 := by decide
    intro w hw x hx
    have := e0 w hw x hx
    rw [← sub_ne_zero, c4]
    interval_cases x
    · simpa [RatLetter.val, RatLetter.num, p3Rat, listPoly] using p4.ne'
    · rw [c1, e1]; exact neg_ne_zero.2 (div_ne_zero hD hh.ne')
    · rw [c2, e2]; positivity
    · rw [c3, e3]; positivity
  · obtain ⟨-, c6, v6⟩ := p3_log hh hH hG hk hu hd
    have c0 : (p3Rat h D k 0).val u = 0 := by sl_unfold [p3Rat]
    simp only [c5] at hn ⊢
    obtain ⟨E, hE⟩ : ∃ E, E = u * (D + k) * k - h * (h + D) := ⟨_, rfl⟩
    have e : -lkTd u h D k = (h + D) * (h + (D + k)) / E := by
      rw [lkTd, ← div_neg, hE, neg_sub]
    have hE0 : 0 < E := (div_pos_iff_of_pos_left (by positivity)).1 (e ▸ neg_pos.2 hn)
    have a2 : -lkTd u h D k + (h + (D + k)) / h =
        (h + (D + k)) * (u * ((D + k) * k)) / (h * E) := by
      rw [e]; field_simp; rw [hE]; ring
    have a3 : -lkTd u h D k + lkQ h D k / (h * (h + (D + k))) =
        (h * (h + D) + u * lkQ h D k) * ((D + k) * k) / (h * (h + (D + k)) * E) := by
      rw [e]; field_simp; rw [hE]; simp only [lkQ]; ring
    have hN : 0 < h * (h + D) + u * lkQ h D k := by positivity
    simp only [p3Words, p3Coef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pvCorr,
      c0, c1, c2, c3, v6, c6, mwordInf_c1, a2, a3]
    rw [mwordInf_singleton (by positivity), mwordInf_singleton (by positivity)]
    simp (disch := positivity) only [log_div, log_mul]
    ring

end QED.ThreeLoopE
