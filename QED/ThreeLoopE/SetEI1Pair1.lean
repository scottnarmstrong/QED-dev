/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Pair3

/-!
# The regrouped pair `i = 1`

The terms `T(9,10;1) / β²` and `T(11,9;1) / α²` of `J₃` have the sum `T(11,10;1) / β²` plus a term
without the pole `δ`. The `t` integral of the first part is a sum of words in `u` glued at up to
four roots: the zero `u_d` of the leading coefficient of `δ`, `1`, `r_b`, and `r_a` if `D < 0`.
Notation as in `SetEI1Pair3`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI dilogI_zero)

namespace QED.ThreeLoopE

/-- The letters: as `p3Rat` up to `5`, then `h / (u G + h)` and `P / (u G + h)`. -/
def p1Rat (h D k : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [h + (D + k)], [h]⟩
  | 3 => ⟨0, 0, [lkQ h D k], [h * (h + (D + k))]⟩
  | 4 => ⟨0, 0, [h + D], [h]⟩
  | 5 => ⟨0, 0, [(h + D) * (h + (D + k))], [h * (h + D), -((D + k) * k)]⟩
  | 6 => ⟨0, 0, [h], [h, D + k]⟩
  | _ => ⟨0, 0, [h + (D + k)], [h, D + k]⟩

/-- The table. -/
def p1Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, []), (0, 3, []), (0, 4, []), (1, 2, []), (1, 3, []), (1, 4, []),
    (2, 3, []), (2, 4, []), (3, 4, []), (0, 5, [(1, -1)]), (0, 6, [(2, -1)]), (0, 7, [(2, -1)]),
    (1, 6, [(0, 1), (2, -1)]), (1, 7, [(3, 1), (2, -1)]), (6, 7, [(2, -1)]),
    (4, 6, [(5, 1), (2, -1)]), (4, 7, [(4, 1), (2, -1)]), (1, 5, [(7, 1), (1, -1)]),
    (2, 5, [(0, 1), (1, -1)]), (3, 5, [(6, 1), (1, -1)]), (5, 6, [(6, 1), (1, -1), (2, -1)]),
    (5, 7, [(0, 1), (2, -1), (1, -1)])]
  lead := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 2), (0, 1), (0, 2)]
  scales := [0]
  atoms := []

/-- The kernels in `u` are `1 / (u + p1Root h D k i)`. -/
noncomputable def p1Root (h D k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(h * (h + D) / ((D + k) * k))
  | 2 => h / (D + k)
  | 3 => -1
  | 4 => -(h * k / ((h + D) * (D + k)))
  | 5 => D * h / ((h + D) * (D + k))
  | 6 => h * (h + D) / lkQ h D k
  | _ => (h + D) / k

/-- The positive roots of the kernels: `u_d`, `1`, `r_b`, `r_a`. -/
noncomputable def p1Z (h D k : ℝ) : Finset ℝ :=
  ({h * (h + D) / ((D + k) * k), 1, h * k / ((h + D) * (D + k)), -(D * h / ((h + D) * (D + k)))} :
    Finset ℝ).filter (0 < ·)

/-- A word at infinity in the letters `p1Rat`, as a sum of words in `u` glued at the roots. -/
noncomputable def p1V (h D k u : ℝ) (w : List ℕ) : ℝ :=
  (fib p1Tab w.length w).value 0 (p3Lim h D k) fun v =>
    mwordGlues 0 ((p1Z h D k).sort (· ≤ ·)) (v.map (p1Root h D k)) u

/-- The words in `t` of `T(11,10;1)`. -/
def p1Words : List (List ℕ) := [[], [1], [3], [2], [6], [7], [1, 3], [3, 1], [1, 2], [2, 1], [1, 6],
  [6, 1], [1, 7], [7, 1], [7, 6], [7, 7], [2, 3], [2, 2]]

/-- Their coefficients. -/
noncomputable def p1Coef (h D k : ℝ) : List ℕ → ℝ
  | [] => log ((h + (D + k)) / k) * log (lkQ h D k / (h * (h + (D + k)))) -
      mwordInf [1, h / (h + (D + k))] + mwordInf [1, lkQ h D k / (h + (D + k)) ^ 2]
  | [1] => log (lkQ h D k / (h * (h + (D + k))))
  | [3] => log ((h + (D + k)) / k)
  | [2] => -log ((h + (D + k)) / k) - log (lkQ h D k / (h + (D + k)) ^ 2)
  | [6] => -log ((h + (D + k)) / k)
  | [7] => log ((h + (D + k)) / k) + log (h / (h + (D + k)))
  | [1, 3] | [3, 1] | [1, 7] | [7, 1] | [7, 6] | [2, 2] => 1
  | _ => -1

/-- **Regrouping.** The two terms with `v₁` and the pole `δ` as in `i1J3GroupRest`; only the first
term on the right has the pole. -/
theorem p1_regroup {y : Fin 8 → ℝ} (hα : i1J3Alpha y ≠ 0) (hβ : i1J3Beta y ≠ 0)
    (hδ : i1J3Alpha y - i1J3Beta y ≠ 0) (h9 : i1J3Ratio y 9 ≠ 0) (h10 : i1J3Ratio y 10 ≠ 0)
    (h11 : i1J3Ratio y 11 ≠ 0) : y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) *
      (i1J3T y 9 10 1 / i1J3Beta y ^ 2 + i1J3T y 11 9 1 / i1J3Alpha y ^ 2) =
    y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) * (i1J3T y 11 10 1 / i1J3Beta y ^ 2) -
      y 2 * (i1J3Alpha y + i1J3Beta y) / (2 * (i1J3Alpha y * i1J3Beta y) ^ 2) * i1J3T y 11 9 1 := by
  have e : i1J3T y 11 10 1 = i1J3T y 9 10 1 + i1J3T y 11 9 1 := by
    simp only [i1J3T, log_div h10 h11, log_div h10 h9, log_div h9 h11]; ring
  rw [e]
  field_simp
  ring

variable {h D k u : ℝ}

theorem p1_fib (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (hZ : u ∉ p1Z h D k) {w : List ℕ} (hw : PvOk p1Tab 5 w) :
    pvWords (fun i => (p1Rat h D k i).val) 5 w u = p1V h D k u w := by
  have hQ := lkQ_pos hh hH hG
  have mZ {x : ℝ} (hx : 0 < x) (e : x = h * (h + D) / ((D + k) * k) ∨ x = 1 ∨
      x = h * k / ((h + D) * (D + k)) ∨ x = -(D * h / ((h + D) * (D + k)))) : x ∈ p1Z h D k := by
    simp only [p1Z, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; exact ⟨e, hx⟩
  refine rat_roots (κ := (D + k) * k) (b := h * (h + D) / ((D + k) * k)) (fun z hz => ?_)
    (mZ (by positivity) (.inl rfl)) rfl (fun i hi => ?_) (by decide) (by decide) (by decide) rfl
    (by positivity) (fun y => ?_) (fun y _ => ?_) (fun i h0 hi h5 y hy => ?_) ⟨rfl, rfl⟩
    (fun y hy hyZ => ?_) rfl (fun i hi h0 => ?_) (fun i hi h0 => ?_) rfl hu hZ hw
  · exact (Finset.mem_filter.1 hz).2
  · match i, hi with
    | 1, _ | 3, _ | 4, _ =>
      exact .inr (mZ (by simp only [p1Root, neg_neg]; positivity) (by simp [p1Root]))
    | 2, _ | 6, _ | _ + 7, _ => exact .inl (by simp only [p1Root]; positivity)
    | 5, _ =>
      rcases hD.lt_or_gt with h | h
      · exact .inr (mZ (by simp only [p1Root]; exact neg_pos.2 (div_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos h hh) (by positivity))) (by simp [p1Root]))
      · exact .inl (by simp only [p1Root]; positivity)
  · sl_unfold [p1Rat]; field_simp; ring
  · sl_unfold [p1Rat]; positivity
  · simp only [p1Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 |
      (sl_unfold [p1Rat]; constructor <;> positivity)
  · have hne : y ≠ h * (h + D) / ((D + k) * k) ∧ y ≠ 1 ∧ y ≠ h * k / ((h + D) * (D + k)) ∧
        y ≠ -(D * h / ((h + D) * (D + k))) := by
      simpa [p1Z, hy] using hyZ
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = h * (h + D) + y * -((D + k) * k) := ⟨_, rfl⟩
    obtain ⟨Δ₄, hΔ₄⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) - h * k := ⟨_, rfl⟩
    obtain ⟨Δ₅, hΔ₅⟩ : ∃ Δ, Δ = y * ((h + D) * (D + k)) + D * h := ⟨_, rfl⟩
    have h1 : Δ ≠ 0 := fun h => hne.1 (by rw [eq_div_iff (by positivity)]; linarith)
    have h4 : Δ₄ ≠ 0 := fun h => hne.2.2.1 (by rw [eq_div_iff (by positivity)]; linarith)
    have h5 : Δ₅ ≠ 0 := fun h => hne.2.2.2 (by rw [eq_neg_iff_add_eq_zero]; field_simp; linarith)
    have h3 : y + -1 ≠ 0 := fun h => hne.2.1 (by linarith)
    have e1 : (y + -(h * (h + D) / ((D + k) * k)))⁻¹ = -((D + k) * k) / Δ := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ]; field_simp; ring
    have e4 : (y + -(h * k / ((h + D) * (D + k))))⁻¹ = (h + D) * (D + k) / Δ₄ := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ₄]; field_simp; ring
    have e5 : (y + D * h / ((h + D) * (D + k)))⁻¹ = (h + D) * (D + k) / Δ₅ := by
      rw [inv_eq_iff_eq_inv, inv_div, hΔ₅]; field_simp
    simp only [p1Tab, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    and_intros <;> simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg] <;> sl_unfold [p1Rat, p1Root] <;>
      (try simp only [e1, e4, e5, ← hΔ]) <;> field_simp
    all_goals subst hΔ hΔ₄ hΔ₅; (try simp only [lkQ]); ring1
  · simp only [p1Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [p1Tab, p3Lim] <;> positivity
  · simp only [p1Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [p1Tab, p1Rat, p3Lim] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp

/-- The dilogarithm of `1 - c (t / a + 1) / (t / b + 1)` with `a = b c` as a sum of words. -/
theorem dilog_shift {a b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (hab : a = b * c) (ht : 0 < t) :
    dilogI (1 - c * (t / a + 1) / (t / b + 1)) =
      -mwordInf [1, c] + log c * mword [b] t + mword [b, a] t - mword [b, b] t := by
  subst hab
  rcases eq_or_ne c 1 with rfl | h
  · simp [mwordInf_c11, div_self (by positivity : t / b + 1 ≠ 0), dilogI_zero]
  have hX {t : ℝ} (ht : 0 ≤ t) :
      1 - c * (t / (b * c) + 1) / (t / b + 1) = (1 - c) * (t / b + 1)⁻¹ := by
    field_simp; ring
  have hd {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => (1 - c) * (t / b + 1)⁻¹)
      ((1 - c) * (t / b + 1)⁻¹ * (-1 * (t + b)⁻¹)) t :=
    (((lk_lin hb ht).inv (by positivity)).const_mul _).congr_deriv (by field_simp)
  have key := dilog_words (X := fun t => (1 - c) * (t / b + 1)⁻¹) (l := log c)
    (v := dilogI (1 - c)) [(-1, b)] [(1, b * c), (-1, b)] (by simp [hb.le])
    (by simp [hb.le, (mul_pos hb hc).le]) (fun t ht => (hd ht.le).congr_deriv (by simp))
    (fun t ht => ⟨mul_ne_zero (sub_ne_zero.2 h.symm) (by positivity), fun h1 => by
      have := hX ht.le; have : 0 < c * (t / (b * c) + 1) / (t / b + 1) := by positivity
      linarith⟩)
    (fun t ht => by
      rw [← hX ht.le, sub_sub_cancel, log_div (by positivity) (by positivity), log_mul hc.ne'
        (by positivity), lk_log (by positivity) ht, lk_log hb ht]; simp; ring)
    (by simpa [Function.comp_def] using mwordReg_of_hasDerivAt ((i1J3_hasDerivAt_dilogI
      (x := (1 - c) * (0 / b + 1)⁻¹) (by simpa using hc.ne')).comp 0 (hd le_rfl))) ht
  rw [hX ht.le, key, dilog_inf hc]; simp; ring

/-- The term as a sum of words in `t`. -/
theorem p1_words (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u) {t : ℝ}
    (ht : 0 < t) : i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 11 10 1 = (p1Words.map fun w =>
      p1Coef h D k w * mword (w.map fun i => (p1Rat h D k i).val u) t).sum := by
  have hQ := lkQ_pos hh hH hG
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  set c := fun i => (p1Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, p1Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, p1Rat]
  have c2 : c 2 = (h + (D + k)) / h := by sl_unfold [hc, p1Rat]
  have c3 : c 3 = lkQ h D k / (h * (h + (D + k))) := by sl_unfold [hc, p1Rat]
  have c6 : c 6 = h / (h + u * (D + k)) := by sl_unfold [hc, p1Rat]
  have c7 : c 7 = (h + (D + k)) / (h + u * (D + k)) := by sl_unfold [hc, p1Rat]
  have p2 : 0 < c 2 := by rw [c2]; positivity
  have p3 : 0 < c 3 := by rw [c3]; positivity
  have p6 : 0 < c 6 := by rw [c6]; positivity
  have p7 : 0 < c 7 := by rw [c7]; positivity
  have a1 : (i1LastAffine (y t) 1).1 = (t + 1) * ((h + (D + k)) / k) := by
    simp [y, i1LastAffine, i1UChart]; field_simp; ring
  have r1 : i1J3Ratio (y t) 1 = (t + 1) * ((h + (D + k)) / k) := by
    rw [i1J3Ratio, a1]; simp [y, i1LastAffine, i1UChart]
  have r10 : i1J3Ratio (y t) 10 = (t + 1) *
      (t * h * (h + (D + k)) + lkQ h D k) / (k * (h + (D + k) + t * h)) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have r11 : i1J3Ratio (y t) 11 = (t + 1) * (h + (D + k)) * (t * (h + u * (D + k)) + h) /
      (k * (t * (h + u * (D + k)) + (h + (D + k)))) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have q1 : i1J3Ratio (y t) 11 / i1J3Ratio (y t) 1 =
      h / (h + (D + k)) * (t / c 6 + 1) / (t / c 7 + 1) := by
    rw [r11, r1, c6, c7]; field_simp
  have q2 : i1J3Ratio (y t) 10 / i1J3Ratio (y t) 1 =
      lkQ h D k / (h + (D + k)) ^ 2 * (t / c 3 + 1) / (t / c 2 + 1) := by
    rw [r10, r1, c2, c3]; field_simp; ring
  have q3 : i1J3Ratio (y t) 10 / i1J3Ratio (y t) 11 = (i1J3Ratio (y t) 10 / i1J3Ratio (y t) 1) /
      (i1J3Ratio (y t) 11 / i1J3Ratio (y t) 1) := by
    rw [div_div_div_cancel_right₀]; rw [r1]; positivity
  have m (x : ℝ) (hx : 0 < x) := mword_mul [1] [x] (by simp) (by simp [hx.le]) ht
  have m2 := m _ p2
  have m3 := m _ p3
  have m6 := m _ p6
  have m7 := m _ p7
  simp [HPL.shuffle, HPL.shuffleAux] at m2 m3 m6 m7
  change log (i1LastAffine (y t) 1).1 * log (i1J3Ratio (y t) 10 / i1J3Ratio (y t) 11) +
    dilogI (1 - i1J3Ratio (y t) 11 / i1J3Ratio (y t) 1) -
      dilogI (1 - i1J3Ratio (y t) 10 / i1J3Ratio (y t) 1) = _
  rw [q3, q1, q2, dilog_shift p7 (by positivity) (by rw [c6, c7]; field_simp) ht,
    dilog_shift p2 (by positivity) (by rw [c2, c3]; field_simp) ht, a1]
  simp (disch := positivity) only [log_div, log_mul, log_pow]
  rw [show t + 1 = t / 1 + 1 by simp, lk_log one_pos ht, lk_log p2 ht, lk_log p3 ht, lk_log p6 ht,
    lk_log p7 ht]
  simp [p1Words, p1Coef, c1]
  simp (disch := positivity) only [log_div, log_mul, log_pow]
  linear_combination m3 - m2 - m6 + m7

/-- The `π ^ 2` terms of the pole `d` cancel. -/
theorem p1_corr (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hu : 0 < u)
    (hn : -lkTd u h D k > 0) : (p1Words.map fun w => -p1Coef h D k w *
      pvCorr (-lkTd u h D k) (w.map fun i => (p1Rat h D k i).val u)).sum = 0 := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨E, hE⟩ : ∃ E, E = u * (D + k) * k - h * (h + D) := ⟨_, rfl⟩
  have e : -lkTd u h D k = (h + D) * (h + (D + k)) / E := by rw [lkTd, ← div_neg, hE, neg_sub]
  have hE0 : 0 < E := (div_pos_iff_of_pos_left (by positivity)).1 (e ▸ hn)
  have a2 : -lkTd u h D k + (h + (D + k)) / h = (h + (D + k)) * (u * ((D + k) * k)) / (h * E) := by
    rw [e]; field_simp; rw [hE]; ring
  have a3 : -lkTd u h D k + lkQ h D k / (h * (h + (D + k))) =
      (h * (h + D) + u * lkQ h D k) * ((D + k) * k) / (h * (h + (D + k)) * E) := by
    rw [e]; field_simp; rw [hE]; simp only [lkQ]; ring
  have a6 : -lkTd u h D k + h / (h + u * (D + k)) =
      (D + k) * (h * (h + D) + u * lkQ h D k) / (E * (h + u * (D + k))) := by
    rw [e]; field_simp; rw [hE]; simp only [lkQ]; ring
  have a7 : -lkTd u h D k + (h + (D + k)) / (h + u * (D + k)) =
      u * (D + k) * (h + (D + k)) ^ 2 / (E * (h + u * (D + k))) := by
    rw [e]; field_simp; rw [hE]; ring
  simp only [p1Words, p1Coef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pvCorr]
  sl_unfold [p1Rat]
  simp only [mwordInf_c1, a2, a3, a6, a7]
  simp (disch := positivity) only [mwordInf_singleton, log_div, log_mul, log_pow]
  ring

/-- **The pair `i = 1`.** The `t` integral of `y₂ T(11,10;1) / (2 δ β²)` in the chart is a sum of
words in `u` glued at the roots; behind `u_d` it is a principal value, and no `π ^ 2` occurs. -/
theorem p1_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) (hZ : u ∉ p1Z h D k) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * (t * (1 + t) ^ 2 * (y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) *
        (i1J3T y 11 10 1 / i1J3Beta y ^ 2)))) |lkTd u h D k|
      (p1Words.map fun w => -p1Coef h D k w * (lkPf u h D k 0 * p1V h D k u (1 :: w) +
        lkPf u h D k 1 * p1V h D k u (5 :: w) -
        (lkPf u h D k 0 + lkPf u h D k 1) * p1V h D k u (4 :: w) + lkPf u h D k 2 *
          if w = [] then (lkTb h D)⁻¹ else (p1V h D k u w - p1V h D k u (4 :: w.tail)) /
            (lkTb h D - (p1Rat h D k (w.headD 0)).val u))).sum := by
  have hQ := lkQ_pos hh hH hG
  have hne : u ≠ h * (h + D) / ((D + k) * k) ∧ u ≠ 1 ∧ u ≠ h * k / ((h + D) * (D + k)) ∧
      u ≠ -(D * h / ((h + D) * (D + k))) := by simpa [p1Z, hu] using hZ
  have hd : h * (h + D) - u * (D + k) * k ≠ 0 := fun e => hne.1 (by
    rw [eq_div_iff (by positivity)]; linarith)
  have c1 : (p1Rat h D k 1).val u = 1 := by sl_unfold [p1Rat]
  have c4 : (p1Rat h D k 4).val u = lkTb h D := by sl_unfold [p1Rat, lkTb]
  have c5 : (p1Rat h D k 5).val u = lkTd u h D k := by
    rw [lkTd]; sl_unfold [p1Rat]; congr 1; ring
  have p4 : 0 < lkTb h D := by unfold lkTb; positivity
  have hc : lkTd u h D k ≠ 0 := div_ne_zero (by positivity) hd
  have H := term_value (T := p1Tab) (c := fun i => (p1Rat h D k i).val) (d := 5) (e := 1) (m := 4)
    (y := u) (fun w hw => p1_fib hh hH hG hk hD hu hZ hw) (lkPf u h D k 0) (lkPf u h D k 1)
    (-(lkPf u h D k 0 + lkPf u h D k 1)) (lkPf u h D k 2) (fun w => -p1Coef h D k w) p1Words
    (by unfold PvOk; decide) (fun i hi h5 => ?_) (c5 ▸ hc) c1 (by decide) (c4 ▸ p4) (by decide)
    ?_ (fun hn => c5 ▸ p1_corr hh hH hG hk hu (by simpa [c5] using hn))
  · simp only [c4, c5] at H
    convert H.congr (b := 0) (abs_pos.2 hc) fun t ht hne _ => ?_ using 1
    · exact congrArg List.sum (List.map_congr_left fun w _ => by ring)
    · have h0 : t + lkTd u h D k ≠ 0 := fun h => hne (by
        rw [← abs_neg, ← eq_neg_of_add_eq_zero_left h, abs_of_pos ht])
      have e := lk_pf hu hh hD hH hG hk hd ht h0
        (-i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 11 10 1)
      simp only [neg_div, mul_neg, neg_neg] at e
      exact (congrArg (t * ·) e).trans (by
        rw [p1_words hh hH hG hk hu ht]
        simp only [p1Words, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring)
  · simp only [p1Tab, List.length_cons, List.length_nil] at hi
    interval_cases i <;> first | exact absurd rfl h5 | (sl_unfold [p1Rat]; positivity)
  · have e0 : ∀ w ∈ p1Words, ∀ x ∈ w.head?, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 7 := by decide
    intro w hw x hx
    rw [c4]
    rcases e0 w hw x hx with rfl | rfl | rfl | rfl | rfl <;> sl_unfold [p1Rat, lkTb] <;> intro e
    · exact hD (by field_simp at e; linarith)
    · field_simp at e; linarith
    · field_simp at e; simp only [lkQ] at e; nlinarith
    · exact hne.2.2.2 (by field_simp at e ⊢; first | linear_combination e | linear_combination -e)
    · exact hne.2.2.1 (by field_simp at e ⊢; first | linear_combination e | linear_combination -e)

end QED.ThreeLoopE
