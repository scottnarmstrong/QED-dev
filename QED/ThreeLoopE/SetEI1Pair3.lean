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
Notation as in `SetEI1Link`: `h = s g²`, `D = 2 g + 1`, `k = g²`.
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

variable {h D k u : ℝ}

theorem p3_fib (hh : 0 < h) (hD : 0 < D) (hk : 0 < k) (hu : 0 < u)
    (hd : h * (h + D) - u * (D + k) * k ≠ 0) {w : List ℕ} (hw : PvOk p3Tab 5 w) :
    pvWords (fun i => (p3Rat h D k i).val) 5 w u = p3V h D k u w := by
  have hQ : 0 < lkQ h D k := by unfold lkQ; positivity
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
    interval_cases i <;> first | exact absurd rfl h5 | (sl_unfold [p3Rat]; constructor <;> positivity)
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
    interval_cases i <;> sl_unfold [p3Tab, p3Rat, p3Lim] <;> refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | field_simp
  · rw [e]; field_simp; ring

/-- The term as a sum of words in `t`. -/
theorem p3_words (hh : 0 < h) (hD : 0 < D) (hk : 0 < k) (hu : 0 < u)
    (hd : h * (h + D) - u * (D + k) * k ≠ 0) {t : ℝ} (ht : 0 < t) :
    i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 12 10 3 = (p3Words.map fun w =>
      p3Coef h D k u w * mword (w.map fun i => (p3Rat h D k i).val u) t).sum := by
  have hQ : 0 < lkQ h D k := by unfold lkQ; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  set c := fun i => (p3Rat h D k i).val u with hc
  have c0 : c 0 = 0 := by sl_unfold [hc, p3Rat]
  have c1 : c 1 = 1 := by sl_unfold [hc, p3Rat]
  have c2 : c 2 = (h + (D + k)) / h := by sl_unfold [hc, p3Rat]
  have c3 : c 3 = lkQ h D k / (h * (h + (D + k))) := by sl_unfold [hc, p3Rat]
  have c6 : c 6 = (h * (h + D) + u * lkQ h D k) / (u * lkQ h D k) := by sl_unfold [hc, p3Rat]
  have p2 : 0 < c 2 := by rw [c2]; positivity
  have p3 : 0 < c 3 := by rw [c3]; positivity
  have p6 : 0 < c 6 := by rw [c6]; positivity
  have v6 : p3V h D k u [6] = -log (c 6) := by
    rw [← p3_fib hh hD hk hu hd (by unfold PvOk; decide), ← mwordInf_singleton p6]; simp [pvWords, hc]
  have v16 : p3V h D k u [1, 6] = mwordInf [1, c 6] := by
    rw [← p3_fib hh hD hk hu hd (by unfold PvOk; decide), ← c1]; simp [pvWords, hc]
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
  sorry

end QED.ThreeLoopE
