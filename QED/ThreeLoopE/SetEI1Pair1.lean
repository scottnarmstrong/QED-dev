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
without the pole `δ`. The `t` integral of the first part is a sum of words in `u` glued at up to four
roots: the zero `u_d` of the leading coefficient of `δ`, `1`, `r_b` and, in the chart `p > q`, `r_a`.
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
    | 1, _ | 3, _ | 4, _ => exact .inr (mZ (by simp only [p1Root, neg_neg]; positivity) (by simp [p1Root]))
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

end QED.ThreeLoopE
