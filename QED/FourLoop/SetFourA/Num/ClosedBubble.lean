/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Statement
import QED.Chain.VPChainPiHat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The bubble and the vacuum polarization in closed form

With `v = decay Q` one has `Q = 1 / v - v` and `√(Q² + 4) = 1 / v + v`, and the denominator of the
bubble is a product of two linear factors.

* `bubble_closed`: the integral of `1 / (1 + Q² u (1 - u))` over `0 < u < 1` is `bubble Q`;
* `photon_closed`: the vacuum polarization at `Q²` is `photonClosed Q`.
-/

@[expose] public section

open MeasureTheory Set
open QED.ThreeLoop (piHatTwo)

namespace QED.FourLoop.SetFourA.Num

/-! ### The variable `decay Q` -/

theorem decay_pos {Q : ℝ} (hQ : 0 ≤ Q) : 0 < decay Q := by
  have : 0 < √(Q ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  unfold decay
  positivity

theorem root_decay {Q : ℝ} (hQ : 0 ≤ Q) : √(Q ^ 2 + 4) = 1 / decay Q + decay Q := by
  have h : 0 < √(Q ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have e := Real.sq_sqrt (by positivity : 0 ≤ Q ^ 2 + 4)
  unfold decay
  field_simp
  linear_combination e

theorem length_decay {Q : ℝ} (hQ : 0 ≤ Q) : Q = 1 / decay Q - decay Q := by
  have h : 0 < √(Q ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have e := Real.sq_sqrt (by positivity : 0 ≤ Q ^ 2 + 4)
  unfold decay
  field_simp
  linear_combination -e

theorem decay_lt_one {Q : ℝ} (hQ : 0 < Q) : decay Q < 1 := by
  have h := decay_pos hQ.le
  have e := length_decay hQ.le
  by_contra hc
  have h1 : 1 / decay Q ≤ 1 := (div_le_one h).2 (not_lt.1 hc)
  linarith [not_lt.1 hc]

/-- The square of the length in terms of `decay Q`. -/
theorem sq_decay {Q : ℝ} (hQ : 0 ≤ Q) : Q ^ 2 = (1 - decay Q ^ 2) ^ 2 / decay Q ^ 2 := by
  have h := (decay_pos hQ).ne'
  nth_rw 1 [length_decay hQ]
  field_simp

/-- The bubble in terms of `decay Q`. -/
theorem bubble_decay {Q : ℝ} (hQ : 0 < Q) :
    bubble Q = -4 * decay Q ^ 2 * Real.log (decay Q) / (1 - decay Q ^ 4) := by
  have h := decay_pos hQ.le
  have h1 := decay_lt_one hQ
  have e : Q * √(Q ^ 2 + 4) = (1 - decay Q ^ 4) / decay Q ^ 2 := by
    rw [root_decay hQ.le]
    nth_rw 1 [length_decay hQ.le]
    field_simp
    ring
  have h4 : 0 < 1 - decay Q ^ 4 := by nlinarith [pow_lt_one₀ h.le h1 (by norm_num : 4 ≠ 0)]
  rw [bubble, e]
  field_simp

/-! ### The bubble -/

/-- **The bubble in closed form.** -/
theorem bubble_closed {Q : ℝ} (hQ : 0 < Q) :
    ∫ u in (0 : ℝ)..1, 1 / (1 + Q ^ 2 * (u * (1 - u))) = bubble Q := by
  have h := decay_pos hQ.le
  have h1 := decay_lt_one hQ
  rw [bubble_decay hQ, sq_decay hQ.le]
  set v := decay Q
  have h2 : 0 < 1 - v ^ 2 := by nlinarith
  have h3 : 1 - v ^ 4 = (1 - v ^ 2) * (1 + v ^ 2) := by ring
  have hp : ∀ u ∈ uIcc (0 : ℝ) 1, 0 < (1 - v ^ 2) * u + v ^ 2 ∧ 0 < 1 - (1 - v ^ 2) * u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    constructor <;> nlinarith [mul_nonneg h2.le hu.1, mul_nonneg h2.le (sub_nonneg.2 hu.2),
      pow_pos h 2]
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => v ^ 2 / (1 - v ^ 4) *
      (Real.log ((1 - v ^ 2) * u + v ^ 2) - Real.log (1 - (1 - v ^ 2) * u)))
      (1 / (1 + (1 - v ^ 2) ^ 2 / v ^ 2 * (u * (1 - u)))) u := by
    intro u hu
    obtain ⟨p, q⟩ := hp u hu
    have a := (((hasDerivAt_id' u).const_mul (1 - v ^ 2)).add_const (v ^ 2)).log p.ne'
    have b := (((hasDerivAt_id' u).const_mul (1 - v ^ 2)).const_sub 1).log q.ne'
    refine ((a.sub b).const_mul _).congr_deriv ?_
    have e : 1 + (1 - v ^ 2) ^ 2 / v ^ 2 * (u * (1 - u)) =
        ((1 - v ^ 2) * u + v ^ 2) * (1 - (1 - v ^ 2) * u) / v ^ 2 := by
      field_simp
      ring
    have := p.ne'
    have := q.ne'
    rw [e, h3]
    field_simp
    ring
  have hc : ContinuousOn (fun u : ℝ => 1 / (1 + (1 - v ^ 2) ^ 2 / v ^ 2 * (u * (1 - u))))
      (uIcc 0 1) := by
    refine continuousOn_const.div (by fun_prop) fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    have := mul_nonneg hu.1 (sub_nonneg.2 hu.2)
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [mul_one, mul_zero, zero_add, sub_zero, sub_add_cancel, Real.log_one, sub_sub_cancel,
    Real.log_pow]
  push_cast
  ring

/-! ### The vacuum polarization -/

/-- **The vacuum polarization in closed form.** -/
theorem photon_closed {Q : ℝ} (hQ : 0 < Q) : piHatTwo (Q ^ 2) = photonClosed Q := by
  have h := decay_pos hQ.le
  have h1 := decay_lt_one hQ
  have h2 : 0 < 1 - decay Q ^ 2 := by nlinarith
  have h3 : 1 - decay Q ^ 4 = (1 - decay Q ^ 2) * (1 + decay Q ^ 2) := by ring
  have e := QED.Chain.piHat_photonVar (x := 1 - decay Q ^ 2) ⟨h2, by nlinarith [pow_pos h 2]⟩
  rw [photonClosed, bubble_decay hQ, sq_decay hQ.le, h3]
  rw [sub_sub_cancel] at e
  refine Eq.trans e ?_
  rw [QED.Chain.piHatX, sub_sub_cancel, Real.log_pow]
  field_simp
  push_cast
  ring

end QED.FourLoop.SetFourA.Num

end
