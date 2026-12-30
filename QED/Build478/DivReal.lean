/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.Build478.Division
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Defect in the original variable of a divided ordinary leg

Only the contracted equation at the point of differentiation is needed. The row itself
uses polynomials, including at a zero of the chart divisor.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB.Ratio

open Polynomial Finset QED.FourLoop.Passage.Leg

noncomputable section

open Classical in
/-- Choose the polynomial quotient, or zero when there is no such quotient. -/
def quotient (f p : ℤ[X]) : ℤ[X] :=
  if h : ∃ Z, p = Z * f then h.choose else 0

/-- Exact divisibility identifies the chosen polynomial. -/
theorem quotient_eq {f p Z : ℤ[X]} (hf : f ≠ 0) (h : p = Z * f) : quotient f p = Z := by
  unfold quotient
  rw [dite_eq_left (show ∃ Z, p = Z * f from ⟨Z, h⟩)]
  exact mul_right_cancel₀ hf ((Exists.choose_spec (show ∃ Z, p = Z * f from ⟨Z, h⟩)).symm.trans h)

/-- The tested identity and bound at a real point, with the chosen quotient. -/
theorem point {s : Spec} {f p m : ℤ[X]} {x : ℝ} (hf : f ≠ 0)
    (h : Good s f p m) (hx : |x| ≤ 1) :
    aeval x p = aeval x (quotient f p) * aeval x f ∧
    ∃ d : ℝ, |d| ≤ s.n * 2 ^ s.e ∧
      s.Q * aeval x (derivative (quotient f p)) * aeval x f + s.R * aeval x m =
        d * aeval x f := by
  obtain ⟨Z, g, he, _, hg, hid⟩ := h
  rw [quotient_eq hf he]
  refine ⟨by rw [he, map_mul], aeval x g, ?_, ?_⟩
  · have h0 (k : ℕ) (hk : k < 0 ∨ 0 + s.n ≤ k) : g.coeff k = 0 := hg.2 k (by omega)
    simpa using abs_aeval_le (B := 2 ^ s.e) (fun k => by exact_mod_cast hg.1 k) h0 hx
  · have he' := congrArg (aeval x) hid
    simpa only [map_add, map_mul, eq_intCast, map_intCast, Int.cast_natCast,
      map_natCast] using he'

variable {ι : Type*} [Fintype ι]

/-- The contracted differential equation, with the undivided leading products. -/
def Contract (p m : ι → ℤ[X]) (x : ℝ) (G G' : ι → ℝ) : Prop :=
  ∑ i, aeval x (p i) * G' i = ∑ i, aeval x (m i) * G i

/-- Inner product of the polynomial quotients with the solution, divided by a constant scale. -/
def product (f : ℤ[X]) (p : ι → ℤ[X]) (z : ℝ → ℝ) (G : ℝ → ι → ℝ)
    (scale : ℝ) (t : ℝ) : ℝ :=
  (∑ i, aeval (z t) (quotient f (p i)) * G t i) / scale

/-- The real derivative bound away from zeros of the divisor. No inverse of a lead occurs. -/
theorem derivative_bound {s : Spec} {f : ℤ[X]} {p m : ι → ℤ[X]} {z : ℝ → ℝ} {t : ℝ}
    {G : ℝ → ι → ℝ} {G' A : ι → ℝ} {scale : ℝ} (hf : f ≠ 0) (hR : 0 < (s.R : ℝ))
    (hs : 0 < scale) (h : ∀ i, Good s f (p i) (m i))
    (hz : HasDerivAt z (s.Q / (s.R : ℝ)) t) (hx : |z t| ≤ 1)
    (hn : aeval (z t) f ≠ 0) (hG : HasDerivAt G G' t)
    (ha : Contract p m (z t) (G t) G') (hA : ∀ i, |G t i| ≤ A i) :
    ∃ d, HasDerivAt (product f p z G scale) d t ∧
      |d| ≤ (∑ i, s.n * (2 : ℝ) ^ s.e * A i) / (s.R * scale) := by
  have hp := fun i => point hf (h i) hx
  choose d hd he using fun i => (hp i).2
  refine ⟨(∑ i, d i * G t i) / s.R / scale, ?_, ?_⟩
  · refine HasDerivAt.div_const (HasDerivAt.congr_deriv
      (HasDerivAt.fun_sum (u := univ) fun i _ =>
        ((((quotient f (p i)).hasDerivAt_aeval (z t)).comp t hz).mul
          (hasDerivAt_pi.1 hG i))) ?_) scale
    apply mul_right_cancel₀ hn
    apply mul_right_cancel₀ hR.ne'
    simp only [Function.comp_apply]
    rw [mul_right_comm ((∑ i, d i * G t i) / s.R) (aeval _ f) (s.R : ℝ),
      div_mul_cancel₀ _ hR.ne',
      sum_mul, sum_mul, sum_mul]
    unfold Contract at ha
    have step (i : ι) :
        (aeval (z t) (derivative (quotient f (p i))) * (s.Q / (s.R : ℝ)) * G t i +
          aeval (z t) (quotient f (p i)) * G' i) * aeval (z t) f * s.R =
        d i * G t i * aeval (z t) f +
          s.R * (aeval (z t) (p i) * G' i - aeval (z t) (m i) * G t i) := by
      rw [(hp i).1]
      field_simp
      linear_combination G t i * he i
    simp_rw [step]
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ha, sub_self, mul_zero, add_zero]
  · rw [div_div, abs_div, abs_of_pos (mul_pos hR hs)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hR hs).le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hd i) (hA i) (abs_nonneg _) (by positivity)

end

end QED.FourLoop.GroupV.LegsB.Ratio
