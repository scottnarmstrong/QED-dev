/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The integral of a product of two approximated functions

Two functions and their approximations are bounded by powers of `b / t` on `(0, b]`. If the sum of
the exponents is below one, all products are integrable, and the error of the integral is explicit.
-/

@[expose] public section

open Real Set MeasureTheory
namespace QED.Quadrature.LinearSystem

/-- The weight `(b / t) ^ r` on `(0, b]`. -/
theorem weight_integral {b r : ℝ} (hb : 0 < b) (hr : r < 1) :
    IntegrableOn (fun t : ℝ => (b / t) ^ r) (Ioc 0 b) ∧
      ∫ t in Ioc 0 b, (b / t) ^ r = b / (1 - r) := by
  have h₀ : ∀ t ∈ Ioc 0 b, b ^ r * t ^ (-r) = (b / t) ^ r := fun t ht => by
    rw [div_rpow hb.le ht.1.le, rpow_neg ht.1.le, div_eq_mul_inv]
  have h₁ : IntegrableOn (fun t : ℝ => t ^ (-r)) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine ⟨IntegrableOn.congr_fun (h₁.const_mul (b ^ r)) h₀ measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc h₀, integral_const_mul,
    ← intervalIntegral.integral_of_le hb.le, integral_rpow (.inl (by linarith)),
    zero_rpow (by linarith), sub_zero, mul_div_assoc', ← rpow_add hb]
  rw [show r + (-r + 1) = 1 by ring, rpow_one, show -r + 1 = 1 - r by ring]

variable {X Y P Q : ℝ → ℝ} {b h h' e e' p q : ℝ}

/-- The error of the integral of a product, with one exponent for each factor. -/
theorem integral_mul_sub_le' (hb : 0 < b) (hh : h + h' < 1)
    (mX : AEStronglyMeasurable X (volume.restrict (Ioc 0 b)))
    (mY : AEStronglyMeasurable Y (volume.restrict (Ioc 0 b)))
    (mP : AEStronglyMeasurable P (volume.restrict (Ioc 0 b)))
    (mQ : AEStronglyMeasurable Q (volume.restrict (Ioc 0 b)))
    (hX : ∀ t ∈ Ioc 0 b, |X t - P t| ≤ e * (b / t) ^ h)
    (hY : ∀ t ∈ Ioc 0 b, |Y t - Q t| ≤ e' * (b / t) ^ h')
    (hP : ∀ t ∈ Ioc 0 b, |P t| ≤ p * (b / t) ^ h)
    (hQ : ∀ t ∈ Ioc 0 b, |Q t| ≤ q * (b / t) ^ h') :
    IntegrableOn (fun t => X t * Y t) (Ioc 0 b) ∧ IntegrableOn (fun t => P t * Q t) (Ioc 0 b) ∧
      |(∫ t in Ioc 0 b, X t * Y t) - ∫ t in Ioc 0 b, P t * Q t| ≤
        (e * q + p * e' + e * e') * (b / (1 - (h + h'))) := by
  obtain ⟨hi, hv⟩ := weight_integral hb hh
  have hpw : ∀ t ∈ Ioc 0 b, 0 < (b / t) ^ h ∧ 0 < (b / t) ^ h' ∧
      (b / t) ^ (h + h') = (b / t) ^ h * (b / t) ^ h' := fun t ht =>
    have hq : 0 < b / t := div_pos hb ht.1
    ⟨rpow_pos_of_pos hq _, rpow_pos_of_pos hq _, rpow_add hq _ _⟩
  have bPQ : ∀ t ∈ Ioc 0 b, ‖P t * Q t‖ ≤ p * q * (b / t) ^ (h + h') := fun t ht => by
    obtain ⟨h₁, h₂, h₃⟩ := hpw t ht
    rw [norm_eq_abs, abs_mul, h₃]
    refine (mul_le_mul (hP t ht) (hQ t ht) (abs_nonneg _) ((abs_nonneg _).trans (hP t ht))).trans
      (le_of_eq (by ring))
  have bD : ∀ t ∈ Ioc 0 b, ‖X t * Y t - P t * Q t‖ ≤
      (e * q + p * e' + e * e') * (b / t) ^ (h + h') := fun t ht => by
    obtain ⟨h₁, h₂, h₃⟩ := hpw t ht
    have a₁ := mul_le_mul (hX t ht) (hQ t ht) (abs_nonneg _) ((abs_nonneg _).trans (hX t ht))
    have a₂ := mul_le_mul (hP t ht) (hY t ht) (abs_nonneg _) ((abs_nonneg _).trans (hP t ht))
    have a₃ := mul_le_mul (hX t ht) (hY t ht) (abs_nonneg _) ((abs_nonneg _).trans (hX t ht))
    rw [← abs_mul] at a₁ a₂ a₃
    have e₁ : X t * Y t - P t * Q t =
        (X t - P t) * Q t + P t * (Y t - Q t) + (X t - P t) * (Y t - Q t) := by ring
    rw [norm_eq_abs, e₁, h₃]
    refine (abs_add_three _ _ _).trans ((add_le_add_three a₁ a₂ a₃).trans (le_of_eq (by ring)))
  have iPQ : IntegrableOn (fun t => P t * Q t) (Ioc 0 b) :=
    (hi.const_mul (p * q)).mono' (mP.mul mQ) (ae_restrict_of_forall_mem measurableSet_Ioc bPQ)
  have iD : IntegrableOn (fun t => X t * Y t - P t * Q t) (Ioc 0 b) :=
    (hi.const_mul (e * q + p * e' + e * e')).mono' ((mX.mul mY).sub (mP.mul mQ))
      (ae_restrict_of_forall_mem measurableSet_Ioc bD)
  have iXY : IntegrableOn (fun t => X t * Y t) (Ioc 0 b) := by
    refine (iD.add iPQ).congr (ae_of_all _ fun t => ?_)
    simp
  refine ⟨iXY, iPQ, ?_⟩
  rw [← integral_sub iXY iPQ, ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (e * q + p * e' + e * e'))
    (ae_restrict_of_forall_mem measurableSet_Ioc bD)).trans (le_of_eq ?_)
  rw [integral_const_mul, hv]

/-- **The integral of a product.** Both factors carry the same weight `(b / t) ^ h`. -/
theorem integral_mul_sub_le (hb : 0 < b) (hh : 2 * h < 1)
    (mX : AEStronglyMeasurable X (volume.restrict (Ioc 0 b)))
    (mY : AEStronglyMeasurable Y (volume.restrict (Ioc 0 b)))
    (mP : AEStronglyMeasurable P (volume.restrict (Ioc 0 b)))
    (mQ : AEStronglyMeasurable Q (volume.restrict (Ioc 0 b)))
    (hX : ∀ t ∈ Ioc 0 b, |X t - P t| ≤ e * (b / t) ^ h)
    (hY : ∀ t ∈ Ioc 0 b, |Y t - Q t| ≤ e' * (b / t) ^ h)
    (hP : ∀ t ∈ Ioc 0 b, |P t| ≤ p * (b / t) ^ h)
    (hQ : ∀ t ∈ Ioc 0 b, |Q t| ≤ q * (b / t) ^ h) :
    IntegrableOn (fun t => X t * Y t) (Ioc 0 b) ∧ IntegrableOn (fun t => P t * Q t) (Ioc 0 b) ∧
      |(∫ t in Ioc 0 b, X t * Y t) - ∫ t in Ioc 0 b, P t * Q t| ≤
        (e * q + p * e' + e * e') * (b / (1 - 2 * h)) := by
  have := integral_mul_sub_le' hb (h := h) (h' := h) (by linarith) mX mY mP mQ hX hY hP hQ
  rwa [← two_mul] at this
end QED.Quadrature.LinearSystem
end
