/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRayWord
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Set (e), master I₄: rational arguments in the final chart

A rational argument has four possible irreducible factors. Their powers
give its logarithmic derivative, and the factor at zero gives its order
at the tangential base point.
-/

@[expose] public section

open Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- Rational monomials in the four factors of the ray alphabet. -/
structure I4RayMonomial where
  coefficient : ℝ
  order : ℤ
  oneOrder : ℤ
  negOneOrder : ℤ
  quadraticOrder : ℤ

/-- The factor left after taking out the power of the unit coordinate. -/
noncomputable def I4RayMonomial.unit (m : I4RayMonomial) (x : ℝ) : ℝ :=
  m.coefficient * (1 - x) ^ m.oneOrder * (1 + x) ^ m.negOneOrder *
    (1 + x + x ^ 2) ^ m.quadraticOrder

/-- The value of a rational monomial in the unit coordinate. -/
noncomputable def I4RayMonomial.value (m : I4RayMonomial) (x : ℝ) : ℝ :=
  x ^ m.order * m.unit x

/-- The logarithmic derivative of a rational monomial. -/
noncomputable def I4RayMonomial.logDeriv (m : I4RayMonomial) (x : ℝ) : ℝ :=
  (m.order : ℝ) * Letter.zero.kernel x - (m.oneOrder : ℝ) * Letter.one.kernel x +
    (m.negOneOrder : ℝ) * Letter.negOne.kernel x +
      (m.quadraticOrder : ℝ) * I4RayLetter.quadratic.kernel x

@[simp] theorem i4_ray_monomial_unit_zero (m : I4RayMonomial) :
    m.unit 0 = m.coefficient := by simp [I4RayMonomial.unit]

theorem i4_ray_monomial_unit_diff (m : I4RayMonomial) :
    DifferentiableAt ℝ m.unit 0 := by
  have ha : DifferentiableAt ℝ (fun x : ℝ => 1 - x) 0 := by fun_prop
  have hb : DifferentiableAt ℝ (fun x : ℝ => 1 + x) 0 := by fun_prop
  have hq : DifferentiableAt ℝ (fun x : ℝ => 1 + x + x ^ 2) 0 := by fun_prop
  exact (((ha.zpow (m := m.oneOrder) (Or.inl (by norm_num))).const_mul m.coefficient).mul
    (hb.zpow (Or.inl (by norm_num)))).mul (hq.zpow (Or.inl (by norm_num)))

theorem i4_ray_monomial_value_diff (m : I4RayMonomial) (hn : 0 ≤ m.order) :
    DifferentiableAt ℝ m.value 0 :=
  (differentiableAt_zpow.mpr (Or.inr hn)).mul (i4_ray_monomial_unit_diff m)

theorem i4_ray_monomial_unit_nonzero (m : I4RayMonomial) (hc : m.coefficient ≠ 0) {x : ℝ}
    (hx : x ∈ Ioo 0 1) : m.unit x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero hc (zpow_ne_zero _ (sub_pos.mpr hx.2).ne'))
    (zpow_ne_zero _ (add_pos zero_lt_one hx.1).ne'))
    (zpow_ne_zero _ (i4_ray_letter_factor_pos .quadratic hx).ne')

theorem i4_ray_monomial_nonzero (m : I4RayMonomial) (hc : m.coefficient ≠ 0) {x : ℝ}
    (hx : x ∈ Ioo 0 1) : m.value x ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ hx.1.ne') (i4_ray_monomial_unit_nonzero m hc hx)

private theorem i4_ray_factor_pow_deriv (a : I4RayLetter) (n : ℤ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun t => a.factor t ^ n)
      (a.factor x ^ n * ((n : ℝ) * a.sign * a.kernel x)) x := by
  have hf : DifferentiableAt ℝ a.factor x := by
    cases a with
    | harmonic a => cases a <;> unfold I4RayLetter.factor <;> fun_prop
    | quadratic => unfold I4RayLetter.factor; fun_prop
  have hp := (i4_ray_letter_factor_pos a hx).ne'
  have hl := (hf.hasDerivAt.log hp).unique (i4_hasDerivAt_ray_log_factor a hx)
  have he : deriv a.factor x = a.factor x * (a.sign * a.kernel x) := by
    exact (div_eq_iff hp).mp hl |>.trans (mul_comm _ _)
  have hd := (hasDerivAt_zpow n (a.factor x) (Or.inl hp)).comp x hf.hasDerivAt
  refine hd.congr_deriv ?_
  have hn : a.factor x ^ (n - 1) * a.factor x = a.factor x ^ n := by
    calc
      _ = a.factor x ^ (n - 1) * a.factor x ^ (1 : ℤ) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ hp, sub_add_cancel]
  rw [he, ← mul_assoc, mul_assoc (n : ℝ), hn]
  ring

theorem i4_ray_monomial_hasDerivAt (m : I4RayMonomial) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt m.value (m.value x * m.logDeriv x) x := by
  have h0 := i4_ray_factor_pow_deriv (.harmonic .zero) m.order hx
  have h1 := i4_ray_factor_pow_deriv (.harmonic .one) m.oneOrder hx
  have hN := i4_ray_factor_pow_deriv (.harmonic .negOne) m.negOneOrder hx
  have hQ := i4_ray_factor_pow_deriv .quadratic m.quadraticOrder hx
  refine (h0.mul (((h1.const_mul m.coefficient).mul hN).mul hQ)).congr_deriv ?_
  dsimp only [I4RayMonomial.value, I4RayMonomial.unit, I4RayMonomial.logDeriv,
    I4RayLetter.factor, I4RayLetter.sign, I4RayLetter.kernel, Pi.mul_apply]
  ring

theorem i4_ray_monomial_log (m : I4RayMonomial) (hc : m.coefficient ≠ 0) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    log (m.value x) = log m.coefficient + (m.order : ℝ) * log x +
      (m.oneOrder : ℝ) * log (1 - x) + (m.negOneOrder : ℝ) * log (1 + x) +
        (m.quadraticOrder : ℝ) * log (1 + x + x ^ 2) := by
  have h1 := zpow_ne_zero m.oneOrder (sub_pos.mpr hx.2).ne'
  have hN := zpow_ne_zero m.negOneOrder (add_pos zero_lt_one hx.1).ne'
  have hQ : (1 + x + x ^ 2) ^ m.quadraticOrder ≠ 0 :=
    zpow_ne_zero m.quadraticOrder (i4_ray_letter_factor_pos .quadratic hx).ne'
  rw [I4RayMonomial.value, log_mul (zpow_ne_zero _ hx.1.ne')
    (i4_ray_monomial_unit_nonzero m hc hx), I4RayMonomial.unit,
    log_mul (mul_ne_zero (mul_ne_zero hc h1) hN) hQ,
    log_mul (mul_ne_zero hc h1) hN, log_mul hc h1]
  simp only [log_zpow]
  ring

theorem i4_ray_monomial_log_expansion (m : I4RayMonomial) (hc : m.coefficient ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => log (m.value x))
      (C (log m.coefficient) + C (m.order : ℝ) * X) := by
  have hu := i4_outer_log_expansion_of_differentiable
    ((i4_ray_monomial_unit_diff m).log ((i4_ray_monomial_unit_zero m).symm ▸ hc))
  rw [i4_ray_monomial_unit_zero] at hu
  have hx := i4_outer_log_expansion_mul_const (i4_outer_log_expansion_log (𝓝[>] 0))
    (m.order : ℝ)
  refine i4_outer_log_expansion_congr
    (i4_outer_log_expansion_add hu hx) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [I4RayMonomial.value, log_mul (zpow_ne_zero _ hx.1.ne')
    (i4_ray_monomial_unit_nonzero m hc hx), log_zpow, add_comm]

end QED.ThreeLoopE

end
