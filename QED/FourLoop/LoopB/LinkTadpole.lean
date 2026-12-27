/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.OneLoopBridgeNum
public import QED.DimReg.OneLoopBridgeWick
public import QED.FourLoop.LoopB.LinkArrange
public import QED.FourLoop.LoopB.LinkLimit
public import QED.FourLoop.LoopB.LinkTerms

/-!
# Group IV(b): the tadpole of the mass insertion, and the integrability of the arrangements

* `integral_tadpole`, `integrable_tadpole`: the integral over the line with the power `3`, on which
  the products with a mass insertion do not depend otherwise;
* `integrand_eq`: the integrand is the sum of the three arrangements and of `massArm`;
* `integrable_armSum`, `integrable_massArm`: both are integrable over the sixteen dimensions.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.FormalTrace QED.TotalProof.Lbl
open QED.FourLoop.LoopB.Labels hiding Place momAt

namespace QED.FourLoop.LoopB.Link

/-! ### The tadpole -/

/-- **The tadpole** with the power `3` in four dimensions. -/
theorem integral_tadpole : ∫ l : E4, ((((sqE l + 1 : ℝ) : ℂ) ^ 3)⁻¹) = (Real.pi : ℂ) ^ 2 / 2 := by
  have h := OneLoopBridgeNum.integral_radial_power (D := 4) (by norm_num) 0
    (Δ := 1) one_pos (n := 3) (by norm_num)
  have e : tadpole 1 3 (((4 : ℕ) : ℂ) + 2 * ((0 : ℕ) : ℂ)) = 1 / 2 := by
    have h1 := OneLoopBridge.tadpole_three_four (Δ := 1) one_pos
    norm_num at h1 ⊢
    exact h1
  have h2 : Complex.Gamma (((4 : ℕ) : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have h3 : (Real.pi : ℂ) ^ (((4 : ℕ) : ℂ) / 2) = (Real.pi : ℂ) ^ 2 := by
    rw [show ((4 : ℕ) : ℂ) / 2 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  rw [e, h3, Nat.cast_zero, add_zero, div_self h2] at h
  refine Eq.trans (integral_congr_ae (.of_forall fun l => ?_)) (h.trans (by ring))
  simp only [pow_zero, one_mul, sqE]
  rw [Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

theorem integrable_tadpole : Integrable fun l : E4 => ((((sqE l + 1 : ℝ) : ℂ) ^ 3)⁻¹) := by
  by_contra h
  have h1 := integral_tadpole
  rw [integral_undef h] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact (div_ne_zero (pow_ne_zero 2 h2) two_ne_zero) h1.symm

/-! ### The arrangements and the mass insertion -/

variable {M : ℝ}

/-- **The integrand** as the sum of the arrangements and the mass insertion. -/
theorem integrand_eq (M : ℝ) (G : Fin 5 → Fin 5 → ℂ) :
    integrand 4 M G = factor * (∑ E, armSum E M G + massCoef 4 M * massArm M G) := rfl

/-- The coefficient of the mass insertion in four dimensions. -/
theorem massCoef_four (M : ℝ) : massCoef 4 M = 5 * M ^ 3 := by
  rw [massCoef]
  ring

/-- **The products of one arrangement are integrable.** -/
theorem integrable_armSum (hM : 1 / 2 < M) (E : Fin 3) :
    Integrable fun k : Fin 4 → E4 => armSum E M (gramAt 0 2 (k, 0)) :=
  integrable_finsetSum _ fun w _ => integrable_finsetSum _ fun p hp =>
    (integral_sum_list (subWords E w p) fun _ ht =>
      (integrable_four hM (isTerm_sub hp ht)).const_mul _).1

/-- **The products with a mass insertion are integrable.** -/
theorem integrable_massArm (hM : 1 / 2 < M) :
    Integrable fun k : Fin 4 → E4 => massArm M (gramAt 0 2 (k, 0)) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ hp =>
    (integrable_four hM (isTerm_mass hp)).const_mul _

/-- The integral of the integrand, one arrangement after the other. -/
theorem integral_integrand (hM : 1 / 2 < M) :
    ∫ k : Fin 4 → E4, integrand 4 M (gramAt 0 2 (k, 0)) =
      factor * (∑ E, (∫ k : Fin 4 → E4, armSum E M (gramAt 0 2 (k, 0))) +
        massCoef 4 M * ∫ k : Fin 4 → E4, massArm M (gramAt 0 2 (k, 0))) := by
  simp only [integrand_eq]
  rw [integral_const_mul, integral_add (integrable_finsetSum _ fun E _ => integrable_armSum hM E)
    ((integrable_massArm hM).const_mul _), integral_const_mul,
    integral_finsetSum _ fun E _ => integrable_armSum hM E]

end QED.FourLoop.LoopB.Link

end
