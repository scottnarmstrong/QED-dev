/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Jet
public import QED.ThreeLoopD.SetDMastersI5C0

/-!
# Set (d), master `I₅`: the radial integral of `c₂`, given a primitive

By `QED.ThreeLoopD.i5Dsl_remInt1_two` and `QED.ThreeLoopD.i5Dsl_remInt2_two` the pointwise second
coefficients of the integrands of `Rem` are `g(t) = t ((λ²/2 - λβ₁ + β₂) K₀ + (-λ + β₁) K₁ + K₂)`
on `(0, 1)` and `g(t) - a(t)` on `(1, ∞)`, `a(t) = (19λ³/6 - λ² - 2π²λ/3 - 12λ + 2ζ₃ + 24)/t`,
`λ = log t`. The function `A(t) = 19λ⁴/24 - λ³/3 - π²λ²/3 - 6λ² + (2ζ₃ + 24) λ`
(`QED.ThreeLoopD.i5Prim2`) is a primitive of `a` with `A(1) = 0`. So if `g` is real with a
primitive `Φ` continuous on `[0, 1]` and `Φ - A → L` at infinity, then

  `c₂ = (Φ(1) - Φ(0)) + (L - Φ(1)) = L - Φ(0)`

(`QED.ThreeLoopD.i5RemCoeff_two_of_prim`). Integrability of both pieces comes from the bounds
behind `QED.ThreeLoopD.integrableOn_i5Dsl_remInt1`.

## Main results

* `QED.ThreeLoopD.i5RemCoeff_two_of_prim`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace QED.ThreeLoopD

/-- The large-`t` subtraction of the second coefficient. -/
noncomputable def i5Asym2 (t : ℝ) : ℝ :=
  (19 / 6 * Real.log t ^ 3 - Real.log t ^ 2 - 2 / 3 * π ^ 2 * Real.log t - 12 * Real.log t +
    2 * QED.Polylog.zeta3 + 24) / t

/-- Its primitive `A(t) = 19λ⁴/24 - λ³/3 - π²λ²/3 - 6λ² + (2ζ₃ + 24) λ`. -/
noncomputable def i5Prim2 (t : ℝ) : ℝ :=
  19 / 24 * Real.log t ^ 4 - Real.log t ^ 3 / 3 - π ^ 2 / 3 * Real.log t ^ 2 -
    6 * Real.log t ^ 2 + (2 * QED.Polylog.zeta3 + 24) * Real.log t

theorem hasDerivAt_i5Prim2 {t : ℝ} (ht : 0 < t) : HasDerivAt i5Prim2 (i5Asym2 t) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  refine (((((hl.pow 4).const_mul (19 / 24)).sub ((hl.pow 3).div_const 3)).sub
    ((hl.pow 2).const_mul (π ^ 2 / 3))).sub ((hl.pow 2).const_mul 6)).add
    (hl.const_mul (2 * QED.Polylog.zeta3 + 24)) |>.congr_deriv ?_
  unfold i5Asym2
  field_simp
  ring

theorem i5Prim2_one : i5Prim2 1 = 0 := by simp [i5Prim2]

/-- **The second coefficient from a primitive of the integrand.** -/
theorem i5RemCoeff_two_of_prim {g Φ : ℝ → ℝ} {L : ℝ}
    (hg : ∀ t : ℝ, 0 < t →
      (t : ℂ) * (((Real.log t : ℂ) ^ 2 / 2 - (Real.log t : ℂ) * i13Be1r t + i13Be2r t) *
        i5Ker 0 t + (-(Real.log t : ℂ) + i13Be1r t) * i5KerC t 1 + i5KerC t 2) = g t)
    (hΦ : ∀ t > 0, HasDerivAt Φ (g t) t) (hΦc : ContinuousOn Φ (Icc 0 1))
    (hL : Tendsto (fun t => Φ t - i5Prim2 t) atTop (𝓝 L)) :
    i5RemCoeff 2 = ((L - Φ 0 : ℝ) : ℂ) := by
  have e1 : ∀ t ∈ Ioo (0 : ℝ) 1, i13Dsl (i5RemInt1 t) 2 0 = (g t : ℂ) := fun t ht => by
    rw [i5Dsl_remInt1_two ht.1, hg t ht.1]
  have e2 : ∀ t ∈ Ioi (1 : ℝ), i13Dsl (i5RemInt2 t) 2 0 = ((g t - i5Asym2 t : ℝ) : ℂ) :=
    fun t (ht : 1 < t) => by
      rw [i5Dsl_remInt2_two (zero_lt_one.trans ht), hg t (zero_lt_one.trans ht), i5Asym2]
      push_cast
      ring
  have i1 : IntegrableOn g (Ioo (0 : ℝ) 1) :=
    (integrableOn_i5Dsl_remInt1 2).re.congr_fun (fun t ht => by simp [e1 t ht])
      measurableSet_Ioo
  have i2 : IntegrableOn (fun t => g t - i5Asym2 t) (Ioi (1 : ℝ)) :=
    (integrableOn_i5Dsl_remInt2 2).re.congr_fun (fun t ht => by simp [e2 t ht])
      measurableSet_Ioi
  have I1 : ∫ t in Ioo (0 : ℝ) 1, g t = Φ 1 - Φ 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦc
        (fun t ht => hΦ t ht.1)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
          (by rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact i1))]
  have I2 : ∫ t in Ioi (1 : ℝ), (g t - i5Asym2 t) = L - Φ 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t => Φ t - i5Prim2 t)
      ((hΦ 1 one_pos).sub (hasDerivAt_i5Prim2 one_pos)).continuousAt.continuousWithinAt
      (fun t ht => (hΦ t (zero_lt_one.trans ht)).sub
        (hasDerivAt_i5Prim2 (zero_lt_one.trans ht))) i2 hL, i5Prim2_one, sub_zero]
  unfold i5RemCoeff
  rw [setIntegral_congr_fun measurableSet_Ioo e1, setIntegral_congr_fun measurableSet_Ioi e2,
    integral_complex_ofReal, integral_complex_ofReal, I1, I2]
  push_cast
  ring

end QED.ThreeLoopD
