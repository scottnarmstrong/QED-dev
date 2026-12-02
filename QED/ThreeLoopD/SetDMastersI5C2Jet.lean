/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C1Jet
public import QED.ThreeLoopD.SetDMastersI13R2F

/-!
# Set (d), master `I₅`: the second Taylor coefficients of the integrands of `Rem`

With `Kₖ(t)` the Taylor coefficients of the kernel in `ε` (`QED.ThreeLoopD.i5KerC`), `λ = log t`
and `β₁, β₂` the bubble coefficients, the Cauchy product of the jets of `t ^ (1 - ε)`, a bubble
factor with coefficients `b₀ = 1, b₁, b₂` and `K_ε(t)` gives

  `D² (t ^ (1 - ε) b_ε K_ε)(t) = t ((λ²/2 - λ b₁ + b₂) K₀ + (-λ + b₁) K₁ + K₂)`

(`QED.ThreeLoopD.i5Dsl_two_of_jet`, for any bubble factor with a jet; for the equal-mass bubble
`QED.ThreeLoopD.i5Dsl_remInt1_two`). The subtraction `α₀ dslope N 0` has, with
`G = 1 - ζ₂ ε² - 2 ζ₃ ε³ + …`,

  `D² (α₀ dslope N 0)(t) = (19λ³/6 - λ² - 2π²λ/3 - 12λ + 2ζ₃ + 24) / t`
  (`QED.ThreeLoopD.i5Dsl_asymH_two`).

## Main results

* `QED.ThreeLoopD.i5Dsl_two_of_jet`, `QED.ThreeLoopD.i5Dsl_remInt1_two`.
* `QED.ThreeLoopD.i5Dsl_asymH_two`, `QED.ThreeLoopD.i5Dsl_remInt2_two`.
-/

@[expose] public section

open MeasureTheory Set Complex Metric

namespace QED.ThreeLoopD

/-- **The second coefficient for a general bubble factor**: if `ε ↦ B ε` has the jet `b` with
`b 0 = 1`, then `D² (t ^ (1 - ε) B(ε) K_ε(t)) = t ((λ²/2 - λ b₁ + b₂) K₀ + (-λ + b₁) K₁ + K₂)`. -/
theorem i5Dsl_two_of_jet {t : ℝ} (ht : 0 < t) {B : ℂ → ℂ} {b : ℕ → ℂ} (hB : I13Jet B b)
    (hb0 : b 0 = 1) :
    i13Dsl (fun ε => (t : ℂ) ^ (1 - ε) * B ε * i5Ker ε t) 2 0 =
      t * (((Real.log t : ℂ) ^ 2 / 2 - (Real.log t : ℂ) * b 1 + b 2) * i5Ker 0 t +
        (-(Real.log t : ℂ) + b 1) * i5KerC t 1 + i5KerC t 2) := by
  have J := ((i13Jet_tpow ht (fun ε => 1 - ε) 1 (-1) fun ε => by ring).mul' hB).mul'
    (i13Jet_i5Ker ht)
  rw [i5Jet_dsl J 2]
  simp only [i13Cauchy, i13TpC, Finset.sum_range_succ, Finset.sum_range_zero, cpow_one, hb0]
  norm_num [Nat.factorial, i5KerC_zero]
  ring

/-- **The second coefficient on `(0, 1)`**: `t ((λ²/2 - λβ₁ + β₂) K₀ + (-λ + β₁) K₁ + K₂)`. -/
theorem i5Dsl_remInt1_two {t : ℝ} (ht : 0 < t) :
    i13Dsl (i5RemInt1 t) 2 0 =
      t * (((Real.log t : ℂ) ^ 2 / 2 - (Real.log t : ℂ) * i13Be1r t + i13Be2r t) * i5Ker 0 t +
        (-(Real.log t : ℂ) + i13Be1r t) * i5KerC t 1 + i5KerC t 2) := by
  have e : i5RemInt1 t = fun ε => (t : ℂ) ^ (1 - ε) * i13Bub ε t * i5Ker ε t := rfl
  rw [e, i5Dsl_two_of_jet ht (i13Jet_bub ht.le) (i13BubC_zero t), i13BubC_one ht,
    i13BubC_two ht]

/-- **The second coefficient of the subtraction**:
`(19λ³/6 - λ² - 2π²λ/3 - 12λ + 2ζ₃ + 24) / t`. -/
theorem i5Dsl_asymH_two {t : ℝ} (ht : 0 < t) :
    i13Dsl (fun ε => i5AsymH ε t) 2 0 =
      (19 / 6 * (Real.log t : ℂ) ^ 3 - (Real.log t : ℂ) ^ 2 -
        2 / 3 * (Real.pi : ℂ) ^ 2 * (Real.log t : ℂ) - 12 * (Real.log t : ℂ) +
        2 * (QED.Polylog.zeta3 : ℂ) + 24) / t := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have g2 : i13GC 2 = -1 / 6 * (Real.pi : ℂ) ^ 2 := i13GC_eq 2 (by norm_num)
  have g3 : i13GC 3 = -2 * (QED.Polylog.zeta3 : ℂ) := i13GC_eq 3 (by norm_num)
  rw [i5Jet_dsl (i13Jet_i5AsymH ht) 2]
  simp only [i5NC, i13A0C, i13Cauchy, i13TpC, Finset.sum_range_succ, Finset.sum_range_zero,
    cpow_neg_one]
  norm_num [Nat.factorial, i13GC_zero, i13GC_one, g2, g3]
  field_simp
  ring

/-- **The second coefficient on `(1, ∞)`**. -/
theorem i5Dsl_remInt2_two {t : ℝ} (ht : 0 < t) :
    i13Dsl (i5RemInt2 t) 2 0 =
      t * (((Real.log t : ℂ) ^ 2 / 2 - (Real.log t : ℂ) * i13Be1r t + i13Be2r t) * i5Ker 0 t +
        (-(Real.log t : ℂ) + i13Be1r t) * i5KerC t 1 + i5KerC t 2) -
      (19 / 6 * (Real.log t : ℂ) ^ 3 - (Real.log t : ℂ) ^ 2 -
        2 / 3 * (Real.pi : ℂ) ^ 2 * (Real.log t : ℂ) - 12 * (Real.log t : ℂ) +
        2 * (QED.Polylog.zeta3 : ℂ) + 24) / t := by
  have J : I13Jet (i5RemInt2 t) fun k =>
      i5R1C t k - i13Cauchy i13A0C (fun k => i5NC t (k + 1)) k :=
    ((i13Jet_i5RemInt1 ht).sub (i13Jet_i5AsymH ht)).congr (funext fun _ => rfl)
  rw [i5Jet_dsl J 2, ← i5Jet_dsl (i13Jet_i5RemInt1 ht) 2, ← i5Jet_dsl (i13Jet_i5AsymH ht) 2,
    i5Dsl_remInt1_two ht, i5Dsl_asymH_two ht]

end QED.ThreeLoopD
