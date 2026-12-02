/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKCanonical
public import QED.ThreeLoopD.SetDMastersI12RHighSBadElementaryGamma
import QED.ThreeLoopD.SetDMastersI12RHighSBadKReduce
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Set (d), master I₁₂: normalized scale fibre

The central-moment expression is rewritten in terms of the two HPL
components. The two remaining scalar beta factors are in Gamma form
at arguments regular at zero regulator.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

private theorem i12HSBadK_gamma_half : Gamma (1 / 2) = ↑(√Real.pi) := by
  rw [Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
  push_cast
  ring_nf

theorem i12HSBadKBaseNormalized_eq {ε : ℂ} (h0 : 0 < ε.re) :
    i12HSBadKBaseNormalized ε = (2 : ℂ) ^ (4 * ε) / 4 * i12HSBadGammaBB ε := by
  have h := Gamma_mul_Gamma_add_half (1 / 2 + 2 * ε)
  rw [show (1 / 2 : ℂ) + 2 * ε + 1 / 2 = 1 + 2 * ε by ring,
    show (2 : ℂ) * (1 / 2 + 2 * ε) = 1 + 4 * ε by ring,
    show (1 : ℂ) - (1 + 4 * ε) = -(4 * ε) by ring, cpow_neg,
    ← i12HSBadK_gamma_half] at h
  have hA := Gamma_ne_zero_of_re_pos (s := 1 / 2 + 2 * ε) (by simp; linarith)
  have hB := Gamma_ne_zero_of_re_pos (s := 1 + 4 * ε) (by simp; linarith)
  have hC : (2 : ℂ) ^ (4 * ε) ≠ 0 := by
    rw [cpow_def_of_ne_zero two_ne_zero]
    exact exp_ne_zero _
  unfold i12HSBadKBaseNormalized i12HSBadGammaBB
  apply (div_eq_iff (mul_ne_zero (by norm_num) hA)).2
  rw [div_mul_eq_mul_div]
  generalize Gamma (1 + 4 * ε) = G at hB h ⊢
  generalize Gamma (1 / 2 + 2 * ε) = B at hA h ⊢
  generalize (2 : ℂ) ^ (4 * ε) = c at hC h ⊢
  field_simp [hC] at h
  field_simp [hB]
  linear_combination -Gamma (1 + 2 * ε) * h

/-- Scalar factor from the noncentral term of the scale fibre. -/
@[expose] noncomputable def i12HSBadKScalar (ε : ℂ) : ℂ :=
  (2 : ℂ) ^ (-2 * ε) * Gamma (1 - ε) ^ 2 / ((1 - 2 * ε) * Gamma (1 - 2 * ε))

theorem i12HSBadKWeight_neg_integral {ε : ℂ} (hε : ε.re < 1 / 2) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight (-ε) σ) = i12HSBadKScalar ε := by
  have ha : 0 < (1 - 2 * ε).re := by simp; linarith
  have hb : 0 < (3 / 2 - ε).re := by simp; linarith
  have hB := Gamma_ne_zero_of_re_pos hb
  have hn : 1 - 2 * ε ≠ 0 := fun h => by rw [h, zero_re] at ha; exact (lt_irrefl _ ha)
  have hA := Gamma_ne_zero_of_re_pos ha
  have h := Gamma_mul_Gamma_add_half (1 - ε)
  rw [show (1 : ℂ) - ε + 1 / 2 = 3 / 2 - ε by ring,
    show (2 : ℂ) * (1 - ε) = (1 - 2 * ε) + 1 by ring,
    Gamma_add_one _ hn, show (1 : ℂ) - ((1 - 2 * ε) + 1) = 2 * ε - 1 by ring,
    cpow_sub _ _ two_ne_zero, cpow_one, ← i12HSBadK_gamma_half] at h
  unfold i12HSBadKScalar
  rw [integral_i12HSBadKWeight (by simp; linarith), i12HSBeta,
    show -ε + 1 = 1 - ε by ring, show (1 / 2 : ℂ) + (1 - ε) = 3 / 2 - ε by ring]
  have hC : (2 : ℂ) ^ (2 * ε) ≠ 0 := by
    rw [cpow_def_of_ne_zero two_ne_zero]
    exact exp_ne_zero _
  rw [show -2 * ε = -(2 * ε) by ring, cpow_neg]
  generalize (3 / 2 - ε : ℂ) = t at *
  generalize Gamma (1 - 2 * ε) = G at hA h ⊢
  generalize (2 : ℂ) ^ (2 * ε) = c at hC h ⊢
  field_simp [hC] at h
  field_simp [hn, hA, hB, hC]
  linear_combination -Gamma (1 - ε) * h

/-- Quadratic moment expression viewed as linear in the two canonical components. -/
@[expose] noncomputable def i12HSBadKBracket (ε : ℂ) (x : ℝ) (F S : ℂ) : ℂ :=
  let q := (i12HSBadKUnit x : ℂ)
  let k := (x : ℂ) ^ 2
  let a := -3 * ε
  let b := 2 * ε - 1
  let d := F - q ^ a
  let v := ε * (x : ℂ) * (S + 6 * (x : ℂ) * F) / q
  q ^ 2 * ((2 * b + 1) * d + v) / (2 * b) + 2 * q * k * d -
    a * k * q * q ^ a + k * (q * v - 2 * ε * k * F) / (1 - 2 * ε)

theorem i12HSBadKBracket_zero (x : ℝ) :
    i12HSBadKBracket 0 x 1 0 = 0 := by
  simp [i12HSBadKBracket, cpow_zero]

/-- The subtracted quadratic density with its simple regulator pole cleared. -/
theorem i12HSBadKSigma_eq_canonical {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 2)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ε * (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKSigma ε x σ) =
      i12HSBadKBaseNormalized ε * i12HSBadKBracket ε x (i12HSBadKF ε x) (i12HSBadKS ε x) -
        ε * ((x : ℂ) ^ 2) ^ (2 - 3 * ε) * i12HSBadKScalar ε := by
  have hq := ofReal_ne_zero.mpr (i12HSBadKUnit_pos hx).ne'
  have hB := i12HSBadKBase_ne_zero h0
  have hε : ε ≠ 0 := fun h => by rw [h, zero_re] at h0; exact (lt_irrefl _ h0)
  rw [integral_i12HSBadKSigma_eq_central h0 h1 hx, i12HSBadKWeight_neg_integral h1,
    ← i12HSBadKBase_eq_normalized h0]
  have hv : ε * (x : ℂ) * (i12HSBadKS ε x + 6 * (x : ℂ) * i12HSBadKF ε x) /
      (i12HSBadKUnit x : ℂ) = (x : ℂ) * i12HSBadKMomentSlope ε x / i12HSBadKBase ε := by
    unfold i12HSBadKS
    rw [sub_add_cancel]
    field_simp [hq, hB, hε]
  dsimp only [i12HSBadKBracket]
  rw [hv]
  unfold i12HSBadKF i12HSBadKWeight
  rw [show (2 : ℂ) + -3 * ε = 2 - 3 * ε by ring]
  simp only [← mul_div_assoc]
  field_simp [hB]

end QED.ThreeLoopD
