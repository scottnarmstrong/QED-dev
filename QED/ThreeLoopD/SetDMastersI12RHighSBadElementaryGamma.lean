/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadRegular

/-!
# Set (d), master I₁₂: normalization of the bulk beta factors

Gamma recurrences shift all arguments to ones that approach one at
zero regulator, separating the explicit powers of the regulator.
-/

public section

open Complex

namespace QED.ThreeLoopD

private theorem i12HSBadGamma_one_ne {z : ℂ} (hz : 0 < (1 + z).re) : 1 + z ≠ 0 :=
  fun h => by rw [h, zero_re] at hz; exact (lt_irrefl _ hz)

private theorem i12HSBadGamma_two_recur (z : ℂ) (hz : 1 + z ≠ 0) :
    Gamma (2 + z) = (1 + z) * Gamma (1 + z) := by
  rw [show 2 + z = (1 + z) + 1 by ring, Gamma_add_one _ hz]

private theorem i12HSBadGamma_three_recur (z : ℂ) (h1 : 1 + z ≠ 0) (h2 : 2 + z ≠ 0) :
    Gamma (3 + z) = (2 + z) * ((1 + z) * Gamma (1 + z)) := by
  rw [show 3 + z = (2 + z) + 1 by ring, Gamma_add_one _ h2, i12HSBadGamma_two_recur _ h1]

private theorem i12HSBadGamma_four_recur (z : ℂ) (h1 : 1 + z ≠ 0) (h2 : 2 + z ≠ 0)
    (h3 : 3 + z ≠ 0) :
    Gamma (4 + z) = (3 + z) * ((2 + z) * ((1 + z) * Gamma (1 + z))) := by
  rw [show 4 + z = (3 + z) + 1 by ring, Gamma_add_one _ h3,
    i12HSBadGamma_three_recur _ h1 h2]

private theorem i12HSBadGamma_nonzero {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h => by rw [h, zero_re] at hz; exact (lt_irrefl _ hz)

private theorem i12HSBadGamma_shift {z : ℂ} (hz : z ≠ 0) :
    Gamma z = Gamma (1 + z) / z := by
  rw [add_comm, Gamma_add_one _ hz]
  field_simp

/-- The factor left by multiplying the complementary beta function by the regulator. -/
@[expose] noncomputable def i12HSBadGammaB0 (ε : ℂ) : ℂ := Gamma (1 + ε) * Gamma (1 - ε)

/-- The factor left by multiplying the symmetric beta function by the regulator. -/
@[expose] noncomputable def i12HSBadGammaBB (ε : ℂ) : ℂ :=
  Gamma (1 + 2 * ε) ^ 2 / Gamma (1 + 4 * ε)

/-- The gamma factor in the two beta terms with second arguments near two and three. -/
@[expose] noncomputable def i12HSBadGammaE31 (ε : ℂ) : ℂ :=
  Gamma (1 - ε) ^ 2 * Gamma (1 + 2 * ε)

/-- The gamma factor of the beta term with second argument near four. -/
@[expose] noncomputable def i12HSBadGammaE32 (ε : ℂ) : ℂ :=
  Gamma (1 - ε) ^ 3 * Gamma (1 + 2 * ε) * Gamma (1 - 6 * ε) /
    (Gamma (1 - 3 * ε) * Gamma (1 - 4 * ε))

/-- The rational factor accompanying the beta term with second argument near four. -/
@[expose] noncomputable def i12HSBadGammaE3Rat (ε : ℂ) : ℂ :=
  (3 - 6 * ε) * (2 - 6 * ε) * (1 - 6 * ε) /
    ((3 - 4 * ε) * (2 - 4 * ε) * (1 - 4 * ε))

theorem i12HSBadBeta_complement {ε : ℂ} (h0 : 0 < ε.re) :
    ε * i12HSBeta ε (1 - ε) = i12HSBadGammaB0 ε := by
  have hn := i12HSBadGamma_nonzero h0
  rw [i12HSBeta, i12HSBadGammaB0, show ε + (1 - ε) = 1 by ring, Gamma_one, div_one,
    i12HSBadGamma_shift hn]
  field_simp

theorem i12HSBadBeta_symmetric {ε : ℂ} (h0 : 0 < ε.re) :
    ε * i12HSBeta (2 * ε) (2 * ε) = i12HSBadGammaBB ε := by
  have hn := i12HSBadGamma_nonzero h0
  have h2 : (2 * ε) ≠ 0 := mul_ne_zero (by norm_num) hn
  have h4 : (4 * ε) ≠ 0 := mul_ne_zero (by norm_num) hn
  have hg : Gamma (1 + 4 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [i12HSBeta, i12HSBadGammaBB, show 2 * ε + 2 * ε = 4 * ε by ring,
    i12HSBadGamma_shift h2, i12HSBadGamma_shift h4]
  field_simp
  ring

private theorem i12HSBadBeta_one_pos (ε : ℂ) :
    i12HSBeta (1 - ε) (1 + ε) = i12HSBadGammaB0 ε := by
  have hG : Gamma (2 : ℂ) = 1 := by
    simpa only [one_add_one_eq_two, Gamma_one, mul_one] using
      Gamma_add_one (1 : ℂ) one_ne_zero
  rw [i12HSBeta, i12HSBadGammaB0, show 1 - ε + (1 + ε) = 2 by ring, hG, div_one, mul_comm]

private theorem i12HSBadBeta_second {ε : ℂ} (h1 : ε.re < 1 / 6) :
    i12HSBeta (1 - ε) 2 = 1 / ((2 - ε) * (1 - ε)) := by
  have ha : 0 < (1 - ε).re := by simp; linarith
  have hb : 0 < (2 - ε).re := by simp; linarith
  have hn := i12HSBadGamma_nonzero ha
  have hn' := i12HSBadGamma_nonzero hb
  have hG : Gamma (2 : ℂ) = 1 := by
    simpa only [one_add_one_eq_two, Gamma_one, mul_one] using
      Gamma_add_one (1 : ℂ) one_ne_zero
  have hg := Gamma_ne_zero_of_re_pos ha
  rw [i12HSBeta, show 1 - ε + 2 = 3 + -ε by ring, hG,
    i12HSBadGamma_three_recur _ (by simpa only [sub_eq_add_neg] using hn)
      (by simpa only [sub_eq_add_neg] using hn')]
  simp_rw [← sub_eq_add_neg]
  field_simp

private theorem i12HSBadE1_beta_cancel {ε : ℂ} (h1 : ε.re < 1 / 6) :
    i12HSBeta (1 - ε) (1 - ε) * i12HSBeta (2 - 2 * ε) (1 + ε) =
      i12HSBadGammaB0 ε / ((2 - ε) * (1 - ε)) := by
  have ha : 0 < (1 - ε).re := by simp; linarith
  have hb : 0 < (2 - ε).re := by simp; linarith
  have hc : 0 < (2 - 2 * ε).re := by simp; linarith
  have hn := i12HSBadGamma_nonzero ha
  have hn' := i12HSBadGamma_nonzero hb
  have hg := Gamma_ne_zero_of_re_pos ha
  have hg' := Gamma_ne_zero_of_re_pos hc
  unfold i12HSBeta i12HSBadGammaB0
  rw [show 1 - ε + (1 - ε) = 2 - 2 * ε by ring,
    show 2 - 2 * ε + (1 + ε) = 3 + -ε by ring,
    i12HSBadGamma_three_recur _ (by simpa only [sub_eq_add_neg] using hn)
      (by simpa only [sub_eq_add_neg] using hn')]
  simp_rw [← sub_eq_add_neg]
  generalize Gamma (2 - 2 * ε) = G at hg' ⊢
  field_simp

/-- Normalized sum of the positive-strip asymptotic term and the first beta product. -/
theorem i12HSBadE1_asym_normalized {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 6) :
    ε ^ 2 * (i12HSBeta (2 * ε) (2 * ε) * (2 - 3 * ε) *
      (i12HSBeta (1 - ε) (1 + ε) * (-2 * i12HSBeta (1 - ε) 2 / ε)) + i12HSE1 ε) =
      -(2 - 3 * ε) / (1 - ε) * i12HSBadGammaBB ε * i12HSBadGammaB0 ε := by
  have hn := i12HSBadGamma_nonzero h0
  have ha : 1 - ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hb : 2 - ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  unfold i12HSE1
  rw [mul_assoc ((2 - 3 * ε) * i12HSBeta (2 * ε) (2 * ε)), i12HSBadE1_beta_cancel h1,
    i12HSBadBeta_one_pos ε, i12HSBadBeta_second h1, ← i12HSBadBeta_symmetric h0]
  field_simp
  ring

private theorem i12HSBadE3_outer {ε : ℂ} (h1 : ε.re < 1 / 6) :
    i12HSBeta (1 - ε) (1 - ε) * i12HSBeta (2 - 2 * ε) (1 - ε) =
      Gamma (1 - ε) ^ 3 / ((2 - 3 * ε) * (1 - 3 * ε) * Gamma (1 - 3 * ε)) := by
  have ha : 0 < (2 - 2 * ε).re := by simp; linarith
  have hb : 0 < (1 - 3 * ε).re := by simp; linarith
  have hc : 0 < (2 - 3 * ε).re := by simp; linarith
  have hn := i12HSBadGamma_nonzero hb
  have hn' := i12HSBadGamma_nonzero hc
  have hg := Gamma_ne_zero_of_re_pos ha
  have hg' := Gamma_ne_zero_of_re_pos hb
  unfold i12HSBeta
  rw [show 1 - ε + (1 - ε) = 2 - 2 * ε by ring,
    show 2 - 2 * ε + (1 - ε) = 3 + -(3 * ε) by ring,
    i12HSBadGamma_three_recur _ (by simpa only [sub_eq_add_neg] using hn)
      (by simpa only [sub_eq_add_neg] using hn')]
  simp_rw [← sub_eq_add_neg]
  generalize Gamma (2 - 2 * ε) = G at hg ⊢
  generalize Gamma (1 - 3 * ε) = H at hg' ⊢
  field_simp

private theorem i12HSBadE3_beta_two {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 6) :
    i12HSBeta (2 * ε) (2 - 3 * ε) =
      Gamma (1 + 2 * ε) * Gamma (1 - 3 * ε) * (1 - 3 * ε) /
        ((2 * ε) * (1 - ε) * Gamma (1 - ε)) := by
  have ha : (2 * ε) ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hb : 1 - 3 * ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hc : 1 - ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hg : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  unfold i12HSBeta
  rw [show 2 * ε + (2 - 3 * ε) = 2 + -ε by ring,
    show 2 - 3 * ε = 2 + -(3 * ε) by ring,
    i12HSBadGamma_shift ha,
    i12HSBadGamma_two_recur _ (by simpa only [sub_eq_add_neg] using hb),
    i12HSBadGamma_two_recur _ (by simpa only [sub_eq_add_neg] using hc)]
  simp_rw [← sub_eq_add_neg]
  field_simp

private theorem i12HSBadE3_beta_three {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 6) :
    i12HSBeta (2 * ε) (2 - 3 * ε + 1) =
      Gamma (1 + 2 * ε) * Gamma (1 - 3 * ε) * (2 - 3 * ε) * (1 - 3 * ε) /
        ((2 * ε) * (2 - ε) * (1 - ε) * Gamma (1 - ε)) := by
  have ha : (2 * ε) ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hb : 1 - 3 * ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hc : 1 - ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hd : 2 - 3 * ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have he : 2 - ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hg : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  unfold i12HSBeta
  rw [show 2 * ε + (2 - 3 * ε + 1) = 3 + -ε by ring,
    show 2 - 3 * ε + 1 = 3 + -(3 * ε) by ring,
    i12HSBadGamma_shift ha,
    i12HSBadGamma_three_recur _ (by simpa only [sub_eq_add_neg] using hb)
      (by simpa only [sub_eq_add_neg] using hd),
    i12HSBadGamma_three_recur _ (by simpa only [sub_eq_add_neg] using hc)
      (by simpa only [sub_eq_add_neg] using he)]
  simp_rw [← sub_eq_add_neg]
  field_simp

private theorem i12HSBadE3_beta_four {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 6) :
    i12HSBeta (2 * ε) (2 * (2 - 3 * ε)) =
      Gamma (1 + 2 * ε) * Gamma (1 - 6 * ε) /
        (2 * ε * Gamma (1 - 4 * ε)) * i12HSBadGammaE3Rat ε := by
  have ha : (2 * ε) ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have h16 : 1 - 6 * ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have h26 : 2 - 6 * ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have h36 : 3 - 6 * ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have h14 : 1 - 4 * ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have h24 : 2 - 4 * ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have h34 : 3 - 4 * ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hg : Gamma (1 - 4 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  unfold i12HSBeta i12HSBadGammaE3Rat
  rw [show 2 * ε + 2 * (2 - 3 * ε) = 4 + -(4 * ε) by ring,
    show 2 * (2 - 3 * ε) = 4 + -(6 * ε) by ring,
    i12HSBadGamma_shift ha,
    i12HSBadGamma_four_recur _ (by simpa only [sub_eq_add_neg] using h16)
      (by simpa only [sub_eq_add_neg] using h26) (by simpa only [sub_eq_add_neg] using h36),
    i12HSBadGamma_four_recur _ (by simpa only [sub_eq_add_neg] using h14)
      (by simpa only [sub_eq_add_neg] using h24) (by simpa only [sub_eq_add_neg] using h34)]
  simp_rw [← sub_eq_add_neg]
  generalize Gamma (1 - 4 * ε) = G at hg ⊢
  field_simp

/-- Normalized third bulk beta product. -/
theorem i12HSBadE3_normalized {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 6) :
    ε ^ 2 * (i12HSBeta (1 - ε) (1 - ε) * i12HSE3Closed ε) =
      ε / 2 * (2 * i12HSBadGammaE32 ε * i12HSBadGammaE3Rat ε / ((1 - 3 * ε) * (2 * ε - 1)) -
        i12HSBadGammaE31 ε / ((1 - ε) * (2 * ε - 1)) +
        i12HSBadGammaE31 ε * (2 - 3 * ε) / ((1 - ε) * (2 - ε))) := by
  have hn := i12HSBadGamma_nonzero h0
  have h2 : (2 * ε) ≠ 0 := mul_ne_zero (by norm_num) hn
  have ha : 1 - ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hb : 2 - ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hc : 1 - 3 * ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have hd : 2 - 3 * ε ≠ 0 := i12HSBadGamma_nonzero (by simp; linarith)
  have he : 2 * ε - 1 ≠ 0 := by
    intro h
    have E := congrArg Complex.re h
    simp at E
    linarith
  have hg : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hg' : Gamma (1 - 3 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hg'' : Gamma (1 - 4 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  unfold i12HSE3Closed
  dsimp only
  rw [← mul_assoc (i12HSBeta (1 - ε) (1 - ε)), i12HSBadE3_outer h1, i12HSBadE3_beta_four h0 h1,
    i12HSBadE3_beta_two h0 h1, i12HSBadE3_beta_three h0 h1,
    i12HSBadGammaE31, i12HSBadGammaE32]
  generalize Gamma (1 - 3 * ε) = G at hg' ⊢
  generalize Gamma (1 - 4 * ε) = H at hg'' ⊢
  generalize i12HSBadGammaE3Rat ε = R
  generalize 2 * ε - 1 = d₀ at he ⊢
  generalize 1 - 3 * ε = d₁ at hc ⊢
  generalize 2 - 3 * ε = d₂ at hd ⊢
  generalize 1 - ε = d₃ at ha hg ⊢
  generalize 2 - ε = d₄ at hb ⊢
  field_simp

/-- The elementary contribution after clearing the possible double pole. -/
@[expose] noncomputable def i12HSBadElementaryScaled (ε : ℂ) : ℂ :=
  -(2 - 3 * ε) / (1 - ε) * i12HSBadGammaBB ε * i12HSBadGammaB0 ε +
    ε / 2 * (2 * i12HSBadGammaE32 ε * i12HSBadGammaE3Rat ε / ((1 - 3 * ε) * (2 * ε - 1)) -
      i12HSBadGammaE31 ε / ((1 - ε) * (2 * ε - 1)) +
      i12HSBadGammaE31 ε * (2 - 3 * ε) / ((1 - ε) * (2 - ε))) +
    ε * i12HSP (2 * ε - 1) ε * ((2 - 3 * ε) * i12HSBw ε) +
    ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) *
      (2 - i12HSBadGammaB0 ε) / 2

/-- Exact normalization of all elementary terms after the Mellin subtractions. -/
theorem i12HSBadElementary_scaled {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 6) :
    ε ^ 2 * i12HSBadElementary ε = i12HSBadElementaryScaled ε := by
  have hn := i12HSBadGamma_nonzero h0
  have hE := i12HSBadE1_asym_normalized h0 h1
  have hE3 := i12HSBadE3_normalized h0 h1
  have hFace :
      ε ^ 2 * ((((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) *
          (1 / ε - i12HSBeta ε (1 - ε)) / (2 * ε)) +
        ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) / (2 * ε ^ 2)) =
      ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) *
        (2 - i12HSBadGammaB0 ε) / 2 := by
    rw [← i12HSBadBeta_complement h0]
    field_simp
    ring
  have hP : ε ^ 2 * (i12HSP (2 * ε - 1) ε * ((2 - 3 * ε) * i12HSBw ε) / ε) =
      ε * i12HSP (2 * ε - 1) ε * ((2 - 3 * ε) * i12HSBw ε) := by
    field_simp
  unfold i12HSBadElementaryScaled i12HSBadElementary
  linear_combination hE + hE3 + hFace + hP

end QED.ThreeLoopD
