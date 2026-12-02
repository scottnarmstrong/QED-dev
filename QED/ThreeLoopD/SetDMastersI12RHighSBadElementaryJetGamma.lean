/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadElementaryGamma
public import QED.DimReg.GammaTaylor

/-!
# Set (d), master I₁₂: quintic expansions of normalized gamma products

The gamma products balance their linear exponents. The order-five
term of the exponential thus comes only from the linear and quadratic
terms in the exponential series.
-/

public section

open Complex Filter Metric QED.Polylog
open scoped Topology

namespace QED.ThreeLoopD

private noncomputable def i12HSBadGammaLogRem (a ε : ℂ) : ℂ :=
  a ^ 6 * DimReg.logGammaRem (a * ε)

private noncomputable def i12HSBadGammaLog (a ε : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) * (a * ε) +
    (Real.pi : ℂ) ^ 2 / 12 * (a * ε) ^ 2 - (zeta3 : ℂ) / 3 * (a * ε) ^ 3 +
    (Real.pi : ℂ) ^ 4 / 360 * (a * ε) ^ 4 - (zeta5 : ℂ) / 5 * (a * ε) ^ 5 +
    ε ^ 6 * i12HSBadGammaLogRem a ε

private theorem i12HSBadGamma_log_eq {ε : ℂ} (hε : ‖ε‖ < 1 / 8) (a : ℂ) (ha : ‖a‖ ≤ 6) :
    Gamma (1 + a * ε) = exp (i12HSBadGammaLog a ε) := by
  have hp : ‖a * ε‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg ε]
  rw [DimReg.Gamma_one_add_eq_exp hp, i12HSBadGammaLog, i12HSBadGammaLogRem]
  congr 1
  ring

private theorem i12HSBadGamma_logRem_analytic (a : ℂ) :
    AnalyticAt ℂ (i12HSBadGammaLogRem a) 0 := by
  have h : AnalyticAt ℂ (fun ε : ℂ => DimReg.logGammaRem (a * ε)) 0 :=
    DimReg.analyticAt_logGammaRem.comp_of_eq (by fun_prop) (by simp)
  unfold i12HSBadGammaLogRem
  fun_prop

private theorem i12HSBad_exp_quintic (a b c d : ℂ) {Y : ℂ → ℂ}
    (hY : AnalyticAt ℂ Y 0) :
    ∃ R, AnalyticAt ℂ R 0 ∧ ∀ ε : ℂ,
      exp (a * ε ^ 2 + b * ε ^ 3 + c * ε ^ 4 + d * ε ^ 5 + ε ^ 6 * Y ε) =
        1 + a * ε ^ 2 + b * ε ^ 3 + (c + a ^ 2 / 2) * ε ^ 4 +
          (d + a * b) * ε ^ 5 + ε ^ 6 * R ε := by
  let Z : ℂ → ℂ := fun ε => c + d * ε + ε ^ 2 * Y ε
  let X : ℂ → ℂ := fun ε => a + b * ε + ε ^ 2 * Z ε
  have hZ : AnalyticAt ℂ Z 0 := by unfold Z; fun_prop
  have hX : AnalyticAt ℂ X 0 := by unfold X; fun_prop
  have hE : AnalyticAt ℂ (fun ε => DimReg.expRem3 (ε ^ 2 * X ε)) 0 :=
    DimReg.analyticAt_expRem3.comp_of_eq (by fun_prop) (by simp)
  refine ⟨fun ε => Y ε + b ^ 2 / 2 + (X ε + a + b * ε) * Z ε / 2 +
    X ε ^ 3 * DimReg.expRem3 (ε ^ 2 * X ε), by fun_prop, ?_⟩
  intro ε
  have h : a * ε ^ 2 + b * ε ^ 3 + c * ε ^ 4 + d * ε ^ 5 + ε ^ 6 * Y ε =
      ε ^ 2 * X ε := by unfold X Z; ring
  rw [h, DimReg.exp_eq_expRem3]
  dsimp only
  generalize DimReg.expRem3 (ε ^ 2 * X ε) = A
  unfold X Z
  ring

private theorem i12HSBadGamma_eventually_small : ∀ᶠ ε : ℂ in 𝓝 0, ‖ε‖ < 1 / 8 := by
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with ε h
  simpa using h

/-- The non-rational part of the angular beta factor. -/
@[expose] noncomputable def i12HSBadGammaBW (ε : ℂ) : ℂ :=
  Gamma (1 + ε) * Gamma (1 - 2 * ε) / Gamma (1 - ε)

theorem i12HSBadBw_eq_gamma {ε : ℂ} (hε : ‖ε‖ < 1 / 8) :
    (2 - 3 * ε) * i12HSBw ε = (2 - 3 * ε) / (1 - ε) * i12HSBadGammaBW ε := by
  have h : 0 < (1 - ε).re := by simp; linarith [re_le_norm ε]
  have hn : 1 - ε ≠ 0 := fun e => by rw [e, zero_re] at h; exact (lt_irrefl _ h)
  have hg := Gamma_ne_zero_of_re_pos h
  unfold i12HSBw i12HSBadGammaBW
  rw [show 2 - ε = (1 - ε) + 1 by ring, Gamma_add_one _ hn]
  field_simp

/-- Quintic Taylor expansion of the normalized gamma factor. -/
theorem i12HSBadGamma_B0_quintic :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadGammaB0 =ᶠ[𝓝 0] fun ε =>
      1 + ((Real.pi : ℂ) ^ 2 / 6) * ε ^ 2 + (7 * (Real.pi : ℂ) ^ 4 / 360) * ε ^ 4 +
        ε ^ 6 * R ε := by
  let Y : ℂ → ℂ := fun ε =>
      i12HSBadGammaLogRem 1 ε + i12HSBadGammaLogRem (-1) ε
  have he1 := i12HSBadGamma_logRem_analytic 1
  have hem1 := i12HSBadGamma_logRem_analytic (-1)
  have hY : AnalyticAt ℂ Y 0 := by unfold Y; fun_prop
  obtain ⟨R, hR, hX⟩ := i12HSBad_exp_quintic
      ((Real.pi : ℂ) ^ 2 / 6) (0) ((Real.pi : ℂ) ^ 4 / 180) (0) hY
  refine ⟨R, hR, ?_⟩
  filter_upwards [i12HSBadGamma_eventually_small] with ε hε
  have e1 := i12HSBadGamma_log_eq hε 1 (by norm_num)
  rw [show (1 : ℂ) + 1 * ε = 1 + ε by ring] at e1
  have em1 := i12HSBadGamma_log_eq hε (-1) (by norm_num)
  rw [show (1 : ℂ) + (-1) * ε = 1 - ε by ring] at em1
  rw [i12HSBadGammaB0, e1, em1]
  simp only [← exp_add]
  have he :
      i12HSBadGammaLog 1 ε + i12HSBadGammaLog (-1) ε =
      ((Real.pi : ℂ) ^ 2 / 6) * ε ^ 2 + (0) * ε ^ 3 + ((Real.pi : ℂ) ^ 4 / 180) * ε ^ 4 + (0) * ε
        ^ 5 + ε ^ 6 * Y ε := by
    unfold i12HSBadGammaLog Y
    ring
  rw [he, hX]
  ring

/-- Quintic Taylor expansion of the normalized gamma factor. -/
theorem i12HSBadGamma_BB_quintic :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadGammaBB =ᶠ[𝓝 0] fun ε =>
      1 + (-2 * (Real.pi : ℂ) ^ 2 / 3) * ε ^ 2 + (16 * (zeta3 : ℂ)) * ε ^ 3 + (-2 * (Real.pi : ℂ)
        ^ 4 / 5) * ε ^ 4 + (192 * (zeta5 : ℂ) - 32 * (Real.pi : ℂ) ^ 2 * (zeta3 : ℂ) / 3) * ε ^ 5
        + ε ^ 6 * R ε := by
  let Y : ℂ → ℂ := fun ε =>
      i12HSBadGammaLogRem 2 ε + i12HSBadGammaLogRem 2 ε - i12HSBadGammaLogRem 4 ε
  have he2 := i12HSBadGamma_logRem_analytic 2
  have he4 := i12HSBadGamma_logRem_analytic 4
  have hY : AnalyticAt ℂ Y 0 := by unfold Y; fun_prop
  obtain ⟨R, hR, hX⟩ := i12HSBad_exp_quintic
      (-2 * (Real.pi : ℂ) ^ 2 / 3) (16 * (zeta3 : ℂ)) (-28 * (Real.pi : ℂ) ^ 4 / 45) (192 *
        (zeta5 : ℂ)) hY
  refine ⟨R, hR, ?_⟩
  filter_upwards [i12HSBadGamma_eventually_small] with ε hε
  have e2 := i12HSBadGamma_log_eq hε 2 (by norm_num)
  have e4 := i12HSBadGamma_log_eq hε 4 (by norm_num)
  rw [i12HSBadGammaBB, e2, e4]
  simp only [pow_succ, pow_zero, one_mul, ← exp_add, ← exp_sub]
  have he :
      i12HSBadGammaLog 2 ε + i12HSBadGammaLog 2 ε - i12HSBadGammaLog 4 ε =
      (-2 * (Real.pi : ℂ) ^ 2 / 3) * ε ^ 2 + (16 * (zeta3 : ℂ)) * ε ^ 3 + (-28 * (Real.pi : ℂ) ^
        4 / 45) * ε ^ 4 + (192 * (zeta5 : ℂ)) * ε ^ 5 + ε ^ 6 * Y ε := by
    unfold i12HSBadGammaLog Y
    ring
  rw [he, hX]
  ring

/-- Quintic Taylor expansion of the normalized gamma factor. -/
theorem i12HSBadGamma_E31_quintic :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadGammaE31 =ᶠ[𝓝 0] fun ε =>
      1 + ((Real.pi : ℂ) ^ 2 / 2) * ε ^ 2 + (-2 * (zeta3 : ℂ)) * ε ^ 3 + (7 * (Real.pi : ℂ) ^ 4 /
        40) * ε ^ 4 + (-(Real.pi : ℂ) ^ 2 * (zeta3 : ℂ) - 6 * (zeta5 : ℂ)) * ε ^ 5 +
        ε ^ 6 * R ε := by
  let Y : ℂ → ℂ := fun ε =>
      i12HSBadGammaLogRem (-1) ε + i12HSBadGammaLogRem (-1) ε + i12HSBadGammaLogRem 2 ε
  have hem1 := i12HSBadGamma_logRem_analytic (-1)
  have he2 := i12HSBadGamma_logRem_analytic 2
  have hY : AnalyticAt ℂ Y 0 := by unfold Y; fun_prop
  obtain ⟨R, hR, hX⟩ := i12HSBad_exp_quintic
      ((Real.pi : ℂ) ^ 2 / 2) (-2 * (zeta3 : ℂ)) ((Real.pi : ℂ) ^ 4 / 20) (-6 * (zeta5 : ℂ)) hY
  refine ⟨R, hR, ?_⟩
  filter_upwards [i12HSBadGamma_eventually_small] with ε hε
  have em1 := i12HSBadGamma_log_eq hε (-1) (by norm_num)
  rw [show (1 : ℂ) + (-1) * ε = 1 - ε by ring] at em1
  have e2 := i12HSBadGamma_log_eq hε 2 (by norm_num)
  rw [i12HSBadGammaE31, em1, e2]
  simp only [pow_succ, pow_zero, one_mul, ← exp_add]
  have he :
      i12HSBadGammaLog (-1) ε + i12HSBadGammaLog (-1) ε + i12HSBadGammaLog 2 ε =
      ((Real.pi : ℂ) ^ 2 / 2) * ε ^ 2 + (-2 * (zeta3 : ℂ)) * ε ^ 3 + ((Real.pi : ℂ) ^ 4 / 20) * ε
        ^ 4 + (-6 * (zeta5 : ℂ)) * ε ^ 5 + ε ^ 6 * Y ε := by
    unfold i12HSBadGammaLog Y
    ring
  rw [he, hX]
  ring

/-- Quintic Taylor expansion of the normalized gamma factor. -/
theorem i12HSBadGamma_E32_quintic :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadGammaE32 =ᶠ[𝓝 0] fun ε =>
      1 + (3 * (Real.pi : ℂ) ^ 2 / 2) * ε ^ 2 + (40 * (zeta3 : ℂ)) * ε ^ 3 + (461 * (Real.pi : ℂ)
        ^ 4 / 120) * ε ^ 4 + (60 * (Real.pi : ℂ) ^ 2 * (zeta3 : ℂ) + 1296 * (zeta5 : ℂ)) * ε ^ 5
        + ε ^ 6 * R ε := by
  let Y : ℂ → ℂ := fun ε =>
      i12HSBadGammaLogRem (-1) ε + i12HSBadGammaLogRem (-1) ε + i12HSBadGammaLogRem (-1) ε +
        i12HSBadGammaLogRem 2 ε + i12HSBadGammaLogRem (-6) ε - (i12HSBadGammaLogRem (-3) ε +
        i12HSBadGammaLogRem (-4) ε)
  have hem1 := i12HSBadGamma_logRem_analytic (-1)
  have he2 := i12HSBadGamma_logRem_analytic 2
  have hem6 := i12HSBadGamma_logRem_analytic (-6)
  have hem3 := i12HSBadGamma_logRem_analytic (-3)
  have hem4 := i12HSBadGamma_logRem_analytic (-4)
  have hY : AnalyticAt ℂ Y 0 := by unfold Y; fun_prop
  obtain ⟨R, hR, hX⟩ := i12HSBad_exp_quintic
      (3 * (Real.pi : ℂ) ^ 2 / 2) (40 * (zeta3 : ℂ)) (163 * (Real.pi : ℂ) ^ 4 / 60) (1296 *
        (zeta5 : ℂ)) hY
  refine ⟨R, hR, ?_⟩
  filter_upwards [i12HSBadGamma_eventually_small] with ε hε
  have em1 := i12HSBadGamma_log_eq hε (-1) (by norm_num)
  rw [show (1 : ℂ) + (-1) * ε = 1 - ε by ring] at em1
  have e2 := i12HSBadGamma_log_eq hε 2 (by norm_num)
  have em6 := i12HSBadGamma_log_eq hε (-6) (by norm_num)
  rw [show (1 : ℂ) + (-6) * ε = 1 - 6 * ε by ring] at em6
  have em3 := i12HSBadGamma_log_eq hε (-3) (by norm_num)
  rw [show (1 : ℂ) + (-3) * ε = 1 - 3 * ε by ring] at em3
  have em4 := i12HSBadGamma_log_eq hε (-4) (by norm_num)
  rw [show (1 : ℂ) + (-4) * ε = 1 - 4 * ε by ring] at em4
  rw [i12HSBadGammaE32, em1, e2, em6, em3, em4]
  simp only [pow_succ, pow_zero, one_mul, ← exp_add, ← exp_sub]
  have he :
      i12HSBadGammaLog (-1) ε + i12HSBadGammaLog (-1) ε + i12HSBadGammaLog (-1) ε +
        i12HSBadGammaLog 2 ε + i12HSBadGammaLog (-6) ε - (i12HSBadGammaLog (-3) ε +
        i12HSBadGammaLog (-4) ε) =
      (3 * (Real.pi : ℂ) ^ 2 / 2) * ε ^ 2 + (40 * (zeta3 : ℂ)) * ε ^ 3 + (163 * (Real.pi : ℂ) ^ 4
        / 60) * ε ^ 4 + (1296 * (zeta5 : ℂ)) * ε ^ 5 + ε ^ 6 * Y ε := by
    unfold i12HSBadGammaLog Y
    ring
  rw [he, hX]
  ring

/-- Quintic Taylor expansion of the normalized gamma factor. -/
theorem i12HSBadGamma_BW_quintic :
    ∃ R, AnalyticAt ℂ R 0 ∧ i12HSBadGammaBW =ᶠ[𝓝 0] fun ε =>
      1 + ((Real.pi : ℂ) ^ 2 / 3) * ε ^ 2 + (2 * (zeta3 : ℂ)) * ε ^ 3 + ((Real.pi : ℂ) ^ 4 / 10)
        * ε ^ 4 + (2 * (Real.pi : ℂ) ^ 2 * (zeta3 : ℂ) / 3 + 6 * (zeta5 : ℂ)) * ε ^ 5 + ε ^ 6 * R
        ε := by
  let Y : ℂ → ℂ := fun ε =>
      i12HSBadGammaLogRem 1 ε + i12HSBadGammaLogRem (-2) ε - i12HSBadGammaLogRem (-1) ε
  have he1 := i12HSBadGamma_logRem_analytic 1
  have hem2 := i12HSBadGamma_logRem_analytic (-2)
  have hem1 := i12HSBadGamma_logRem_analytic (-1)
  have hY : AnalyticAt ℂ Y 0 := by unfold Y; fun_prop
  obtain ⟨R, hR, hX⟩ := i12HSBad_exp_quintic
      ((Real.pi : ℂ) ^ 2 / 3) (2 * (zeta3 : ℂ)) (2 * (Real.pi : ℂ) ^ 4 / 45) (6 * (zeta5 : ℂ)) hY
  refine ⟨R, hR, ?_⟩
  filter_upwards [i12HSBadGamma_eventually_small] with ε hε
  have e1 := i12HSBadGamma_log_eq hε 1 (by norm_num)
  rw [show (1 : ℂ) + 1 * ε = 1 + ε by ring] at e1
  have em2 := i12HSBadGamma_log_eq hε (-2) (by norm_num)
  rw [show (1 : ℂ) + (-2) * ε = 1 - 2 * ε by ring] at em2
  have em1 := i12HSBadGamma_log_eq hε (-1) (by norm_num)
  rw [show (1 : ℂ) + (-1) * ε = 1 - ε by ring] at em1
  rw [i12HSBadGammaBW, e1, em2, em1]
  simp only [← exp_add, ← exp_sub]
  have he :
      i12HSBadGammaLog 1 ε + i12HSBadGammaLog (-2) ε - i12HSBadGammaLog (-1) ε =
      ((Real.pi : ℂ) ^ 2 / 3) * ε ^ 2 + (2 * (zeta3 : ℂ)) * ε ^ 3 + (2 * (Real.pi : ℂ) ^ 4 / 45)
        * ε ^ 4 + (6 * (zeta5 : ℂ)) * ε ^ 5 + ε ^ 6 * Y ε := by
    unfold i12HSBadGammaLog Y
    ring
  rw [he, hX]
  ring

end QED.ThreeLoopD
