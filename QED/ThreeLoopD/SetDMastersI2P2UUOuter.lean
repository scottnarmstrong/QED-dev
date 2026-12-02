/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UUDMom
public import QED.ThreeLoopD.SetDMastersI2P2UUBMom
import QED.ThreeLoopD.SetDMastersI2P2Integrable

/-!
# One-dimensional reduction of the squared log-𝒰 moment

At fixed (p), the two sets of logarithmic moments evaluate the
quadratic logarithm of the boundary integrand. The resulting kernel is
nonnegative, and its finite lower integral follows from integrability
of the original moment.
-/

@[expose] public section

open Real Set MeasureTheory QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter
open scoped ENNReal

namespace QED.ThreeLoopD

/-- The moment numerator of the last one-dimensional integral. -/
noncomputable def i2P2UUNumerator (p : ℝ) : ℝ :=
  (4 * i2P2UUD2 p + 12 * i2P2UUD1 p + 14 * i2P2UUD0 p) * i2P2UUB0 p +
    (4 * i2P2UUD1 p + 6 * i2P2UUD0 p) * i2P2UUB1 p + i2P2UUD0 p * i2P2UUB2 p

/-- The single-variable kernel of the squared log-𝒰 moment. -/
noncomputable def i2P2UUOuterKernel (p : ℝ) : ℝ :=
  3 * i2P2UUNumerator p / (p * (1 - p))

private theorem i2P2UU_zResult_nonneg {a p : ℝ} (ha : 0 < a) (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 ≤ i2P2UU_zResult a p := by
  have h : ENNReal.ofReal (5 * p) ≤ ENNReal.ofReal (i2P2UU_zResult a p) := by
    rw [← i2P2UU_lintegral_z ha hp, ← show (∫⁻ z in Ioo 0 p, ENNReal.ofReal 5) =
      ENNReal.ofReal (5 * p) by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]]
    refine setLIntegral_mono' measurableSet_Ioo fun z hz => ENNReal.ofReal_le_ofReal ?_
    have h1z := sub_pos.mpr (hz.2.trans hp.2)
    rw [le_div_iff₀ h1z]
    unfold i2P2UUPoly
    nlinarith [sq_nonneg (log (a ^ 2 * (1 - z) / z) + 3), hz.1]
  exact ((ENNReal.ofReal_pos.1 ((ENNReal.ofReal_pos.2 (by linarith [hp.1])).trans_le h))).le

private theorem i2P2UU_zResult_integral {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s => i2P2UU_zResult (i2P2UUProductA p s) p / s) (Ioo p 1) ∧
      (∫ s in Ioo p 1, i2P2UU_zResult (i2P2UUProductA p s) p / s) = i2P2UUNumerator p := by
  obtain ⟨h0, v0⟩ := integral_i2P2UU_D0 hp
  obtain ⟨h1, v1⟩ := integral_i2P2UU_D1 hp
  obtain ⟨h2, v2⟩ := integral_i2P2UU_D2 hp
  let c₂ := 4 * i2P2UUB0 p
  let c₁ := 12 * i2P2UUB0 p + 4 * i2P2UUB1 p
  let c₀ := 14 * i2P2UUB0 p + 6 * i2P2UUB1 p + i2P2UUB2 p
  have e : EqOn ((fun s : ℝ => c₂ * (log (i2P2UUProductA p s) ^ 2 / s)) +
        (fun s => c₁ * (log (i2P2UUProductA p s) / s)) + (fun s => c₀ * s⁻¹))
      (fun s => i2P2UU_zResult (i2P2UUProductA p s) p / s) (Ioo p 1) := by
    intro s _
    simp only [c₂, c₁, c₀, i2P2UU_zResult, Pi.add_apply]
    ring
  have hs2 := h2.const_mul c₂
  have hs1 := h1.const_mul c₁
  have hs0 := h0.const_mul c₀
  refine ⟨IntegrableOn.congr_fun ((hs2.add hs1).add hs0) e measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo e, integral_add' (hs2.add hs1) hs0,
    integral_add' hs2 hs1, integral_const_mul, integral_const_mul, integral_const_mul, v2, v1, v0]
  unfold c₂ c₁ c₀ i2P2UUNumerator
  ring

private theorem i2P2UUNumerator_nonneg {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 ≤ i2P2UUNumerator p := by
  rw [← (i2P2UU_zResult_integral hp).2]
  exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
    div_nonneg (i2P2UU_zResult_nonneg (i2P2UUProductA_pos hp hs) hp) (hp.1.trans hs.1).le)

private theorem i2P2UUOuter_lower :
    (∫⁻ z in i2Dom, ENNReal.ofReal (i2P2UU z)) =
      ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (i2P2UUOuterKernel p) := by
  have h : ∀ p ∈ Ioo (0 : ℝ) 1,
      (∫⁻ s in Ioo p 1, ∫⁻ z in Ioo 0 p,
        ENNReal.ofReal (i2P2UUPoly (i2P2UUProductA p s) z / (s * p * (1 - p) * (1 - z)))) =
      ENNReal.ofReal (i2P2UUNumerator p / (p * (1 - p))) := by
    intro p hp
    have h1p := sub_pos.mpr hp.2
    have hp0 := hp.1
    have hp' : 0 < p * (1 - p) := mul_pos hp0 h1p
    obtain ⟨hi, hv⟩ := i2P2UU_zResult_integral hp
    have hI : IntegrableOn (fun s => (i2P2UU_zResult (i2P2UUProductA p s) p / s) /
        (p * (1 - p))) (Ioo p 1) := hi.div_const _
    rw [← hv, ← integral_div, ofReal_integral_eq_lintegral_ofReal hI
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
        exact div_nonneg (div_nonneg (i2P2UU_zResult_nonneg (i2P2UUProductA_pos hp hs) hp)
          (hp.1.trans hs.1).le) hp'.le)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs0 := hp.1.trans hs.1
    rw [div_div, ← one_div_mul_eq_div, ENNReal.ofReal_mul (by positivity),
      ← i2P2UU_lintegral_z (i2P2UUProductA_pos hp hs) hp,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_div_mul_eq_div, div_div]
    congr 1
    ring
  rw [lintegral_i2P2UU_eq_product, setLIntegral_congr_fun measurableSet_Ioo h,
    ← lintegral_const_mul' _ _ (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun p _ => ?_
  have hn : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
  rw [← hn, ← ENNReal.ofReal_mul (by norm_num)]
  unfold i2P2UUOuterKernel
  ring_nf

/-- The outer kernel, expressed in the six moments at fixed p. -/
theorem i2P2UUOuterKernel_eq (p : ℝ) :
    i2P2UUOuterKernel p =
      3 * ((4 * i2P2UUD2 p + 12 * i2P2UUD1 p + 14 * i2P2UUD0 p) * i2P2UUB0 p +
        (4 * i2P2UUD1 p + 6 * i2P2UUD0 p) * i2P2UUB1 p + i2P2UUD0 p * i2P2UUB2 p) /
          (p * (1 - p)) := rfl

private theorem i2P2UUOuter_nonneg_ae :
    0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] i2P2UUOuterKernel :=
  ae_restrict_of_forall_mem measurableSet_Ioo fun p hp => by
    change 0 ≤ i2P2UUOuterKernel p
    unfold i2P2UUOuterKernel
    exact div_nonneg (mul_nonneg (by norm_num) (i2P2UUNumerator_nonneg hp))
      (mul_pos hp.1 (sub_pos.mpr hp.2)).le

private theorem i2P2UUOuter_continuous : ContinuousOn i2P2UUOuterKernel (Ioo (0 : ℝ) 1) := by
  let S := Ioo (0 : ℝ) 1
  have hn : ∀ p ∈ S, p ≠ 0 := fun _ h => h.1.ne'
  have hn' : ∀ p ∈ S, 1 - p ≠ 0 := fun _ h => (sub_pos.mpr h.2).ne'
  have hp0 : ContinuousOn log S := continuousOn_log.mono hn
  have hp1 : ContinuousOn (fun p : ℝ => log (1 - p)) S :=
    (continuousOn_const.sub continuousOn_id).log hn'
  have hsub : S ⊆ Icc (-1 : ℝ) 1 := fun _ h => ⟨by linarith [h.1], h.2.le⟩
  have h2 : ContinuousOn Li₂ S := continuousOn_Li₂.mono hsub
  have h3 : ContinuousOn Li₃ S := continuousOn_Li₃.mono hsub
  have h0 := continuousOn_hpl [zero, one]
  have h1 := continuousOn_hpl [zero, zero, one]
  have h01 := continuousOn_hpl [zero, one, one]
  have h : ContinuousOn i2P2UUNumerator S := by
    unfold i2P2UUNumerator
    simp only [i2P2UUD0, i2P2UUD1, i2P2UUD2, i2P2UUB0, i2P2UUB1, i2P2UUB2,
      i2P2UUCrossValue]
    fun_prop
  unfold i2P2UUOuterKernel
  exact (h.const_mul 3).div (by fun_prop) (fun p hp => mul_ne_zero (hn p hp) (hn' p hp))

private theorem i2P2UU_nonneg_ae : 0 ≤ᵐ[volume.restrict i2Dom] i2P2UU :=
  ae_restrict_of_forall_mem measurableSet_i2Dom fun z hz => by
    change 0 ≤ i2P2UU z
    have := sub_nonneg.mpr hz.2.1.2.le
    unfold i2P2UU
    positivity

/-- The single-variable kernel is integrable. -/
theorem integrableOn_i2P2UUOuter : IntegrableOn i2P2UUOuterKernel (Ioo 0 1) :=
  ⟨i2P2UUOuter_continuous.aestronglyMeasurable measurableSet_Ioo,
    (hasFiniteIntegral_iff_ofReal i2P2UUOuter_nonneg_ae).2
      (i2P2UUOuter_lower ▸ integrableOn_i2P2UU.lintegral_lt_top)⟩

/-- The squared log-𝒰 moment is the integral of the single-variable kernel. -/
theorem integral_i2P2UU_eq_outer :
    (∫ z in i2Dom, i2P2UU z) = ∫ p in Ioo (0 : ℝ) 1, i2P2UUOuterKernel p := by
  rw [integral_eq_lintegral_of_nonneg_ae i2P2UU_nonneg_ae integrableOn_i2P2UU.aestronglyMeasurable,
    i2P2UUOuter_lower, ← integral_eq_lintegral_of_nonneg_ae i2P2UUOuter_nonneg_ae
      integrableOn_i2P2UUOuter.aestronglyMeasurable]

end QED.ThreeLoopD
