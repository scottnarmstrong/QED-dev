/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2Radial
public import QED.ThreeLoopE.SetEMastersI4P1Ray
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Set (e), master I₄: Fubini with the electron scale innermost

The joint quadratic kernel is integrable. The reciprocal substitution gives
integrable fibers almost everywhere, and positivity identifies the integral
of the fiber norm with the transformed quadratic integral.
-/

@[expose] public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- Lebesgue measure on the open unit interval. -/
noncomputable def i4UnitVolume : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsFiniteMeasure i4UnitVolume := by
  constructor
  simp [i4UnitVolume, Real.volume_Ioo]

/-- Radial coordinates preserve the open photon ratio and the ordering of the section. -/
theorem i4_radial_domain {z s p : ℝ} (hz : z ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    let K := z * (1 - z)
    let N := s * K / p
    let X := 1 - s * p
    let Y := 1 - s + N
    let lo := max 0 (1 - (1 - z) / p)
    let hi := min 1 (z / p)
    0 < K ∧ 0 < X ∧ 0 < Y ∧ N * X / Y ∈ Ioo 0 1 ∧ 0 ≤ lo ∧ lo < hi ∧ hi ≤ 1 := by
  dsimp only
  let K := z * (1 - z)
  let N := s * K / p
  let X := 1 - s * p
  let Y := 1 - s + N
  have hK : 0 < K := mul_pos hz.1 (sub_pos.mpr hz.2)
  have hN : 0 < N := div_pos (mul_pos hs.1 hK) hp.1
  have hX : 0 < X := sub_pos.mpr ((mul_lt_of_lt_one_right hs.1 hp.2).trans hs.2)
  have hY : 0 < Y := add_pos (sub_pos.mpr hs.2) hN
  have hX' : X < 1 := sub_lt_self 1 (mul_pos hs.1 hp.1)
  have hNY : N < Y := by dsimp [Y]; linarith [hs.2]
  refine ⟨hK, hX, hY, ⟨div_pos (mul_pos hN hX) hY,
      (div_lt_one hY).2 ((mul_lt_of_lt_one_right hN hX').trans hNY)⟩,
    le_max_left _ _, ?_, min_le_left _ _⟩
  have hz0 : 0 < z / p := div_pos hz.1 hp.1
  have h' : (1 - (1 - z) / p) < z / p := by
    rw [sub_lt_iff_lt_add, ← add_div, add_sub_cancel, lt_div_iff₀ hp.1, one_mul]
    exact hp.2
  exact max_lt (lt_min zero_lt_one hz0)
    (lt_min (sub_lt_self _ (div_pos (sub_pos.mpr hz.2) hp.1)) h')

private theorem i4_measurable_li₂ : Measurable Li₂ := by
  unfold Li₂
  exact Measurable.tsum fun _ => by fun_prop

theorem i4P2_radial_measurable :
    Measurable (fun q : (ℝ × ℝ) × ℝ => i4P2RadialClosed q.1.1 q.1.2 q.2) := by
  unfold i4P2RadialClosed i4RadialSection i4P2SectionValue i4P2PhotonValue
    i4P2SectionLog i4P2SectionLogSq i4P2LogPrim i4P2LogSqPrim i4P2ReflectedMixedPrim
  dsimp only
  have hLi {f : (ℝ × ℝ) × ℝ → ℝ} (hf : Measurable f) :
      Measurable fun q => Li₂ (f q) := i4_measurable_li₂.comp hf
  fun_prop (disch := first | exact hLi (by fun_prop))

/-- The normalized quadratic kernel is nonnegative on the cube. -/
theorem i4P2_radial_nonneg {z s p : ℝ} (hz : z ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1)
    (hp : p ∈ Ioo 0 1) : 0 ≤ i4P2RadialClosed z s p := by
  obtain ⟨hK, hX, hY, ⟨hr, hr1⟩, hlo, h, hhi⟩ := i4_radial_domain hz hs hp
  unfold i4P2RadialClosed i4RadialSection
  dsimp only
  apply mul_nonneg (inv_nonneg.mpr (mul_nonneg (mul_nonneg hK.le hX.le) hY.le))
  rw [← i4P2_integral_section _ hlo h hhi hr hr1]
  apply integral_nonneg
  intro x
  exact integral_nonneg fun y => sq_nonneg _

private theorem i4P2_integrable_n_of_tau {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1) (h : Integrable (i4P2TauClosed a c)) :
    Integrable (i4P2NClosed a c) := by
  let k := 1 - a
  let f := i4P2NClosed a c
  have hk : k ≠ 0 := by dsimp [k]; linarith
  have he : i4P2TauClosed a c = fun τ => k * f (c + k * τ) :=
    funext (i4P2TauClosed_eq_n_mul ha hc hac)
  rw [he] at h
  have h' := h.const_mul k⁻¹
  have h'' : Integrable (fun u => f (c + k * u)) := by
    convert h' using 1
    funext u
    rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  have haff := (integrable_comp_mul_left_iff (fun u => f (c + u)) hk).1 h''
  have hm := measurePreserving_add_left (volume : Measure ℝ) (-c)
  have ht := hm.integrable_comp_of_integrable haff
  simpa only [Function.comp_def, ← add_assoc, add_neg_cancel, zero_add] using ht

/-- An almost-everywhere property on the triangle pulls back along its ray chart. -/
theorem i4_ae_ray {P : (ℝ × ℝ) → Prop} (h : ∀ᵐ q ∂(volume.restrict i4STri), P q) :
    ∀ᵐ z ∂(volume.restrict i4RSq), P (i4RMap z) := by
  classical
  let B : Set (ℝ × ℝ) := {q | ¬P q}
  let g := B.indicator (fun _ => (1 : ℝ))
  have hg : g =ᵐ[volume.restrict i4STri] 0 := by
    filter_upwards [h] with q hq
    simp [g, B, hq]
  have hI : IntegrableOn g i4STri :=
    (integrable_congr hg).2 (integrable_zero _ _ _)
  obtain ⟨hi, he⟩ := i4R_integral hI
  have hn : 0 ≤ᵐ[volume.restrict i4RSq] fun z : ℝ × ℝ => z.2 * g (i4RMap z) := by
    filter_upwards [ae_restrict_mem measurableSet_i4RSq] with z hz
    exact mul_nonneg hz.2.1.le (indicator_nonneg (fun _ _ => zero_le_one) _)
  have h0 : (∫ z in i4RSq, z.2 * g (i4RMap z)) = 0 := by
    rw [← he, integral_congr_ae hg]
    exact integral_zero _ _
  have hf := (integral_eq_zero_iff_of_nonneg_ae hn hi).1 h0
  filter_upwards [hf, ae_restrict_mem measurableSet_i4RSq] with z hz hz'
  by_contra hb
  have hz0 : z.2 = 0 := by simpa [g, B, hb] using hz
  exact hz'.2.1.ne' hz0

theorem i4P2_radial_integrable :
    Integrable (fun q : (ℝ × ℝ) × ℝ => i4P2RadialClosed q.1.1 q.1.2 q.2)
      ((i4UnitVolume.prod i4UnitVolume).prod i4UnitVolume) := by
  obtain ⟨hae, _, _⟩ := i4P2_TauClosed
  have haeN : ∀ᵐ q ∂(volume.restrict i4STri),
      Integrable (i4P2NClosed q.1 (1 - q.1 - q.2)) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_i4STri] with q hi hq
    obtain ⟨ha, hb, hab⟩ := hq
    exact i4P2_integrable_n_of_tau ha (by linarith) (by linarith) hi
  have he (z : ℝ × ℝ) : 1 - z.2 * (1 - z.1) - (1 - z.2) = z.2 * z.1 := by ring
  have hq : volume.restrict i4RSq = i4UnitVolume.prod i4UnitVolume := by
    rw [i4RSq, Measure.volume_eq_prod, ← Measure.prod_restrict, i4UnitVolume]
  apply (integrable_prod_iff i4P2_radial_measurable.aestronglyMeasurable).2
  rw [← hq]
  refine ⟨?_, ?_⟩
  · filter_upwards [i4_ae_ray haeN, ae_restrict_mem measurableSet_i4RSq] with z hn hz
    unfold i4RMap at hn
    dsimp only at hn
    rw [he] at hn
    exact i4_integrableOn_radial_fiber hz.1 hz.2 hn
  · obtain ⟨hi, _⟩ := i4R_integral i4P2_NClosed.1
    refine hi.congr_fun ?_ measurableSet_i4RSq
    intro z hz
    dsimp only [i4RMap]
    rw [he]
    change z.2 * (∫ N, i4NSection i4P2SectionValue (z.2 * (1 - z.1)) (z.2 * z.1) N) = _
    rw [i4_integral_radial_fiber i4P2SectionValue hz.1 hz.2]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro p hp
    exact (Real.norm_of_nonneg (i4P2_radial_nonneg hz.1 hz.2 hp)).symm

/-- Swap the electron scale with the reciprocal coordinate on the unit cube. -/
theorem i4_integral_radial_swap {f : ℝ → ℝ → ℝ → ℝ}
    (hi : Integrable (fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.1.2 q.2)
      ((i4UnitVolume.prod i4UnitVolume).prod i4UnitVolume)) :
    (∫ z in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1, ∫ p in Ioo (0 : ℝ) 1, f z s p) =
      ∫ z in Ioo (0 : ℝ) 1, ∫ p in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1, f z s p := by
  let μ := i4UnitVolume
  let F (q : ℝ × (ℝ × ℝ)) := f q.1 q.2.1 q.2.2
  have hj : Integrable F (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).symm.integrable_comp_of_integrable hi
  apply integral_congr_ae
  filter_upwards [hj.prod_right_ae] with z hz
  change (∫ s, ∫ p, f z s p ∂μ ∂μ) = ∫ p, ∫ s, f z s p ∂μ ∂μ
  exact (integral_prod (fun q : ℝ × ℝ => f z q.1 q.2) hz).symm.trans
    (integral_prod_symm (fun q : ℝ × ℝ => f z q.1 q.2) hz)

/-- The quadratic derivative with the electron scale innermost. -/
theorem i4P2_RadialScale :
    iteratedDeriv 2 i4PInt 0 =
      ((∫ z in Ioo (0 : ℝ) 1, ∫ p in Ioo (0 : ℝ) 1,
        ∫ s in Ioo (0 : ℝ) 1, i4P2RadialClosed z s p : ℝ) : ℂ) := by
  rw [i4P2_RadialClosed, i4_integral_radial_swap i4P2_radial_integrable]

end QED.ThreeLoopE

end
