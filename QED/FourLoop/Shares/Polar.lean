/-
Released under Apache 2.0.
-/
module

public import QED.Integration.SpatialIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar coordinates about the energy axis in four dimensions

For a function of the energy `x₀` and of the squared spatial length only,
`∫ g(x₀, |x|²) d⁴x = 4π ∫₀^∞ ρ³ ∫₀^π sin² θ g(ρ cos θ, ρ² sin² θ) dθ dρ`.
-/

@[expose] public section
open MeasureTheory Set Real Function
namespace QED.FourLoop.Shares

variable {g : ℝ → ℝ → ℂ}

/-- Squared length of the spatial part. -/
def spaceSq (x : Fin 4 → ℝ) : ℝ := ∑ k : Fin 3, x k.succ^2

theorem split_space : MeasurePreserving
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0) volume volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0

theorem split_apply (g : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) :
    (fun p : ℝ × (Fin 3 → ℝ) => g p.1 (∑ k, p.2 k^2))
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0 x) = g (x 0) (spaceSq x) := rfl

/-- The integrand in the half plane of energy and spatial length. -/
noncomputable def half (g : ℝ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ := (p.2^2) • g p.1 (p.2^2)

theorem half_integrable (hg : Measurable (uncurry g))
    (hi : Integrable fun x : Fin 4 → ℝ => g (x 0) (spaceSq x)) :
    Integrable (half g) (volume.prod (volume.restrict (Ioi 0))) := by
  have ha : Integrable fun p : ℝ × (Fin 3 → ℝ) => g p.1 (∑ k, p.2 k^2) :=
    (split_space.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp hi
  have hm : Measurable (half g) := by
    unfold half
    exact (measurable_snd.pow_const 2).smul
      (hg.comp (measurable_fst.prodMk (measurable_snd.pow_const 2)))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  have hs := (integrable_prod_iff ha.aestronglyMeasurable).mp ha
  refine ⟨hs.1.mono fun a h => (QED.Integration.integrable_comp_sum_sq_iff (g a)).mp h,?_⟩
  have he (a : ℝ) : ∫ r in Ioi (0:ℝ), ‖half g (a,r)‖ =
      (4*π)⁻¹ * ∫ v : Fin 3 → ℝ, ‖g a (∑ k, v k^2)‖ := by
    rw [QED.Integration.integral_comp_sum_sq (fun s => ‖g a s‖),smul_eq_mul,← mul_assoc,
      inv_mul_cancel₀ (by positivity),one_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp [half]
  simp only [he]
  exact hs.2.const_mul _

theorem half_value (hi : Integrable fun x : Fin 4 → ℝ => g (x 0) (spaceSq x))
    (hh : Integrable (half g) (volume.prod (volume.restrict (Ioi 0)))) :
    ∫ x : Fin 4 → ℝ, g (x 0) (spaceSq x) =
      (4*π) • ∫ p, half g p ∂(volume.prod (volume.restrict (Ioi 0))) := by
  have ha : Integrable fun p : ℝ × (Fin 3 → ℝ) => g p.1 (∑ k, p.2 k^2) :=
    (split_space.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp hi
  have e := split_space.integral_comp' (fun p : ℝ × (Fin 3 → ℝ) => g p.1 (∑ k, p.2 k^2))
  simp only [split_apply] at e
  rw [e]
  change ∫ p : ℝ × (Fin 3 → ℝ), g p.1 (∑ k, p.2 k^2) ∂(volume.prod volume) = _
  rw [integral_prod _ ha,integral_prod _ hh,← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  exact QED.Integration.integral_comp_sum_sq (g a)

/-- The integrand extended by zero to the whole plane. -/
noncomputable def plane (g : ℝ → ℝ → ℂ) : ℝ × ℝ → ℂ := {p | 0 < p.2}.indicator (half g)

theorem upper : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
  measurableSet_lt measurable_const measurable_snd

theorem upper_measure : volume.restrict {p : ℝ × ℝ | 0 < p.2} =
    volume.prod (volume.restrict (Ioi (0:ℝ))) := by
  have h : {p : ℝ × ℝ | 0 < p.2} = univ ×ˢ Ioi (0:ℝ) := by ext; simp
  rw [h,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]

theorem polar_integrable (hh : Integrable (half g) (volume.prod (volume.restrict (Ioi 0)))) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • plane g (polarCoord.symm p)) polarCoord.target := by
  have hf : Integrable (plane g) := by
    rw [plane,integrable_indicator_iff upper,IntegrableOn,upper_measure]
    exact hh
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 • plane g (polarCoord.symm p))
      (volume.restrict polarCoord.target) := by
    refine measurable_fst.aestronglyMeasurable.smul ?_
    have hq : QuasiMeasurePreserving polarCoord.symm
        (volume.restrict polarCoord.target) volume := by
      refine ⟨continuous_polarCoord_symm.measurable,?_⟩
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      rw [Measure.map_apply continuous_polarCoord_symm.measurable hs]
      have h := lintegral_comp_polarCoord_symm (s.indicator fun _ => 1)
      rw [lintegral_indicator hs,setLIntegral_one,h0] at h
      have hz := (lintegral_eq_zero_iff' (by
        refine Measurable.aemeasurable ?_
        exact (ENNReal.measurable_ofReal.comp measurable_fst).smul
          ((measurable_const.indicator hs).comp continuous_polarCoord_symm.measurable))).mp h
      rw [Filter.EventuallyEq,ae_restrict_iff' polarCoord.open_target.measurableSet] at hz
      rw [Measure.restrict_apply (continuous_polarCoord_symm.measurable hs)]
      refine measure_mono_null (fun p hp => ?_) (ae_iff.mp hz)
      simp only [mem_ofPred_eq,Classical.not_imp]
      refine ⟨hp.2,?_⟩
      have h1 : 0 < p.1 := by
        have := hp.2
        rw [polarCoord_target] at this
        exact this.1
      have h2 : polarCoord.symm p ∈ s := hp.1
      simpa [h1] using h2
    exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  refine ⟨hm,?_⟩
  have h := lintegral_comp_polarCoord_symm (fun p => ‖plane g p‖ₑ)
  have hb := hf.2
  rw [HasFiniteIntegral,← h] at hb
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (le_of_eq ?_) hb
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
  rw [polarCoord_target] at hp
  have h1 : 0 < p.1 := hp.1
  simp only [enorm_smul,smul_eq_mul]
  rw [Real.enorm_of_nonneg h1.le]

/-- **Polar coordinates about the energy axis.** -/
theorem polar_four (hg : Measurable (uncurry g))
    (hi : Integrable fun x : Fin 4 → ℝ => g (x 0) (spaceSq x)) :
    ∫ x : Fin 4 → ℝ, g (x 0) (spaceSq x) =
      (4*π) • ∫ r in Ioi (0:ℝ), r^3 • ∫ t in (0:ℝ)..π,
        (sin t^2) • g (r*cos t) (r^2*sin t^2) := by
  have hh := half_integrable hg hi
  rw [half_value hi hh]
  refine congrArg ((4*π) • ·) ?_
  rw [← upper_measure,← integral_indicator upper]
  change ∫ p, plane g p = _
  rw [← integral_comp_polarCoord_symm]
  have hp := polar_integrable hh
  rw [polarCoord_target] at hp ⊢
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hp
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod _ hp]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  rw [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo,← integral_smul]
  have hs : Ioo (0:ℝ) π = Ioo (-π) π ∩ Ioo 0 π := by
    rw [Ioo_inter_Ioo,max_eq_right (by linarith [pi_pos]),min_self]
  rw [hs,← setIntegral_indicator measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [plane,polarCoord_symm_apply]
  by_cases h0 : t ∈ Ioo 0 π
  · have hp : 0 < r*sin t := mul_pos hr' (sin_pos_of_mem_Ioo h0)
    rw [indicator_of_mem h0,
      indicator_of_mem (show (r*cos t,r*sin t) ∈ {p : ℝ × ℝ | 0 < p.2} from hp)]
    simp only [half,smul_smul,mul_pow]
    congr 1
    ring
  · have hp : ¬ 0 < r*sin t := by
      have : t ≤ 0 := by
        by_contra hh
        exact h0 ⟨not_le.mp hh,ht.2⟩
      have := sin_nonpos_of_nonpos_of_neg_pi_le this ht.1.le
      nlinarith
    rw [indicator_of_notMem h0,indicator_of_notMem (show (r*cos t,r*sin t) ∉ _ from hp),smul_zero]

end QED.FourLoop.Shares
end
