/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Averages of dilations

* `hasVal_avg`: if `g` has the value `v`, then `x ↦ ∫ w(u) (T_{μ,u} g) x du` has the value
  `v ∫ w`.
* `hasVal_of_hasDerivAt`: if `u ^ (-σ) T_{μ,u} g` has the derivative `u ^ (-σ - 1) T_{μ,u} g'`
  with `σ ≠ 0`, and `g'` has the value `v`, then `g` has the value `-v / σ`.
-/

public section

open MeasureTheory Set

namespace QED.DimReg.DilVal

variable {ι : Type*} [Fintype ι] {g g' : (ι → ℝ) → ℂ} {v : ℂ}

/-- The average commutes with the operators. -/
theorem app_avg {w : ℝ → ℝ} (μ : ι → ℤ)
    (hp : ∀ x ∈ orth ι, IntegrableOn (fun u => (w u : ℂ) * dil μ u g x) (Ioi 0))
    (A : List (Dil ι)) : ∀ x ∈ orth ι,
      IntegrableOn (fun u => (w u : ℂ) * dil μ u (app A g) x) (Ioi 0) ∧
        app A (fun x => ∫ u in Ioi 0, (w u : ℂ) * dil μ u g x) x =
          ∫ u in Ioi 0, (w u : ℂ) * dil μ u (app A g) x := by
  induction A with
  | nil => exact fun x hx => ⟨hp x hx, rfl⟩
  | cons p A ih =>
    intro x hx
    obtain ⟨h1, h1'⟩ := ih x hx
    obtain ⟨h2, h2'⟩ := ih _ ((scale_mem_orth p.μ p.pos).2 hx)
    have he : ∀ u, (w u : ℂ) * dil μ u (app (p :: A) g) x =
        (p.t : ℂ) ^ (∑ i, p.μ i) * ((w u : ℂ) * dil μ u (app A g) fun i => p.t ^ p.μ i * x i) -
          p.c * ((w u : ℂ) * dil μ u (app A g) x) := fun u => by
      simp only [app, dil, mul_left_comm]
      ring
    simp only [he]
    have h3 := Integrable.const_mul h2 ((p.t : ℂ) ^ (∑ i, p.μ i))
    have h4 := Integrable.const_mul h1 p.c
    refine ⟨Integrable.sub h3 h4, ?_⟩
    rw [integral_sub h3 h4, integral_const_mul, integral_const_mul, ← h1', ← h2']
    simp only [app, dil]

theorem continuousOn_dil_prod (μ : ι → ℤ) (hg : ContinuousOn g (orth ι)) :
    ContinuousOn (fun p : ℝ × (ι → ℝ) => dil μ p.1 g p.2) (Ioi 0 ×ˢ orth ι) := by
  have h0 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ orth ι, p.1 ≠ 0 := fun p hp => (mem_prod.1 hp).1.out.ne'
  refine ContinuousOn.mul ?_ (hg.comp ?_ fun p hp => ?_)
  · exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.zpow₀ _
      fun p hp => Or.inl (Complex.ofReal_ne_zero.2 (h0 p hp))
  · exact continuousOn_pi.2 fun i => (continuousOn_fst.zpow₀ _ fun p hp => Or.inl (h0 p hp)).mul
      ((continuous_apply i).comp continuous_snd).continuousOn
  · exact (scale_mem_orth μ (mem_prod.1 hp).1).2 (mem_prod.1 hp).2

theorem integral_norm_dil (μ : ι → ℤ) {t : ℝ} (ht : 0 < t) (g : (ι → ℝ) → ℂ) :
    ∫ x in orth ι, ‖dil μ t g x‖ = ∫ x in orth ι, ‖g x‖ := by
  have h := integral_dil μ ht fun x => (‖g x‖ : ℂ)
  have he : dil μ t (fun x => (‖g x‖ : ℂ)) = fun x => (‖dil μ t g x‖ : ℂ) := by
    funext x
    simp only [dil, norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    push_cast
    rfl
  simp only [he, integral_complex_ofReal] at h
  exact_mod_cast h

/-- **An average of dilations** with weight `w` multiplies the value by `∫ w`. -/
theorem hasVal_avg {w : ℝ → ℝ} (μ : ι → ℤ) (hw : IntegrableOn w (Ioi 0))
    (hg : ContinuousOn g (orth ι))
    (hp : ∀ x ∈ orth ι, IntegrableOn (fun u => (w u : ℂ) * dil μ u g x) (Ioi 0))
    (h : HasVal g v) :
    HasVal (fun x => ∫ u in Ioi 0, (w u : ℂ) * dil μ u g x)
      ((∫ u in Ioi 0, w u : ℝ) * v) := by
  obtain ⟨A, hA, hv⟩ := h
  have hF : Integrable (fun p : ℝ × (ι → ℝ) => (w p.1 : ℂ) * dil μ p.1 (app A g) p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (orth ι))) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × (ι → ℝ) => (w p.1 : ℂ) * dil μ p.1 (app A g) p.2)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (orth ι))) := by
      refine AEStronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.1.comp_fst) ?_
      rw [Measure.prod_restrict]
      exact (continuousOn_dil_prod μ (continuousOn_app A hg)).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_orth)
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact Integrable.const_mul (integrableOn_dil μ hu hA) _
    · refine (hw.norm.mul_const (∫ x in orth ι, ‖app A g x‖)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simp only [norm_mul, Complex.norm_real, integral_const_mul, integral_norm_dil μ hu]
  refine ⟨A, ?_, ?_⟩
  · exact IntegrableOn.congr_fun hF.integral_prod_right
      (fun x hx => (app_avg μ hp A x hx).2.symm) measurableSet_orth
  · rw [setIntegral_congr_fun measurableSet_orth fun x hx => (app_avg μ hp A x hx).2,
      ← integral_integral_swap (f := fun u x => (w u : ℂ) * dil μ u (app A g) x) hF]
    have hu : ∀ u ∈ Ioi (0 : ℝ), ∫ x in orth ι, (w u : ℂ) * dil μ u (app A g) x =
        (w u : ℂ) * (fac A * v) := fun u hu => by
      rw [integral_const_mul, integral_dil μ hu, hv]
    rw [setIntegral_congr_fun measurableSet_Ioi hu, integral_mul_const, integral_complex_ofReal]
    ring

/-- **One step of the continuation.** -/
theorem hasVal_of_hasDerivAt (μ : ι → ℤ) {σ : ℝ} (hσ : σ ≠ 0) (hc : ContinuousOn g' (orth ι))
    (hd : ∀ x ∈ orth ι, ∀ u ∈ Icc (1 : ℝ) 2,
      HasDerivAt (fun u : ℝ => ((u ^ (-σ) : ℝ) : ℂ) * dil μ u g x)
        (((u ^ (-σ - 1) : ℝ) : ℂ) * dil μ u g' x) u)
    (h : HasVal g' v) : HasVal g (-v / σ) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hne : (2 : ℝ) ^ σ ≠ 1 := hσ.lt_or_gt.elim
    (fun h0 => (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h0).ne)
    fun h0 => (Real.one_lt_rpow one_lt_two h0).ne'
  let p : Dil ι := ⟨μ, 2, ((2 ^ σ : ℝ) : ℂ), h2, by exact_mod_cast hne⟩
  let w : ℝ → ℝ := (Ioc 1 2).indicator fun u => 2 ^ σ * u ^ (-σ - 1)
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun u hu => one_pos.trans hu.1
  have hw0 : ContinuousOn (fun u : ℝ => u ^ (-σ - 1)) (Icc 1 2) :=
    continuousOn_id.rpow_const fun u hu => Or.inl (one_pos.trans_le hu.1).ne'
  have hw : IntegrableOn w (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 ((continuousOn_const.mul hw0).integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self)).integrableOn
  have hcx : ∀ x ∈ orth ι, ContinuousOn (fun u : ℝ => ((u ^ (-σ - 1) : ℝ) : ℂ) * dil μ u g' x)
      (Icc 1 2) := fun x hx =>
    (Complex.continuous_ofReal.comp_continuousOn hw0).mul
      ((continuousOn_dil_prod μ hc).comp (Continuous.prodMk_left x).continuousOn
        fun u hu => ⟨one_pos.trans_le hu.1, hx⟩)
  have hind : ∀ x u, (w u : ℂ) * dil μ u g' x = (Ioc (1 : ℝ) 2).indicator
      (fun u => ((2 ^ σ : ℝ) : ℂ) * (((u ^ (-σ - 1) : ℝ) : ℂ) * dil μ u g' x)) u := fun x u => by
    by_cases hu : u ∈ Ioc (1 : ℝ) 2
    · simp only [w, indicator_of_mem hu]
      push_cast
      ring
    · simp only [w, indicator_of_notMem hu, Complex.ofReal_zero, zero_mul]
  have hint : ∀ x ∈ orth ι, IntegrableOn
      (fun u => ((2 ^ σ : ℝ) : ℂ) * (((u ^ (-σ - 1) : ℝ) : ℂ) * dil μ u g' x)) (Ioc 1 2) :=
    fun x hx => (continuousOn_const.mul (hcx x hx)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have havg := hasVal_avg μ hw hc (fun x hx => by
    simp only [hind]
    exact ((integrable_indicator_iff measurableSet_Ioc).2 (hint x hx)).integrableOn) h
  have happ : ∀ x ∈ orth ι, ∫ u in Ioi 0, (w u : ℂ) * dil μ u g' x = app [p] g x := fun x hx => by
    simp only [hind]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
      integral_const_mul, ← intervalIntegral.integral_of_le one_le_two,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hd x hx u (by rwa [uIcc_of_le one_le_two] at hu))
        ((hcx x hx).intervalIntegrable_of_Icc one_le_two)]
    have h1 : dil μ 1 g x = g x := by simp [dil]
    have h3 : ((2 ^ σ : ℝ) : ℂ) * ((2 ^ (-σ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add h2]; simp
    simp only [app, p, h1, Real.one_rpow, Complex.ofReal_one, one_mul, mul_sub, ← mul_assoc, h3]
  have hval : (∫ u in Ioi 0, w u : ℝ) = (1 - 2 ^ σ) / -σ := by
    simp only [w]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
      integral_const_mul, ← intervalIntegral.integral_of_le one_le_two,
      integral_rpow (Or.inr ⟨by contrapose! hσ; linarith, by simp⟩)]
    have h3 : (2 : ℝ) ^ σ * 2 ^ (-σ) = 1 := by rw [← Real.rpow_add h2]; simp
    rw [show -σ - 1 + 1 = -σ by ring, Real.one_rpow, ← mul_div_assoc, mul_sub, h3, mul_one]
  have := (havg.congr happ).of_sub_dil p
  convert this using 1
  have h1 : (1 : ℂ) - ((2 ^ σ : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne.symm)
  have h4 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  rw [hval]
  simp only [p]
  push_cast at h1 ⊢
  field_simp

end QED.DimReg.DilVal
