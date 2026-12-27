/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Nested.PhotonParameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Photon parameters of regulated Euclidean photons

The difference of the two photon denominators is the integral of `exp (-a c)` against the
nonnegative weight `photonWeight`. So an absolutely convergent momentum integral with regulated
photons is an integral over the photon parameters of momentum integrals with Gaussian photons
(`weight_swap`, `one_photon`, `two_photons`).
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.FourLoop.Nested

namespace QED.FourLoop.QuenchedLoop.Euclid

noncomputable section

/-- The regulated photon at the squared Euclidean momentum `c`, in units of the electron mass. -/
def softPhoton (X : Params) (c : ℝ) : ℝ :=
  (c + X.mγ ^ 2 / X.m ^ 2)⁻¹ - (c + X.Λ ^ 2 / X.m ^ 2)⁻¹

theorem photonWeight_nonneg {X : Params} (hm : 0 < X.m) (h0 : 0 < X.mγ) (h : X.mγ ≤ X.Λ) {a : ℝ}
    (ha : 0 < a) : 0 ≤ photonWeight X a := by
  have h1 : X.mγ ^ 2 / X.m ^ 2 ≤ X.Λ ^ 2 / X.m ^ 2 := by gcongr
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))

theorem continuous_photonWeight (X : Params) : Continuous (photonWeight X) := by
  unfold photonWeight
  fun_prop

theorem photon_integral {X : Params} (hm : 0 < X.m) (h0 : 0 < X.mγ) (h1 : 0 < X.Λ) {c : ℝ}
    (hc : 0 ≤ c) : IntegrableOn (fun a => photonWeight X a * Real.exp (-(a * c))) (Ioi 0) ∧
      ∫ a in Ioi 0, photonWeight X a * Real.exp (-(a * c)) = softPhoton X c := by
  have key (b : ℝ) (hb : 0 < b) : IntegrableOn (fun a => Real.exp (-(c + b) * a)) (Ioi 0) ∧
      ∫ a in Ioi 0, Real.exp (-(c + b) * a) = (c + b)⁻¹ := by
    have hn : -(c + b) < 0 := by linarith
    refine ⟨integrableOn_exp_mul_Ioi hn 0, ?_⟩
    rw [integral_exp_mul_Ioi hn 0, mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, one_div]
  obtain ⟨i1, e1⟩ := key (X.mγ ^ 2 / X.m ^ 2) (by positivity)
  obtain ⟨i2, e2⟩ := key (X.Λ ^ 2 / X.m ^ 2) (by positivity)
  have h : (fun a => photonWeight X a * Real.exp (-(a * c))) = fun a =>
      Real.exp (-(c + X.mγ ^ 2 / X.m ^ 2) * a) - Real.exp (-(c + X.Λ ^ 2 / X.m ^ 2) * a) := by
    funext a
    rw [photonWeight, sub_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  rw [h]
  exact ⟨i1.sub i2, by rw [integral_sub i1 i2, e1, e2, softPhoton]⟩

variable {T Z : Type*} [MeasurableSpace T] [MeasurableSpace Z] {μ : Measure T} {ν : Measure Z}
  [SFinite μ] [SFinite ν]

/-- **Interchange of the parameters and the momenta.** If a factor `Φ` of an integrable function is
the integral of a nonnegative weight, then the weight can be integrated last. -/
theorem weight_swap {W : T → Z → ℝ} {Φ : Z → ℝ} {F : Z → ℂ}
    (hm : AEStronglyMeasurable (fun p : T × Z => W p.1 p.2) (μ.prod ν))
    (h0 : ∀ z, ∀ᵐ t ∂μ, 0 ≤ W t z) (hi : ∀ z, Integrable (fun t => W t z) μ)
    (hΦ : ∀ z, ∫ t, W t z ∂μ = Φ z) (hF : AEStronglyMeasurable F ν)
    (h : Integrable (fun z => (Φ z : ℂ) * F z) ν) :
    Integrable (fun p : T × Z => (W p.1 p.2 : ℂ) * F p.2) (μ.prod ν) ∧
      ∫ z, (Φ z : ℂ) * F z ∂ν = ∫ t, ∫ z, (W t z : ℂ) * F z ∂ν ∂μ := by
  have hM : AEStronglyMeasurable (fun p : T × Z => (W p.1 p.2 : ℂ) * F p.2) (μ.prod ν) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul hF.comp_snd
  have hI : Integrable (fun p : T × Z => (W p.1 p.2 : ℂ) * F p.2) (μ.prod ν) := by
    refine (integrable_prod_iff' hM).mpr ⟨ae_of_all _ fun z =>
      (Complex.ofRealCLM.integrable_comp (hi z)).mul_const (F z), ?_⟩
    refine h.norm.congr (ae_of_all _ fun z => ?_)
    have e : ∫ t, ‖(W t z : ℂ) * F z‖ ∂μ = Φ z * ‖F z‖ := by
      rw [← hΦ z, ← integral_mul_const]
      refine integral_congr_ae ((h0 z).mono fun t ht => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    have hp : 0 ≤ Φ z := by rw [← hΦ z]; exact integral_nonneg_of_ae (h0 z)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp] at e ⊢
    exact e.symm
  refine ⟨hI, ?_⟩
  rw [integral_integral_swap hI]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [integral_mul_const, integral_complex_ofReal, hΦ z]

section Photons
variable {X : Params} {F : Z → ℂ} {c d : Z → ℝ}

/-- One regulated photon as an integral over its parameter. -/
theorem one_photon (hm : 0 < X.m) (h0 : 0 < X.mγ) (h1 : X.mγ < X.Λ) (hc : Measurable c)
    (c0 : ∀ z, 0 ≤ c z) (hF : AEStronglyMeasurable F ν)
    (h : Integrable (fun z => (softPhoton X (c z) : ℂ) * F z) ν) :
    Integrable (fun p : ℝ × Z => ((photonWeight X p.1 * Real.exp (-(p.1 * c p.2)) : ℝ) : ℂ) *
      F p.2) ((volume.restrict (Ioi 0)).prod ν) ∧
      ∫ z, (softPhoton X (c z) : ℂ) * F z ∂ν = ∫ a in Ioi 0,
        ∫ z, ((photonWeight X a * Real.exp (-(a * c z)) : ℝ) : ℂ) * F z ∂ν := by
  have hw := (continuous_photonWeight X).measurable
  refine weight_swap (W := fun a z => photonWeight X a * Real.exp (-(a * c z)))
    (by fun_prop) (fun z => ?_) (fun z => (photon_integral hm h0 (h0.trans h1) (c0 z)).1)
    (fun z => (photon_integral hm h0 (h0.trans h1) (c0 z)).2) hF h
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  exact mul_nonneg (photonWeight_nonneg hm h0 h1.le ha) (Real.exp_nonneg _)

/-- The weight of two photons. -/
def pairWeight (X : Params) (t : ℝ × ℝ) : ℝ := photonWeight X t.1 * photonWeight X t.2

/-- Two regulated photons as an integral over their parameters. -/
theorem two_photons (hm : 0 < X.m) (h0 : 0 < X.mγ) (h1 : X.mγ < X.Λ) (hc : Measurable c)
    (hd : Measurable d) (c0 : ∀ z, 0 ≤ c z) (d0 : ∀ z, 0 ≤ d z) (hF : AEStronglyMeasurable F ν)
    (h : Integrable (fun z => ((softPhoton X (c z) * softPhoton X (d z) : ℝ) : ℂ) * F z) ν) :
    Integrable (fun p : (ℝ × ℝ) × Z => ((pairWeight X p.1 *
      Real.exp (-(p.1.1 * c p.2 + p.1.2 * d p.2)) : ℝ) : ℂ) * F p.2)
        ((volume.restrict quadrant).prod ν) ∧
      ∫ z, ((softPhoton X (c z) * softPhoton X (d z) : ℝ) : ℂ) * F z ∂ν = ∫ t in quadrant,
        ∫ z, ((pairWeight X t * Real.exp (-(t.1 * c z + t.2 * d z)) : ℝ) : ℂ) * F z ∂ν := by
  have hw := (continuous_photonWeight X).measurable
  have hq : (volume.restrict quadrant : Measure (ℝ × ℝ)) =
      (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) := by
    rw [Measure.prod_restrict]; rfl
  have hs (t : ℝ × ℝ) (z : Z) : pairWeight X t * Real.exp (-(t.1 * c z + t.2 * d z)) =
      (photonWeight X t.1 * Real.exp (-(t.1 * c z))) *
        (photonWeight X t.2 * Real.exp (-(t.2 * d z))) := by
    rw [pairWeight, neg_add, Real.exp_add]; ring
  have hC (z : Z) := photon_integral hm h0 (h0.trans h1) (c0 z)
  have hD (z : Z) := photon_integral hm h0 (h0.trans h1) (d0 z)
  refine weight_swap (W := fun t z => pairWeight X t * Real.exp (-(t.1 * c z + t.2 * d z)))
    (by unfold pairWeight; fun_prop) (fun z => ?_) (fun z => ?_) (fun z => ?_) hF h
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with t ht
    exact mul_nonneg (mul_nonneg (photonWeight_nonneg hm h0 h1.le ht.1)
      (photonWeight_nonneg hm h0 h1.le ht.2)) (Real.exp_nonneg _)
  · simp only [hs, hq]
    exact (hC z).1.mul_prod (hD z).1
  · simp only [hs, hq]
    rw [integral_prod_mul (fun a => photonWeight X a * Real.exp (-(a * c z)))
      (fun a => photonWeight X a * Real.exp (-(a * d z))), (hC z).2, (hD z).2]

end Photons

end

end QED.FourLoop.QuenchedLoop.Euclid
end
