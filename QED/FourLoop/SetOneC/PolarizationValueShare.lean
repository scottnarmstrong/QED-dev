/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValuePairing
public import QED.FourLoop.Shares.PhotonShare

/-!
# The mass counterterm of the dressed photon in terms of the density of the massive photon

The on-shell mass counterterm is a functional of the inner photon: the integral of the photon
factor over the half line `K ≥ x² / (1 - x)` with weight `1 + x`. For a photon of squared mass `u`
its density is `sigma`, and for the photon with one electron pair of squared mass `T` its value is
`Solitary.valueShift`. The pairing of `PolarizationValuePairing` relates the two.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel
open QED.TwoLoop.UnitVPLink (photonD photonVar photonVar_nonneg)
open QED.ChainProof.SetCRegDisp (vpPhotonT photonTail shellArg seShellVal)
open QED.ChainPilot.Marked.Coil.Panel
open QED.GradedProof.RPi4 (sigma)
open scoped Real

namespace QED.FourLoop.DressedLoop.PolarizationValue

noncomputable section

/-- The parameters `(x, t)` of the mass counterterm. -/
def shellMeasure : Measure (ℝ × ℝ) := (volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioi 0))

instance : SFinite shellMeasure := by unfold shellMeasure; infer_instance

def shellWeight (p : ℝ × ℝ) : ℂ := ((1 + p.1 : ℝ) : ℂ)

/-- The squared photon momentum, in units of the squared mass. -/
def shellHeight (p : ℝ × ℝ) : ℝ := max 0 (photonVar p.1 + p.2)

theorem measurable_shellHeight : Measurable shellHeight := by
  unfold shellHeight photonVar
  fun_prop

theorem shell_ae : ∀ᵐ p ∂shellMeasure, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioi (0 : ℝ) := by
  rw [shellMeasure, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)

theorem shellHeight_eq {p : ℝ × ℝ} (h : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioi (0 : ℝ)) :
    shellHeight p = photonVar p.1 + p.2 :=
  max_eq_right (add_nonneg (photonVar_nonneg ⟨h.1.1.le, h.1.2.le⟩) (le_of_lt h.2))

/-- **The mass counterterm is a functional of the inner photon.** -/
theorem shell_weighs :
    Weighs shellMeasure shellWeight (fun p => (shellHeight p : ℂ)) shellHeight 1 where
  nonneg p := le_max_left _ _
  low p u hu := by
    rw [one_mul, ← Complex.ofReal_add, Complex.norm_real]
    exact le_abs_self _
  int := by
    have h₁ : Integrable (fun x : ℝ => 1 + x) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ((continuous_const.add continuous_id).integrableOn_Icc (a := 0) (b := 1)).mono_set
        Ioo_subset_Icc_self
    have h₂ : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) (volume.restrict (Ioi (0 : ℝ))) :=
      integrable_inv_one_add_sq.integrableOn
    refine (h₁.mul_prod h₂).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have := measurable_shellHeight
      unfold shellWeight
      fun_prop
    · filter_upwards [shell_ae] with p hp
      have hv : 0 ≤ photonVar p.1 := photonVar_nonneg ⟨hp.1.1.le, hp.1.2.le⟩
      have hx := hp.1.1
      have ht : 0 < p.2 := hp.2
      have hx1 : 0 ≤ 1 + p.1 := by linarith
      rw [shellHeight_eq hp, Real.norm_of_nonneg (by positivity), shellWeight, Complex.norm_real,
        Real.norm_of_nonneg hx1, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hx1
      nlinarith
  weight := by
    refine Measurable.aestronglyMeasurable ?_
    unfold shellWeight
    fun_prop
  arg := (Complex.measurable_ofReal.comp measurable_shellHeight).aestronglyMeasurable

/-- The half line integral of a squared propagator. -/
theorem half_line {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => ((c + t) ^ 2)⁻¹) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ((c + t) ^ 2)⁻¹ = c⁻¹ := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => -(c + t)⁻¹) ((c + t) ^ 2)⁻¹ t := by
    intro t ht
    have ht : 0 ≤ t := ht
    have h0 : c + t ≠ 0 := by positivity
    refine (((hasDerivAt_id t).const_add c).inv h0).neg.congr_deriv ?_
    simp only [id, one_div, neg_div, neg_neg]
  have hl : Tendsto (fun t : ℝ => -(c + t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop c tendsto_id)).neg
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ ((c + t) ^ 2)⁻¹ := fun t _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  simp

/-- **The density of the mass counterterm** is the functional at `1 / (z + u)²`. -/
theorem sigma_eq (e : ℝ) {m u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    ((sigma e m (m ^ 2 * u) : ℝ) : ℂ) = ((-(e ^ 2 / (8 * π ^ 2 * m ^ 2)) : ℝ) : ℂ) *
      square shellMeasure shellWeight (fun p => (shellHeight p : ℂ)) u := by
  have hi := shell_weighs.square_int hu
  have he : square shellMeasure shellWeight (fun p => (shellHeight p : ℂ)) u =
      ∫ x in Ioo (0 : ℝ) 1, (((1 - x ^ 2) / (x ^ 2 + (1 - x) * u) : ℝ) : ℂ) := by
    unfold square
    unfold shellMeasure at hi ⊢
    rw [integral_prod _ hi]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have hv : 0 ≤ photonVar x := photonVar_nonneg ⟨hx.1.le, hx.2.le⟩
    have hc : 0 < photonVar x + u := by linarith
    have hr : (∫ t in Ioi (0 : ℝ), shellWeight (x, t) * (((shellHeight (x, t) : ℂ) + u) ^ 2)⁻¹) =
        ∫ t in Ioi (0 : ℝ), (((1 + x) * ((photonVar x + u + t) ^ 2)⁻¹ : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [shellHeight_eq ⟨hx, ht⟩, shellWeight]
      push_cast
      ring
    rw [hr, integral_complex_ofReal, integral_const_mul, (half_line hc).2]
    congr 1
    rw [photonVar]
    field_simp
    ring
  rw [he, integral_complex_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [sigma, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have hd : x ^ 2 + (1 - x) * u ≠ 0 := by have := hx.1; positivity
  have hd' : x ^ 2 * m ^ 2 + (1 - x) * (m ^ 2 * u) = m ^ 2 * (x ^ 2 + (1 - x) * u) := by ring
  rw [hd']
  field_simp

/-- The photon function with one pair, in units of the squared mass. -/
theorem photon_unit {m mγ Λ T K : ℝ} (hm : 0 < m) (hγ : 0 < mγ) (hΛ : 0 < Λ) (hT : 0 < T)
    (hK : 0 ≤ K) : m ^ 2 * vpPhotonT m mγ Λ T (m ^ 2 * K) =
      ((Λ ^ 2 / m ^ 2) / (K + Λ ^ 2 / m ^ 2) - (mγ ^ 2 / m ^ 2) / (K + mγ ^ 2 / m ^ 2)) ^ 2 /
        (K + T) := by
  have h1 : m ^ 2 * K + mγ ^ 2 ≠ 0 := by positivity
  have h2 : m ^ 2 * K + Λ ^ 2 ≠ 0 := by positivity
  have h3 : m ^ 2 * K + T * m ^ 2 ≠ 0 := by positivity
  have h3' : K + T ≠ 0 := by positivity
  have h4 : K + Λ ^ 2 / m ^ 2 ≠ 0 := by positivity
  have h5 : K + mγ ^ 2 / m ^ 2 ≠ 0 := by positivity
  have h6 : K * m ^ 2 + mγ ^ 2 ≠ 0 := by positivity
  have h7 : K * m ^ 2 + Λ ^ 2 ≠ 0 := by positivity
  unfold vpPhotonT photonD
  field_simp
  ring

/-- **The mass counterterm of the photon with one pair** is the pairing with the density of the mass
counterterm. -/
theorem valueShift_eq {P : Params} (hp : OrderNine.Regulated P) {T : ℝ} (hT : 0 < T) :
    ((Solitary.valueShift P T : ℝ) : ℂ) =
      pairingC (cube shellMeasure shellWeight (fun p => (shellHeight p : ℂ)))
        (P.mγ ^ 2 / P.m ^ 2) (P.Λ ^ 2 / P.m ^ 2) T := by
  have hm := hp.hm
  have hγ := hp.hγ
  have hΛ := hp.hΛ
  have hm2 : 0 < P.m ^ 2 := by positivity
  obtain ⟨hi, he⟩ := shell_weighs.pairing (a := P.mγ ^ 2 / P.m ^ 2) (b := P.Λ ^ 2 / P.m ^ 2)
    (by positivity) (by positivity) hT
  rw [← he]
  unfold shellMeasure at hi ⊢
  rw [integral_prod _ hi, Solitary.valueShift, seShellVal,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hv : 0 ≤ photonVar x := photonVar_nonneg ⟨hx.1.le, hx.2.le⟩
  have hs : photonTail (vpPhotonT P.m P.mγ P.Λ T) (shellArg P.m x) =
      ∫ t in Ioi (0 : ℝ), P.m ^ 2 * vpPhotonT P.m P.mγ P.Λ T (P.m ^ 2 * (photonVar x + t)) := by
    have h := integral_comp_mul_left_Ioi
      (fun t => vpPhotonT P.m P.mγ P.Λ T (shellArg P.m x + t)) 0 hm2
    rw [mul_zero] at h
    rw [photonTail, integral_const_mul]
    have h' : ∫ t in Ioi (0 : ℝ), vpPhotonT P.m P.mγ P.Λ T (P.m ^ 2 * (photonVar x + t)) =
        ∫ t in Ioi (0 : ℝ), vpPhotonT P.m P.mγ P.Λ T (shellArg P.m x + P.m ^ 2 * t) := by
      simp only [shellArg, mul_add]
    rw [h', h, smul_eq_mul, mul_inv_cancel_left₀ hm2.ne']
  rw [show Ports.Balance.single P T = vpPhotonT P.m P.mγ P.Λ T from rfl, hs, ← integral_const_mul,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [photon_unit hm hγ hΛ hT (add_nonneg hv (le_of_lt ht)), shellHeight_eq ⟨hx, ht⟩, shellWeight]
  push_cast
  ring

end

end QED.FourLoop.DressedLoop.PolarizationValue

end
