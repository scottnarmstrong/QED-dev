/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeFormula
public import QED.FourLoop.SetOneC.Decouple
public import QED.FourLoop.Quadrature.CornerChange
public import QED.ChainProof.SetCKValue
public import QED.Frozen.ThreeLoop.PiHatTwo

/-!
# The photon with one electron pair in the Euclidean form

* `integral_bubbleWeight`: the spectral weight of the electron pair, paired with `1 / (L + T)`,
  gives `piHatTwo L / L`.
* `dressedPol_eq_of_integrable`: for `0 < K`, if `eucDensity K L * (piHatTwo L / L)` is integrable
  in `L`, then its integral is `dressedPol K`.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS QED.ThreeLoop
open QED.ChainPilot.Same.Folded (profile mass slow speed mass_pos supported)

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

theorem piHatTwo_eq (L : ℝ) : piHatTwo L = QED.Chain.piHat L := rfl

/-! ### The spectral weight -/

/-- The variable `v` of the bubble as a function of the velocity `w`: `v ^ 4 = 1 - w ^ 2`. -/
def quartic (w : ℝ) : ℝ := √√(1 - w ^ 2)

section Quartic

variable {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1)
include hw

theorem quartic_base : 0 < 1 - w ^ 2 ∧ 1 - w ^ 2 < 1 := by
  constructor <;> nlinarith [hw.1, hw.2]

theorem quartic_pos : 0 < quartic w := Real.sqrt_pos.2 (Real.sqrt_pos.2 (quartic_base hw).1)

omit hw in
theorem quartic_sq : quartic w ^ 2 = √(1 - w ^ 2) := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem quartic_four : quartic w ^ 4 = 1 - w ^ 2 := by
  rw [show quartic w ^ 4 = (quartic w ^ 2) ^ 2 by ring, quartic_sq,
    Real.sq_sqrt (quartic_base hw).1.le]

theorem quartic_mem : quartic w ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨quartic_pos hw, ?_⟩
  by_contra h
  have h1 : (1 : ℝ) ≤ quartic w ^ 4 := one_le_pow₀ (not_lt.1 h)
  rw [quartic_four hw] at h1
  linarith [(quartic_base hw).2]

theorem hasDerivAt_quartic : HasDerivAt quartic (-(w / (2 * quartic w ^ 3))) w := by
  have h0 := (quartic_base hw).1
  have h1 : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (-(2 * w)) w := by
    simpa using (hasDerivAt_pow 2 w).const_sub 1
  refine ((h1.sqrt h0.ne').sqrt (Real.sqrt_pos.2 h0).ne').congr_deriv ?_
  have h2 := quartic_pos hw
  change -(2 * w) / (2 * √(1 - w ^ 2)) / (2 * quartic w) = _
  rw [← quartic_sq]
  field_simp

theorem profile_quartic : profile 1 (quartic w) = w * (1 - w ^ 2 / 3) / 2 := by
  have h : speed 1 (quartic w) = w := by
    rw [speed, quartic_four hw, show 1 - 1 * (1 - w ^ 2) = w ^ 2 by ring, Real.sqrt_sq hw.1.le]
  rw [profile, h, slow]

end Quartic

theorem injOn_quartic : InjOn quartic (Ioo 0 1) := fun x hx y hy h => by
  have h1 : quartic x ^ 4 = quartic y ^ 4 := by rw [h]
  rw [quartic_four hx, quartic_four hy] at h1
  exact (pow_left_inj₀ hx.1.le hy.1.le two_ne_zero).1 (by linarith)

theorem image_quartic : quartic '' Ioo 0 1 = Ioo 0 1 := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact quartic_mem hw
  · intro hv
    have h4 : v ^ 4 < 1 := pow_lt_one₀ hv.1.le hv.2 (by norm_num)
    have h5 : 0 < v ^ 4 := pow_pos hv.1 4
    refine ⟨√(1 - v ^ 4), ⟨Real.sqrt_pos.2 (by linarith), ?_⟩, ?_⟩
    · rw [Real.sqrt_lt' one_pos]
      linarith
    · rw [quartic, Real.sq_sqrt (by linarith), sub_sub_cancel,
        show v ^ 4 = (v ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg v), Real.sqrt_sq hv.1.le]

/-- **The spectral weight of the electron pair paired with a propagator.** -/
theorem integral_bubbleWeight {L : ℝ} (hL : 0 < L) :
    Integrable (fun v => plainWeight v * (L + mass v)⁻¹) QFT.Corner.μ ∧
      ∫ v, plainWeight v * (L + mass v)⁻¹ ∂QFT.Corner.μ = piHatTwo L / L := by
  have den : ∀ w ∈ Icc (0 : ℝ) 1, 0 < L * (1 - w ^ 2) + 4 := fun w hw => by
    have : 0 ≤ 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
    positivity
  have cg : ContinuousOn (fun w : ℝ => w ^ 2 * (1 - w ^ 2 / 3) / (L * (1 - w ^ 2) + 4))
      (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => (den w hw).ne'
  have ig : Integrable (fun w : ℝ => w ^ 2 * (1 - w ^ 2 / 3) / (L * (1 - w ^ 2) + 4))
      QFT.Corner.μ :=
    (cg.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨h1, h2, -⟩ := QFT.Corner.reparam
    (f := fun v => plainWeight v * (L + mass v)⁻¹)
    (fun w hw => (hasDerivAt_quartic hw).hasDerivWithinAt) injOn_quartic image_quartic
    (fun w hw => by
      have h0 := quartic_pos hw
      have hb := (quartic_base hw).1
      have hd := den w (Ioo_subset_Icc_self hw)
      have hm : L + mass (quartic w) = (L * (1 - w ^ 2) + 4) / quartic w ^ 4 := by
        rw [mass, ← quartic_four hw]
        field_simp
      have hw0 := hw.1
      rw [abs_neg, abs_of_pos (by positivity), plainWeight, profile_quartic hw, hm]
      generalize L * (1 - w ^ 2) + 4 = D at hd ⊢
      field_simp
      norm_num) ig
  refine ⟨h1, h2.trans ?_⟩
  rw [piHatTwo_eq, QED.Chain.piHat_eq_spectral (by linarith), ← intervalIntegral.integral_div,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
  have hb := (quartic_base hw).1
  have hd := den w (Ioo_subset_Icc_self hw)
  have hm : L + 4 / (1 - w ^ 2) = (L * (1 - w ^ 2) + 4) / (1 - w ^ 2) := by field_simp
  rw [hm]
  field_simp

/-! ### The exchange of the integrals -/

theorem plainWeight_nonneg {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : 0 ≤ plainWeight v := by
  obtain ⟨h0, h1⟩ := QED.ChainPilot.Same.Folded.speed_range zero_le_one v
  have : 0 ≤ 1 - speed 1 v ^ 2 / 3 := by nlinarith
  have hv0 := hv.1
  unfold plainWeight profile slow
  positivity

/-- `piHatTwo L / L` is at least `(4/15) / (L + 4)`. -/
theorem piHatTwo_div_ge {L : ℝ} (hL : 0 < L) : 4 / 15 * (L + 4)⁻¹ ≤ piHatTwo L / L := by
  rw [le_div_iff₀ hL, piHatTwo_eq]
  refine le_trans (le_of_eq ?_) (QED.ChainProof.SetCK.piHat_ge_div hL.le)
  ring

/-- The density is measurable in the squared photon momentum. -/
theorem aestronglyMeasurable_eucDensity {K : ℝ} (hK : 0 ≤ K) :
    AEStronglyMeasurable (eucDensity K) (volume.restrict (Ioi 0)) := by
  have h := (unitDensity_stieltjes hK one_pos).1.aestronglyMeasurable
  have h' : AEStronglyMeasurable (fun L : ℝ => (L + 1) ^ 2) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun L : ℝ => (L + 1) ^ 2).aestronglyMeasurable
  refine (h.mul h').congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  have : L + 1 ≠ 0 := by linarith [show (0 : ℝ) < L from hL]
  simp only [Pi.mul_apply]
  field_simp

section Exchange

variable {K : ℝ} (hK : 0 ≤ K)
  (hi : IntegrableOn (fun L => eucDensity K L * (piHatTwo L / L)) (Ioi 0))
include hK hi

theorem integrableOn_eucDensity_inv {M : ℝ} (hM : 4 ≤ M) :
    IntegrableOn (fun L => eucDensity K L * (L + M)⁻¹) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun L : ℝ => (L + M)⁻¹) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Measurable fun L : ℝ => (L + M)⁻¹).aestronglyMeasurable
  refine Integrable.mono' (hi.norm.const_mul (15 / 4))
    ((aestronglyMeasurable_eucDensity hK).mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  have hL0 : (0 : ℝ) < L := hL
  have h1 := piHatTwo_div_ge hL0
  have h2 : (L + M)⁻¹ ≤ (L + 4)⁻¹ := by gcongr
  have h3 : 0 ≤ (L + M)⁻¹ := by positivity
  have h4 : 0 ≤ (L + 4)⁻¹ := by positivity
  have h5 : 0 ≤ piHatTwo L / L := by linarith
  rw [norm_mul, Real.norm_of_nonneg h3, norm_mul (eucDensity K L) (piHatTwo L / L),
    Real.norm_of_nonneg h5]
  have := mul_le_mul_of_nonneg_left (h2.trans (by linarith : (L + 4)⁻¹ ≤ 15 / 4 * (piHatTwo L / L)))
    (norm_nonneg (eucDensity K L))
  linarith

/-- The tail integral of the density in the photon mass. -/
theorem integral_unitDensity_tail {M : ℝ} (hM : 4 ≤ M) :
    ∫ u in Ioi M, unitDensity K u = ∫ L in Ioi 0, eucDensity K L * (L + M)⁻¹ := by
  have hM0 : 0 < M := by linarith
  have hj := integrableOn_eucDensity_inv hK hi hM
  have hme := aestronglyMeasurable_eucDensity hK
  have sl : ∀ L : ℝ, 0 < L → IntegrableOn (fun u => ((L + u) ^ 2)⁻¹) (Ioi M) ∧
      ∫ u in Ioi M, ((L + u) ^ 2)⁻¹ = (L + M)⁻¹ := fun L hL => by
    have h := integral_inv_sq (c := M) (u := L) (by linarith)
    simpa only [add_comm L] using h
  have hp : Integrable (Function.uncurry fun L u => eucDensity K L * ((L + u) ^ 2)⁻¹)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi M))) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun L u => eucDensity K L * ((L + u) ^ 2)⁻¹)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi M))) :=
      hme.comp_fst.mul
        (by fun_prop : Measurable fun p : ℝ × ℝ => ((p.1 + p.2) ^ 2)⁻¹).aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
      exact (sl L hL).1.const_mul (eucDensity K L)
    · refine hj.norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
      have hL0 : (0 : ℝ) < L := hL
      have h3 : 0 ≤ (L + M)⁻¹ := by positivity
      have e : ∀ u, ‖Function.uncurry (fun L u => eucDensity K L * ((L + u) ^ 2)⁻¹) (L, u)‖ =
          ‖eucDensity K L‖ * ((L + u) ^ 2)⁻¹ := fun u => by
        have : 0 ≤ ((L + u) ^ 2)⁻¹ := by positivity
        rw [Function.uncurry_apply_pair, norm_mul, Real.norm_of_nonneg this]
      simp only [e]
      rw [integral_const_mul, (sl L hL0).2, norm_mul, Real.norm_of_nonneg h3]
  have h1 : ∫ u in Ioi M, unitDensity K u =
      ∫ u in Ioi M, ∫ L in Ioi 0, eucDensity K L * ((L + u) ^ 2)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu =>
      (unitDensity_stieltjes hK (hM0.trans hu)).2
  rw [h1, ← integral_integral_swap hp]
  refine setIntegral_congr_fun measurableSet_Ioi fun L hL => ?_
  rw [integral_const_mul, (sl L hL).2]

/-- **The dressed polarization as an integral over the squared photon momentum.** -/
theorem dressedPol_eq_of_integrable :
    dressedPol K = ∫ L in Ioi 0, eucDensity K L * (piHatTwo L / L) := by
  have hme := aestronglyMeasurable_eucDensity hK
  have hmm : Measurable mass := by
    unfold mass
    fun_prop
  have hp : Integrable (Function.uncurry fun L v =>
      eucDensity K L * (plainWeight v * (L + mass v)⁻¹))
      ((volume.restrict (Ioi 0)).prod QFT.Corner.μ) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun L v =>
        eucDensity K L * (plainWeight v * (L + mass v)⁻¹))
        ((volume.restrict (Ioi 0)).prod QFT.Corner.μ) :=
      hme.comp_fst.mul ((plainWeight_measurable.comp measurable_snd).mul
        (measurable_fst.add (hmm.comp measurable_snd)).inv).aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
      exact (integral_bubbleWeight hL).1.const_mul (eucDensity K L)
    · refine hi.norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
      have hL0 : (0 : ℝ) < L := hL
      have h0 : 0 ≤ piHatTwo L / L := le_trans (by positivity) (piHatTwo_div_ge hL0)
      have e : ∫ v, ‖Function.uncurry (fun L v =>
          eucDensity K L * (plainWeight v * (L + mass v)⁻¹)) (L, v)‖ ∂QFT.Corner.μ =
          ∫ v, ‖eucDensity K L‖ * (plainWeight v * (L + mass v)⁻¹) ∂QFT.Corner.μ := by
        refine integral_congr_ae ?_
        filter_upwards [QFT.Corner.inside] with v hv
        have h1 := mass_pos hv
        have h2 : 0 ≤ plainWeight v * (L + mass v)⁻¹ :=
          mul_nonneg (plainWeight_nonneg hv) (by positivity)
        rw [Function.uncurry_apply_pair, norm_mul, Real.norm_of_nonneg h2]
      rw [e, integral_const_mul, (integral_bubbleWeight hL0).2, norm_mul, Real.norm_of_nonneg h0]
  have h1 : dressedPol K =
      ∫ v, (∫ L in Ioi 0, eucDensity K L * (plainWeight v * (L + mass v)⁻¹)) ∂QFT.Corner.μ := by
    refine integral_congr_ae ?_
    filter_upwards [QFT.Corner.inside] with v hv
    rw [integral_unitDensity_tail hK hi (supported hv), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun L => ?_)
    simp only [plainWeight]
    ring
  rw [h1, ← integral_integral_swap hp]
  refine setIntegral_congr_fun measurableSet_Ioi fun L hL => ?_
  rw [integral_const_mul, (integral_bubbleWeight hL).2]

end Exchange

/-- **The dressed polarization in the kernel** `T`, if the integral converges absolutely. The
convergence is proved as `integrableOn_kernel` in BridgeCoefficient.lean, with `kernel_decay` in
BridgeDecay.lean. -/
theorem dressedPol_eq_kernel {K : ℝ} (hK : 0 < K)
    (hi : IntegrableOn (fun L => piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L))
      (Ioi 0)) :
    dressedPol K =
      -(1 / 48) * ∫ L in Ioi 0, piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L) := by
  have e : ∀ L ∈ Ioi (0 : ℝ),
      -(1 / 48) * (piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L)) =
      eucDensity K L * (piHatTwo L / L) := fun L hL => by
    have hL0 : (0 : ℝ) < L := hL
    rw [eucDensity_eq hK hL0]
    field_simp
  have hi' : IntegrableOn (fun L => eucDensity K L * (piHatTwo L / L)) (Ioi 0) :=
    IntegrableOn.congr_fun (hi.const_mul (-(1 / 48))) e measurableSet_Ioi
  rw [dressedPol_eq_of_integrable hK.le hi', ← integral_const_mul]
  exact (setIntegral_congr_fun measurableSet_Ioi e).symm

end

end QED.FourLoop.DressedLoop.Bridge

end
