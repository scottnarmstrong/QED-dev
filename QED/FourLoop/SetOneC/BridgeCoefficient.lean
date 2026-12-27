/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgePhoton
public import QED.Chain.ChainBLimit

/-!
# The coefficient of group I(c) in the Euclidean form

The statement `KernelDecay K` says that the kernel of `dressedPol K` decays like `L ^ (-5/4)`. It
is proved for every `0 < K` as `kernel_decay` in BridgeDecay.lean. The theorems of this file take it
as a hypothesis. It gives absolute convergence of the integral over the squared photon momentum
(`integrableOn_kernel`), hence the formula for `dressedPol K` (`dressedPol_eq_of_decay`), and, if it
holds for all `0 < K`, the formula for `coefficientIc` (`coefficientIc_eq_of_decay`).
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS QED.ThreeLoop
open QED.TwoLoop.UnitVPLink (photonVar)

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The statement that the kernel of the dressed polarization decays like `L ^ (-5/4)` for large
`L`. It is proved for `0 < K` as `kernel_decay` in BridgeDecay.lean. -/
def KernelDecay (K : ℝ) : Prop :=
  ∃ C, ∀ L, 1 ≤ L → |(bridgeKernel K L - 16) / K - kernelZero L| ≤ C * L ^ (-(5 / 4) : ℝ)

/-- `0 ≤ piHatTwo L ≤ 32 L ^ (1/8)` for `1 ≤ L`. -/
theorem piHatTwo_le {L : ℝ} (hL : 1 ≤ L) : |piHatTwo L| ≤ 32 * L ^ (1 / 8 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have h1 : Real.log (1 + L) ≤ 16 * L ^ (1 / 8 : ℝ) := by
    have h2 := Real.log_le_rpow_div (show 0 ≤ 1 + L by linarith) (show (0 : ℝ) < 1 / 8 by norm_num)
    have h3 : (1 + L) ^ (1 / 8 : ℝ) ≤ (2 * L) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h4 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (show (1 / 8 : ℝ) ≤ 1 by norm_num)
    rw [Real.mul_rpow zero_le_two hL0.le] at h3
    have h5 : 0 ≤ L ^ (1 / 8 : ℝ) := Real.rpow_nonneg hL0.le _
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    rw [div_eq_mul_inv, show ((1 / 8 : ℝ))⁻¹ = 8 by norm_num] at h2
    linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => t * (1 - t) * Real.log (1 + t * (1 - t) * L)) (C := Real.log (1 + L))
    fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      have t0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (by linarith [ht.2])
      have t1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
      have l0 : 0 ≤ t * (1 - t) * L := mul_nonneg t0 hL0.le
      have l1 : t * (1 - t) * L ≤ L := mul_le_of_le_one_left hL0.le t1
      have p0 : 0 ≤ Real.log (1 + t * (1 - t) * L) := Real.log_nonneg (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg t0 p0)]
      exact (mul_le_of_le_one_left p0 t1).trans (Real.log_le_log (by linarith) (by linarith))
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h
  rw [piHatTwo, abs_mul, abs_two]
  linarith

/-- **Absolute convergence** of the integral over the squared photon momentum. -/
theorem integrableOn_kernel {K : ℝ} (hK : 0 < K) (hd : KernelDecay K) :
    IntegrableOn (fun L => piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := hd
  have hf : ∀ L ∈ Ioi (0 : ℝ), eucDensity K L * (-48 * (piHatTwo L / L)) =
      piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L) := fun L hL => by
    have hL0 : (0 : ℝ) < L := hL
    rw [eucDensity_eq hK hL0]
    field_simp
  have hmp : Measurable piHatTwo := QED.Chain.ChainB.measurable_piHat
  have hm : AEStronglyMeasurable (fun L => eucDensity K L * (-48 * (piHatTwo L / L)))
      (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_eucDensity hK.le).mul
      ((hmp.div measurable_id).const_mul _).aestronglyMeasurable
  refine IntegrableOn.congr_fun (f := fun L => eucDensity K L * (-48 * (piHatTwo L / L))) ?_ hf
    measurableSet_Ioi
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hu]
  refine IntegrableOn.union ?_ ?_
  · have h1 := ((unitDensity_stieltjes hK.le one_pos).1.mono_set
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)).norm.const_mul 48
    refine Integrable.mono' h1 (hm.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with L hL
    have hL0 := hL.1
    have a0 : 0 ≤ piHatTwo L / L := le_trans (by positivity) (piHatTwo_div_ge hL0)
    have a1 : piHatTwo L / L ≤ 1 / 4 := by
      rw [div_le_iff₀ hL0, piHatTwo_eq]
      exact (QED.ChainProof.SetCRegDisp.piHat_le_quarter hL0.le).trans (le_of_eq (by ring))
    have a2 : (1 : ℝ) / 4 ≤ ((L + 1) ^ 2)⁻¹ := by
      rw [one_div]
      gcongr
      nlinarith [hL.2]
    have a3 : 0 ≤ ((L + 1) ^ 2)⁻¹ := by positivity
    have e1 : ‖eucDensity K L * (-48 * (piHatTwo L / L))‖ =
        48 * (‖eucDensity K L‖ * (piHatTwo L / L)) := by
      have h48 : ‖(-48 : ℝ)‖ = 48 := by norm_num
      rw [norm_mul, norm_mul (-48) (piHatTwo L / L), Real.norm_of_nonneg a0, h48]
      ring
    have e2 : ‖eucDensity K L / (L + 1) ^ 2‖ = ‖eucDensity K L‖ * ((L + 1) ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, norm_mul, Real.norm_of_nonneg a3]
    rw [e1, e2]
    gcongr
    exact a1.trans a2
  · have h1 : IntegrableOn (fun L : ℝ => 32 * C * L ^ (-(9 / 8) : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    refine Integrable.mono' h1 (hm.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    have hL1 : (1 : ℝ) ≤ L := le_of_lt hL
    have hL0 : (0 : ℝ) < L := by linarith
    rw [hf L hL0, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have e : (32 * L ^ (1 / 8 : ℝ)) * (C * L ^ (-(5 / 4) : ℝ)) = 32 * C * L ^ (-(9 / 8) : ℝ) := by
      rw [show (-(9 / 8) : ℝ) = 1 / 8 + -(5 / 4) by norm_num, Real.rpow_add hL0]
      ring
    rw [← e]
    exact mul_le_mul (piHatTwo_le hL1) (hC L hL1) (abs_nonneg _) (by positivity)

/-- **The dressed polarization as an integral over the squared photon momentum.** -/
theorem dressedPol_eq_of_decay {K : ℝ} (hK : 0 < K) (hd : KernelDecay K) :
    dressedPol K =
      -(1 / 48) * ∫ L in Ioi 0, piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L) :=
  dressedPol_eq_kernel hK (integrableOn_kernel hK hd)

/-- **The coefficient of group I(c) in the Euclidean form.** -/
theorem coefficientIc_eq_of_decay (hd : ∀ K, 0 < K → KernelDecay K) :
    coefficientIc = ∫ x in Ioo (0 : ℝ) 1, (1 - x) * (-(1 / 48) * ∫ L in Ioi 0,
      piHatTwo L * ((bridgeKernel (photonVar x) L - 16) / photonVar x - kernelZero L)) := by
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 := hx.1
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have hK : 0 < photonVar x := by
    unfold photonVar
    positivity
  rw [dressedPol_eq_of_decay hK (hd _ hK)]

end

end QED.FourLoop.DressedLoop.Bridge

end
