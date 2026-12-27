/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeZero

/-!
# The Euclidean kernel of the dressed polarization

For `0 < K` and `0 < L` the density `eucDensity K L` of the two-loop polarization in the squared
photon momentum `L` is `-(L / 48) ((T(K, L) - 16) / K - T₁(L))`, where `T` (`bridgeKernel`) is an
integral over the squared energy of elementary functions plus logarithms, and `T₁` (`kernelZero`)
is elementary. This is `eucDensity_eq`.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The factor `C(L) = 1 + (2 - L) · 2 / (L + √(L² + 4 L))` of the on-shell mass counterterm. -/
def massFactor (L : ℝ) : ℝ := 1 + (2 - L) * (2 / (L + √(L ^ 2 + 4 * L)))

/-- **The kernel** `T(K, L)`. -/
def bridgeKernel (K L : ℝ) : ℝ :=
  (∫ s in Ioi (4 : ℝ), energyDens K L s) - 64 + 48 * bubble K + 48 * bubble L -
    48 * massFactor L * (bubble K - 1)

/-- **The kernel at zero external momentum** `T₁(L)`. -/
def kernelZero (L : ℝ) : ℝ :=
  (-12 * (L ^ 2 + 4 * L + 12) + 72 * (L + 2) * bubble L) / (L * (L + 4) ^ 2) + 8 * massFactor L

theorem massDensity_eq {L : ℝ} (hL : 0 < L) : massDensity L = L / 2 * massFactor L := by
  have h := massRoot_eq hL
  have e : massRoot L = L * (2 / (L + √(L ^ 2 + 4 * L))) := by
    unfold massRoot
    ring
  rw [massDensity, h, massFactor, e]
  ring

/-- The mass shift in terms of the logarithm of the bubble. -/
theorem mul_ksDm {K : ℝ} (hK : 0 < K) : K * ksDm K = -4 * (bubble K - 1) - 2 / 3 * K := by
  have cb := continuousOn_bubble hK.le
  have i1 : IntegrableOn (fun x : ℝ => (1 + x * (1 - x) * K)⁻¹) (Ioo 0 1) :=
    (cb.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun x : ℝ => x * (1 - x) * K - 1) (Ioo 0 1) :=
    ((by fun_prop : Continuous fun x : ℝ => x * (1 - x) * K - 1).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have e2 : ∫ x in Ioo (0 : ℝ) 1, (x * (1 - x) * K - 1) = K / 6 - 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have : ∀ x : ℝ, HasDerivAt (fun x => K * (x ^ 2 / 2 - x ^ 3 / 3) - x) (x * (1 - x) * K - 1) x :=
      fun x => by
        refine ((((hasDerivAt_pow 2 x).div_const 2).fun_sub ((hasDerivAt_pow 3 x).div_const
          3)).const_mul K).fun_sub (hasDerivAt_id' x) |>.congr_deriv ?_
        push_cast
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => this x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have e3 := integral_add i2 i1
  rw [ksDm, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    show K * (-4 * ∫ t in Ioo (0 : ℝ) 1, ksDmKer K t) =
      -4 * (K * ∫ t in Ioo (0 : ℝ) 1, ksDmKer K t) by ring, ← integral_const_mul]
  have e4 : ∫ t in Ioo (0 : ℝ) 1, K * ksDmKer K t =
      ∫ x in Ioo (0 : ℝ) 1, ((x * (1 - x) * K - 1) + (1 + x * (1 - x) * K)⁻¹) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      have h0 : 0 ≤ t * (1 - t) * K :=
        mul_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) hK.le
      have h1 : 1 + t * (1 - t) * K ≠ 0 := by linarith
      simp only [ksDmKer]
      rw [show K * (t ^ 2 * (1 - t) ^ 2 * (K / (1 + t * (1 - t) * K))) =
        (t * (1 - t) * K) ^ 2 / (1 + t * (1 - t) * K) by ring]
      generalize t * (1 - t) * K = w at h1 ⊢
      rw [div_eq_iff h1, add_mul, inv_mul_cancel₀ h1]
      ring
  rw [e4, e3, e2, bubble]
  ring

/-- **The density in the squared photon momentum** at positive momenta. -/
theorem eucDensity_eq {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    eucDensity K L = -(L / 48) * ((bridgeKernel K L - 16) / K - kernelZero L) := by
  have h := mul_ksDm hK
  have h1 : ksDm K = (-4 * (bubble K - 1) - 2 / 3 * K) / K := by
    rw [← h]
    field_simp
  rw [eucDensity, (loopDensity_eq hK hL).2, loopDensity_zero hL, massDensity_eq hL, h1,
    bridgeKernel, kernelZero]
  field_simp
  ring

end

end QED.FourLoop.DressedLoop.Bridge

end
