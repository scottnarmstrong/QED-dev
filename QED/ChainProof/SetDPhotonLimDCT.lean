/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimParity
import QED.ChainProof.SetDWardParamEuclidean
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Field

/-! # Monotone mass perturbations of the centered Wick kernel -/

public section

open MeasureTheory Filter Matrix Set Complex
open scoped Topology
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)

namespace QED.ChainProof.SetDWard

/-- All dependence of the remainder on the masses is in its linear weighted mass sum. -/
theorem sd_symanzikV_mass_add {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M₀ M : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℝ) :
    symanzikV a p M z = symanzikV a p M₀ z + ∑ i, z i * (M i ^ 2 - M₀ i ^ 2) := by
  simp only [symanzikV, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private theorem sd_measurable_evenWickKernel {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdEvenWickKernel a p M P z.1 z.2) := by
  simp_rw [sd_evenWickKernel_eq_average]
  have h := sd_measurable_euclNumeratorKernel a p M P 0
  exact (h.add (h.comp (measurable_fst.prodMk measurable_snd.neg))).div_const 2

private theorem sd_norm_evenWickKernel_mass_le {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M₀ M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (x : Fin n → ℝ) (ℓ : Fin L → Fin 4 → ℝ)
    (h₀ : 0 < euclQuad (symanzikMatrix a (simplexPoint x)) ℓ +
      symanzikV a p M₀ (simplexPoint x))
    (hM : symanzikV a p M₀ (simplexPoint x) ≤ symanzikV a p M (simplexPoint x)) :
    ‖sdEvenWickKernel a p M P x ℓ‖ ≤ ‖sdEvenWickKernel a p M₀ P x ℓ‖ := by
  have hh := add_le_add_right hM (euclQuad (symanzikMatrix a (simplexPoint x)) ℓ)
  simp only [sdEvenWickKernel, ← ofReal_add, norm_mul, norm_inv, norm_pow,
    norm_real, Real.norm_of_nonneg h₀.le, Real.norm_of_nonneg (h₀.le.trans hh)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h₀ _) (pow_le_pow_left₀ h₀.le hh _))
    (norm_nonneg _)

private theorem sd_evenWickKernel_mass_bound {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M₀ M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (hM : ∀ i, M₀ i ^ 2 ≤ M i ^ 2)
    (hpos : ∀ᵐ z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ)
      ∂((volume.restrict (simplexSet n)).prod volume),
      0 < euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2 +
        symanzikV a p M₀ (simplexPoint z.1)) :
    ∀ᵐ z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ)
      ∂((volume.restrict (simplexSet n)).prod volume),
      ‖sdEvenWickKernel a p M P z.1 z.2‖ ≤ ‖sdEvenWickKernel a p M₀ P z.1 z.2‖ := by
  have hs : ∀ᵐ z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ)
      ∂((volume.restrict (simplexSet n)).prod volume), z.1 ∈ simplexSet n :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (ae_restrict_mem (QED.Integration.Feynman.measurableSet_simplexSet n))
  filter_upwards [hpos, hs] with z hz hS
  apply sd_norm_evenWickKernel_mass_le _ _ _ _ _ _ _ hz
  rw [sd_symanzikV_mass_add a p M₀ M]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg ((simplexPoint_mem_stdSimplex hS).1 i) (sub_nonneg.mpr (hM i)))

/-- Mass changes with nonnegative squared increments preserve domination by the
centered kernel at the reference masses. -/
theorem sd_integrable_evenWickKernel_mass_ge {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M₀ M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (hM : ∀ i, M₀ i ^ 2 ≤ M i ^ 2)
    (hpos : ∀ᵐ z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ)
      ∂((volume.restrict (simplexSet n)).prod volume),
      0 < euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2 +
        symanzikV a p M₀ (simplexPoint z.1))
    (hInt : Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdEvenWickKernel a p M₀ P z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume)) :
    Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdEvenWickKernel a p M P z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  exact hInt.mono (sd_measurable_evenWickKernel a p M P).aestronglyMeasurable
    (sd_evenWickKernel_mass_bound a p M₀ M P hM hpos)

/-- Dominated convergence for mass perturbations, applied after centered reflection. -/
theorem sd_tendsto_integral_evenWickKernel {L n : ℕ} {ι : Type*}
    (l : Filter ι) [l.IsCountablyGenerated]
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M₀ : Fin (n + 1) → ℝ) (M : ι → Fin (n + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (G : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) → ℂ)
    (hM : ∀ᶠ r in l, ∀ i, M₀ i ^ 2 ≤ M r i ^ 2)
    (hpos : ∀ᵐ z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ)
      ∂((volume.restrict (simplexSet n)).prod volume),
      0 < euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2 +
        symanzikV a p M₀ (simplexPoint z.1))
    (hInt : Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdEvenWickKernel a p M₀ P z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume))
    (hLim : ∀ᵐ z ∂((volume.restrict (simplexSet n)).prod volume),
      Tendsto (fun r => sdEvenWickKernel a p (M r) P z.1 z.2) l (𝓝 (G z))) :
    Tendsto (fun r => ∫ z, sdEvenWickKernel a p (M r) P z.1 z.2
      ∂((volume.restrict (simplexSet n)).prod volume)) l
      (𝓝 (∫ z, G z ∂((volume.restrict (simplexSet n)).prod volume))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖sdEvenWickKernel a p M₀ P z.1 z.2‖) ?_ ?_ hInt.norm hLim
  · exact Eventually.of_forall fun r =>
      (sd_measurable_evenWickKernel a p (M r) P).aestronglyMeasurable
  · exact hM.mono fun r hr => sd_evenWickKernel_mass_bound a p M₀ (M r) P hr hpos

private theorem sd_evenWickKernel_eq_realDenominator {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (x : Fin n → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    sdEvenWickKernel a p M P x ℓ = sdEvenWickNumerator a p P x ℓ *
      ((((euclQuad (symanzikMatrix a (simplexPoint x)) ℓ +
        symanzikV a p M (simplexPoint x)) ^ (n + 1))⁻¹ : ℝ) : ℂ) := by
  simp only [sdEvenWickKernel, ofReal_inv, ofReal_pow, ofReal_add]

/-- Pointwise convergence with a finite limiting mass vector and a positive limiting
completed-square denominator. -/
theorem sd_tendsto_evenWickKernel_mass_nhds {L n : ℕ} {ι : Type*} {l : Filter ι}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M₀ : Fin (n + 1) → ℝ) (M : ι → Fin (n + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (x : Fin n → ℝ) (ℓ : Fin L → Fin 4 → ℝ)
    (hM : ∀ i, Tendsto (fun r => M r i) l (𝓝 (M₀ i)))
    (hpos : 0 < euclQuad (symanzikMatrix a (simplexPoint x)) ℓ +
      symanzikV a p M₀ (simplexPoint x)) :
    Tendsto (fun r => sdEvenWickKernel a p (M r) P x ℓ) l
      (𝓝 (sdEvenWickKernel a p M₀ P x ℓ)) := by
  have hmass (i : Fin (n + 1)) :
      Tendsto (fun r => simplexPoint x i * ((M r i) ^ 2 - (M₀ i) ^ 2)) l (𝓝 0) := by
    have hh := (((hM i).pow 2).sub (tendsto_const_nhds (x := M₀ i ^ 2))).const_mul
      (simplexPoint x i)
    rw [sub_self, mul_zero] at hh
    exact hh
  have hsum := tendsto_finsetSum Finset.univ fun i _ => hmass i
  have hV : Tendsto (fun r => symanzikV a p (M r) (simplexPoint x)) l
      (𝓝 (symanzikV a p M₀ (simplexPoint x))) := by
    have hh := hsum.const_add (symanzikV a p M₀ (simplexPoint x))
    simp only [Finset.sum_const_zero, add_zero] at hh
    exact hh.congr fun r => (sd_symanzikV_mass_add a p M₀ (M r) (simplexPoint x)).symm
  have hd := hV.const_add (euclQuad (symanzikMatrix a (simplexPoint x)) ℓ)
  simp_rw [sd_evenWickKernel_eq_realDenominator]
  exact (continuous_ofReal.continuousAt.tendsto.comp
    ((hd.pow (n + 1)).inv₀ (pow_ne_zero _ hpos.ne'))).const_mul _

/-- A completed-square denominator tending to infinity makes the centered Wick
kernel tend to zero. -/
theorem sd_tendsto_evenWickKernel_mass_atTop {L n : ℕ} {ι : Type*} {l : Filter ι}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : ι → Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (x : Fin n → ℝ) (ℓ : Fin L → Fin 4 → ℝ)
    (hV : Tendsto (fun r => symanzikV a p (M r) (simplexPoint x)) l atTop) :
    Tendsto (fun r => sdEvenWickKernel a p (M r) P x ℓ) l (𝓝 0) := by
  have hd := tendsto_atTop_add_const_left _ (euclQuad (symanzikMatrix a (simplexPoint x)) ℓ) hV
  have hz : Tendsto (fun t : ℝ => (t ^ (n + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_pow_neg_atTop (Nat.succ_ne_zero n)
  simp_rw [sd_evenWickKernel_eq_realDenominator]
  simpa only [Function.comp_def, ofReal_zero, mul_zero] using
    (continuous_ofReal.continuousAt.tendsto.comp (hz.comp hd)).const_mul
      (sdEvenWickNumerator a p P x ℓ)

end QED.ChainProof.SetDWard

end
