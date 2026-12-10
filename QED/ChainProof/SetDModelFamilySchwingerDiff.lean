/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelFamilyDomain
public import QED.ChainProof.SetDModelFamilyGaussianDeriv
public import QED.ChainProof.SetDModelFamilySymanzik
import QED.ChainProof.SetDModelGaussianExponential

/-!
# Mixed Schwinger derivatives as loop insertions

All derivatives are identified on the open nine-coordinate domain so the
same result applies at the eighth-dimensional integration face.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial Set Filter
open QED.Integration.LoopParam QED.Integration.LoopWick
open scoped Topology

namespace QED.ChainProof.SetDModel

private theorem eqOn_negativePartial {f : (Fin 9 → ℝ) → ℂ}
    (c : ℂ) (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (i : Fin 9)
    (hf : EqOn f (fun w => c * sdModelFamilyGaussianMoment P w)
      sdModelFamilyGaussianDomain) :
    EqOn (sdModelNegativePartial i f)
      (fun z => c * sdModelFamilyGaussianMoment (P * sdModelFamilyDenPolynomial i) z)
      sdModelFamilyGaussianDomain := by
  intro z hz
  obtain ⟨hs, hA⟩ := sdModel_familyGaussianDomain_pos hz
  have hd := (sdModel_hasDerivAt_familyGaussianMoment z hs.ne' hA P i).const_mul c
  have hpair : Continuous (fun t : ℝ => (z, t)) := continuous_const.prodMk continuous_id
  have hu : Continuous (Function.update z i) := (continuous_update i).comp hpair
  have hₙ : ∀ᶠ t in 𝓝 (z i), Function.update z i t ∈ sdModelFamilyGaussianDomain := by
    apply hu.continuousAt.eventually_mem
    simpa only [Function.update_eq_self] using sdModel_isOpen_familyGaussianDomain.mem_nhds hz
  have he := hₙ.mono fun t ht => hf ht
  change (fun t => f (Function.update z i t)) =ᶠ[𝓝 (z i)]
    (fun t => c * sdModelFamilyGaussianMoment P (Function.update z i t)) at he
  rw [sdModelNegativePartial, (hd.congr_of_eventuallyEq he).deriv, mul_neg, neg_neg]

private theorem eqOn_iterate_negativePartial {f : (Fin 9 → ℝ) → ℂ}
    (c : ℂ) (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (i : Fin 9) (n : ℕ)
    (hf : EqOn f (fun w => c * sdModelFamilyGaussianMoment P w)
      sdModelFamilyGaussianDomain) :
    EqOn ((sdModelNegativePartial i)^[n] f)
      (fun z => c * sdModelFamilyGaussianMoment (P * sdModelFamilyDenPolynomial i ^ n) z)
      sdModelFamilyGaussianDomain := by
  induction n with
  | zero => simpa only [Function.iterate_zero, id_eq, pow_zero, mul_one] using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simpa only [pow_succ, mul_assoc] using
      eqOn_negativePartial c (P * sdModelFamilyDenPolynomial i ^ n) i ih

private theorem eqOn_fold_negativePartial {f : (Fin 9 → ℝ) → ℂ}
    (c : ℂ) (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (a : Fin 9 → ℕ) (l : List (Fin 9))
    (hf : EqOn f (fun w => c * sdModelFamilyGaussianMoment P w)
      sdModelFamilyGaussianDomain) :
    EqOn (l.foldr (fun i g => (sdModelNegativePartial i)^[a i] g) f)
      (fun z => c * sdModelFamilyGaussianMoment
        (P * (l.map fun i => sdModelFamilyDenPolynomial i ^ a i).prod) z)
      sdModelFamilyGaussianDomain := by
  induction l with
  | nil => simpa only [List.foldr_nil, List.map_nil, List.prod_nil, mul_one] using hf
  | cons i l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [mul_comm (sdModelFamilyDenPolynomial i ^ a i), ← mul_assoc]
    exact eqOn_iterate_negativePartial c _ i (a i) ih

private theorem sc_four_base {z : Fin 9 → ℝ} (hz : z ∈ sdModelFamilyGaussianDomain) :
    sdModelSchwingerKernel 4 z =
      ((Real.pi : ℂ) ^ 6)⁻¹ * sdModelFamilyGaussianMoment 1 z := by
  obtain ⟨hs, hA⟩ := sdModel_familyGaussianDomain_pos hz
  rw [sdModel_schwingerKernel_four_eq z hA, sdModelFamilyGaussianMoment,
    sdModel_integral_familyGaussian_eq_centered z hs.ne' hA]
  simp only [map_one, one_mul]
  rw [sdModel_integral_exp_euclQuad hA]
  have hπ : ((Real.pi : ℂ) ^ 6) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

/-- All mixed negative derivatives give the corresponding moment of the
denominator monomial, with one factor of π² removed per loop. -/
theorem sdModel_schwingerDiff_eq_familyGaussianMoment
    (a : Fin 9 → ℕ) {z : Fin 9 → ℝ} (hz : z ∈ sdModelFamilyGaussianDomain) :
    sdModelSchwingerDiff a (sdModelSchwingerKernel 4) z =
      ((Real.pi : ℂ) ^ 6)⁻¹ *
        sdModelFamilyGaussianMoment (∏ i, sdModelFamilyDenPolynomial i ^ a i) z := by
  have h := eqOn_fold_negativePartial (((Real.pi : ℂ) ^ 6)⁻¹) 1 a (List.finRange 9)
    (fun _ hw => sc_four_base hw) hz
  simpa only [sdModelSchwingerDiff, one_mul, ← Fin.prod_univ_def] using h

end QED.ChainProof.SetDModel
