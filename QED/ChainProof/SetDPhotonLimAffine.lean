/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimShift
public import QED.ChainProof.SetDPhotonLimSpinParity
public import QED.ChainProof.SetDPhotonLimRadial
public import QED.ChainProof.SetDWardValue

/-! # Affine factors in the centered soft electron words -/

public section

open Complex Matrix MvPolynomial
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint)
open QED.Integration.TwoLoop (mergeWeights)
open QED.ChainProof.SetDNest (sdRaisedDirection)

namespace QED.ChainProof.SetDWard

/-- A component of the centered affine line. -/
@[expose] noncomputable def sdWickLine (a : Fin 3 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (μ : Fin 4) : ℂ :=
  ∑ r, (a r : ℂ) * wickArg ℓ (r, μ)

theorem sd_wickLine_neg (a : Fin 3 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (μ : Fin 4) :
    sdWickLine a (-ℓ) μ = -sdWickLine a ℓ μ := by
  by_cases h : μ = 0 <;>
    simp [sdWickLine, wickArg, h, ← Finset.sum_neg_distrib]

theorem sd_norm_wickLine_le {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (a : Fin 3 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (μ : Fin 4) :
    ‖sdWickLine a ℓ μ‖ ≤ Real.sqrt (a ⬝ᵥ A⁻¹ *ᵥ a) * Real.sqrt (euclQuad A ℓ) := by
  have he : sdWickLine a ℓ μ =
      (if μ = 0 then I else 1) * ((∑ r, a r * ℓ r μ : ℝ) : ℂ) := by
    simp only [sdWickLine, ofReal_sum, ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : μ = 0
    · simp [wickArg, h]
      ring
    · simp [wickArg, h]
  rw [he, norm_mul, norm_real]
  by_cases h : μ = 0 <;>
    simpa only [h, ↓reduceIte, norm_I, norm_one, one_mul, Real.norm_eq_abs] using
      sd_abs_wickLine_le hA a ℓ μ

/-- The constant part of one electron numerator entry with temporal affine part (t). -/
@[expose] noncomputable def sdSoftElectronConst (m₀ t : ℝ) (r s : Fin 4) : ℂ :=
  (if r = s then (m₀ : ℂ) else 0) + (t : ℂ) * Dirac.gamma 0 r s

/-- The centered part of the electron numerator entry. -/
@[expose] noncomputable def sdSoftElectronLinear (a : Fin 3 → ℝ) (r s : Fin 4)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  -(∑ μ, (Minkowski.metric μ μ : ℂ) * sdWickLine a ℓ μ * Dirac.gamma μ r s)

theorem sd_softElectronLinear_neg (a : Fin 3 → ℝ) (r s : Fin 4)
    (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdSoftElectronLinear a r s (-ℓ) = -sdSoftElectronLinear a r s ℓ := by
  simp only [sdSoftElectronLinear, sd_wickLine_neg, mul_neg, neg_mul,
    Finset.sum_neg_distrib, neg_neg]

theorem sd_softElectronLinear_same_block (a : Fin 3 → ℝ) {r s : Fin 4}
    (h : sdWeylBlock r = sdWeylBlock s) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdSoftElectronLinear a r s ℓ = 0 := by
  simp only [sdSoftElectronLinear, sd_gamma_entry_eq_zero_of_weylBlock h,
    mul_zero, Finset.sum_const_zero, neg_zero]

/-- At rest the electron polynomial splits into a purely temporal constant
part and a centered linear function. -/
theorem sd_electronPoly_eval_soft (m₀ t : ℝ) (a : Fin 3 → ℝ) (r s : Fin 4)
    (ℓ : Fin 3 → Fin 4 → ℝ) :
    eval (fun μ => sdWickLine a ℓ μ + (if μ = 0 then (t : ℂ) else 0))
        (sdElectronPoly m₀ r s) =
      sdSoftElectronConst m₀ t r s + sdSoftElectronLinear a r s ℓ := by
  simp only [sdElectronPoly, map_sub, eval_C, map_sum, map_mul, eval_X]
  have hdiag (μ : Fin 4) : (∑ ν, (Minkowski.metric μ ν : ℂ) * (sdWickLine a ℓ ν +
      (if ν = 0 then (t : ℂ) else 0)) * Dirac.gamma μ r s) =
      (Minkowski.metric μ μ : ℂ) * (sdWickLine a ℓ μ +
        (if μ = 0 then (t : ℂ) else 0)) * Dirac.gamma μ r s := by
    refine Finset.sum_eq_single μ (fun ν _ hn => ?_) (fun hh => (hh (Finset.mem_univ _)).elim)
    simp [Minkowski.metric, hn.symm]
  simp_rw [hdiag, mul_add, add_mul, Finset.sum_add_distrib]
  have htime : (∑ μ, (Minkowski.metric μ μ : ℂ) *
      (if μ = 0 then (t : ℂ) else 0) * Dirac.gamma μ r s) =
        -(t : ℂ) * Dirac.gamma 0 r s := by
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp [Minkowski.metric]
    · intro i _ hi
      simp only [ite_eq_right hi, mul_zero, zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [htime]
  unfold sdSoftElectronConst sdSoftElectronLinear
  ring

/-- The scalar centered electron term is bounded by the row variance times
the square root of the common Euclidean quadratic form. -/
theorem sd_norm_softElectronLinear_le {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (a : Fin 3 → ℝ) (r s : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    ‖sdSoftElectronLinear a r s ℓ‖ ≤
      (∑ μ, ‖(Minkowski.metric μ μ : ℂ) * Dirac.gamma μ r s‖) *
        (Real.sqrt (a ⬝ᵥ A⁻¹ *ᵥ a) * Real.sqrt (euclQuad A ℓ)) := by
  rw [sdSoftElectronLinear, norm_neg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [mul_right_comm, norm_mul]
  exact mul_le_mul_of_nonneg_left (sd_norm_wickLine_le hA a ℓ μ) (norm_nonneg _)

/-- The contracted derivative has no time shift for a spatial differentiation index. -/
theorem sd_eval_sdDotPoly_soft (a : Fin 3 → ℝ) (t : ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (ρ : Fin 4) (hρ : ρ ≠ 0) :
    eval (fun μ => sdWickLine a ℓ μ + (if μ = 0 then (t : ℂ) else 0))
      (sdDotPoly (sdRaisedDirection ρ)) = sdWickLine a ℓ ρ := by
  have hl (μ : Fin 4) : Minkowski.lower (sdRaisedDirection ρ) μ =
      (if μ = ρ then 1 else 0) := by
    fin_cases ρ <;> fin_cases μ <;>
      simp [sdRaisedDirection, Minkowski.lower_eq, Minkowski.metric]
  unfold sdDotPoly
  simp only [map_sum, map_mul, eval_C, eval_X, hl]
  rw [Finset.sum_eq_single ρ]
  · simp only [↓reduceIte, ofReal_one, one_mul, ite_eq_right hρ, add_zero]
  · intro j _ hj
    simp only [ite_eq_right hj, ofReal_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The shifted affine line seen by the numerator is a centered Wick line plus
the remaining temporal component. -/
theorem sd_softComplexLine_eq {n : ℕ} (c : Fin (n + 1) → Fin 8) (o : Bool)
    (m : ℝ) (x : Fin n → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin (n + 1)) (μ : Fin 4) :
    sdComplexLine (sdSoftAlpha o ∘ c) (sdSoftOffset m ∘ c)
      (fun j => wickArg ℓ j - (loopParamShift (sdSoftAlpha o ∘ c) (sdSoftOffset m ∘ c)
        x j.1 j.2 : ℂ)) i μ =
      sdWickLine (sdSoftAlpha o (c i)) ℓ μ +
        (if μ = 0 then ((m * (sdSoftTime (c i) -
          sdSoftLineShift o (mergeWeights c (simplexPoint x)) (c i)) : ℝ) : ℂ) else 0) := by
  induction μ using Fin.cases with
  | zero =>
    have hh := sd_soft_loopParamShift_time c o m x (c i)
    have hcast : (∑ k, (sdSoftAlpha o (c i) k : ℂ) *
        (loopParamShift (sdSoftAlpha o ∘ c) (sdSoftOffset m ∘ c) x k 0 : ℂ)) =
        (m : ℂ) * (sdSoftLineShift o (mergeWeights c (simplexPoint x)) (c i) : ℂ) := by
      exact_mod_cast hh
    simp only [sdComplexLine, Function.comp_apply, mul_sub, Finset.sum_sub_distrib,
      sdWickLine, sdSoftOffset, Fin.cons_zero, ↓reduceIte, ofReal_sub, ofReal_mul, hcast]
    ring
  | succ μ =>
    simp only [sdComplexLine, sdWickLine, Function.comp_apply, sdSoftOffset, Fin.cons_succ,
      Pi.zero_apply, Fin.succ_ne_zero, ite_false, sd_soft_loopParamShift_spatial_zero,
      ofReal_zero, sub_zero, add_zero]

end QED.ChainProof.SetDWard

end
