/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelRouteComplex
public import QED.ChainProof.SetDModelFamilySquare
public import QED.ChainProof.SetDModelFamilyDomain
public import QED.ChainProof.SetDPhotonLimAffine
public import QED.ChainProof.SetDPhotonLimShift

/-!
# Grouped soft square completion

The routed expression of each individual affine line identifies the
completed denominator and the spin factors before integration.
-/

public section

open Complex Matrix MvPolynomial
open QED.ChainProof.SetDWard QED.ChainProof.SetDWordTrace
open QED.Algebra.DiracTrace (dotV)
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.DimReg (posOrthant mem_posOrthant)

namespace QED.ChainProof.SetDModel

/-- Move a grouped parameter to the corresponding coordinate of the canonical ninth face. -/
@[expose] def sdModelFamilyFaceParam (o : Bool) (z : Fin 8 → ℝ) : Fin 9 → ℝ :=
  Fin.snoc (z ∘ (sdModelSoftToFamily o).symm) 0

/-- Positive grouped parameters map into the open family Gaussian domain. -/
theorem sdModel_familyFaceParam_mem (o : Bool) {z : Fin 8 → ℝ} (hz : z ∈ posOrthant 8) :
    sdModelFamilyFaceParam o z ∈ sdModelFamilyGaussianDomain :=
  sdModel_snoc_mem_familyGaussianDomain (mem_posOrthant.mpr fun i =>
    mem_posOrthant.mp hz ((sdModelSoftToFamily o).symm i))

/-- The soft contour after completing the square at unit external mass. -/
@[expose] noncomputable def sdModelSoftWickArg (o : Bool) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : Fin 3 × Fin 4 → ℂ :=
  sdModelShiftedWickArg (sdSoftAlpha o) (sdSoftOffset 1) z ℓ

/-- A grouped soft denominator written as a polynomial of the model loop variables. -/
@[expose] noncomputable def sdModelSoftDenPolynomial (o : Bool) (i : Fin 8) :
    MvPolynomial (Fin 3 × Fin 4) ℂ :=
  let v := sdLinePoly (sdSoftAlpha o) (sdSoftOffset 1) i
  (-(v 0 ^ 2) + ∑ c : Fin 3, v c.succ ^ 2) + C ((sdSoftMass 1 1 i : ℂ) ^ 2)

private theorem affine_eq_complexLine (o : Bool) (x : Fin 3 × Fin 4 → ℂ)
    (i : Fin 8) (μ : Fin 4) :
    sdModelSoftAffine o x i μ = sdComplexLine (sdSoftAlpha o) (sdSoftOffset 1) x i μ := by
  simp only [sdModelSoftAffine, sdComplexLine, sdSoftAlpha, ofReal_intCast]
  congr 1
  induction μ using Fin.cases <;> simp [sdSoftOffset]

private theorem eval_softLinePoly (o : Bool) (x : Fin 3 × Fin 4 → ℂ)
    (i : Fin 8) (μ : Fin 4) :
    eval x (sdLinePoly (sdSoftAlpha o) (sdSoftOffset 1) i μ) =
      sdModelSoftAffine o x i μ := by
  rw [affine_eq_complexLine]
  simp only [sdLinePoly, sdComplexLine, map_add, map_sum, map_mul, eval_C, eval_X]

/-- Soft denominator polynomial evaluation agrees with its Minkowski scalar product. -/
theorem sdModel_eval_softDen (o : Bool) (x : Fin 3 × Fin 4 → ℂ) (i : Fin 8) :
    eval x (sdModelSoftDenPolynomial o i) =
      dotV (sdModelSoftAffine o x i) (sdModelSoftAffine o x i) +
        (sdSoftMass 1 1 i : ℂ) ^ 2 := by
  simp only [sdModelSoftDenPolynomial, map_add, map_sum, map_pow, map_neg, eval_C,
    eval_softLinePoly]
  have h (v : Fin 4 → ℂ) : dotV v v = -(v 0 ^ 2) + ∑ c : Fin 3, v c.succ ^ 2 := by
    simp [dotV, QED.Minkowski.metric, Fin.sum_univ_four, Fin.sum_univ_three, pow_two]
    ring
  rw [h]

private theorem eval_softDen_real (o : Bool) (i : Fin 8) (k : Fin 3 → Fin 4 → ℝ) :
    loopParamEval (sdModelSoftDenPolynomial o i) k =
      lineDenom (sdSoftAlpha o) (sdSoftOffset 1) (sdSoftMass 1 1) 0 i k := by
  unfold loopParamEval
  rw [sdModel_eval_softDen]
  have ha : sdModelSoftAffine o (fun j => (k j.1 j.2 : ℂ)) i =
      fun μ => (lineMomentum (sdSoftAlpha o) (sdSoftOffset 1) i k μ : ℂ) := by
    funext μ
    rw [affine_eq_complexLine]
    simp only [sdComplexLine, lineMomentum, ofReal_add, ofReal_sum, ofReal_mul]
  simp only [ha, dotV, lineDenom, QED.Minkowski.dot, ofReal_sum, ofReal_mul, ofReal_add,
    ofReal_pow, ofReal_zero, zero_mul, sub_zero]

/-- The centered soft exponent and the sum of affine line denominators coincide. -/
theorem sdModel_softQuadratic_wick (o : Bool) (z : Fin 8 → ℝ) (hz : ∑ i, z i ≠ 0)
    (hdet : symanzikU (sdSoftAlpha o) z ≠ 0) (ℓ : Fin 3 → Fin 4 → ℝ) :
    (∑ i, (z i : ℂ) * eval (sdModelSoftWickArg o z ℓ) (sdModelSoftDenPolynomial o i)) =
      (euclQuad (symanzikMatrix (sdSoftAlpha o) z) ℓ +
        symanzikV (sdSoftAlpha o) (sdSoftOffset 1) (sdSoftMass 1 1) z : ℝ) :=
  sdModel_quadratic_wick_of_eval (sdSoftAlpha o) (sdSoftOffset 1) (sdSoftMass 1 1)
    (sdModelSoftDenPolynomial o) (eval_softDen_real o) z hz hdet ℓ

/-- The exponent on the routed soft shifted contour is the same centered real quadratic. -/
theorem sdModel_routedSoftQuadratic_wick (o : Bool) (z : Fin 8 → ℝ) (hz : ∑ i, z i ≠ 0)
    (hdet : symanzikU (sdSoftAlpha o) z ≠ 0) (ℓ : Fin 3 → Fin 4 → ℝ) :
    (∑ i, (sdModelFamilyFaceParam o z i : ℂ) * eval
      (sdModelRouteComplex o (sdModelSoftWickArg o z ℓ)) (sdModelFamilyDenPolynomial i)) =
      (euclQuad (symanzikMatrix (sdSoftAlpha o) z) ℓ +
        symanzikV (sdSoftAlpha o) (sdSoftOffset 1) (sdSoftMass 1 1) z : ℝ) := by
  rw [← sdModel_softQuadratic_wick o z hz hdet ℓ, Fin.sum_univ_castSucc]
  simp only [sdModelFamilyFaceParam, Fin.snoc_castSucc, Fin.snoc_last, ofReal_zero, zero_mul,
    add_zero, Function.comp_apply]
  refine Fintype.sum_equiv (sdModelSoftToFamily o).symm _ _ fun i => ?_
  have hi := sdModel_eval_routedDen o (sdModelSoftWickArg o z ℓ) ((sdModelSoftToFamily o).symm i)
  rw [Equiv.apply_symm_apply, ← sdModel_eval_softDen] at hi
  rw [hi]

/-- The grouped spatial shift is zero since every offset is purely temporal. -/
theorem sdModel_softSpatialShift_zero (o : Bool) (z : Fin 8 → ℝ) :
    spatialShift (sdSoftAlpha o) (sdSoftOffset 1) z = 0 := by
  funext s c
  simp [spatialShift, coefVec, sdSoftOffset, mulVec, dotProduct]

/-- After centering, the affine coordinate uses the grouped time shift. -/
theorem sdModel_softAffine_centered (o : Bool) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 8) (μ : Fin 4) :
    sdModelSoftAffine o (sdModelSoftWickArg o z ℓ) i μ =
      sdWickLine (sdSoftAlpha o i) ℓ μ +
        if μ = 0 then ((sdSoftTime i - sdSoftLineShift o z i : ℝ) : ℂ) else 0 := by
  rw [affine_eq_complexLine]
  have hτ : ∑ s, sdSoftAlpha o i s * energyShift (sdSoftAlpha o) (sdSoftOffset 1) z s =
      sdSoftLineShift o z i := by
    simp only [sdSoftLineShift, dotProduct, energyShift, sdSoftOffset, Fin.cons_zero, one_mul]
  have hc : (∑ s, (sdSoftAlpha o i s : ℂ) *
      (energyShift (sdSoftAlpha o) (sdSoftOffset 1) z s : ℂ)) = (sdSoftLineShift o z i : ℂ) := by
    exact_mod_cast hτ
  induction μ using Fin.cases with
  | zero =>
    simp only [sdModelSoftWickArg, sdModelShiftedWickArg, sdComplexLine, loopMomenta, Fin.cons_zero,
      sdWickLine, mul_sub, Finset.sum_sub_distrib, hc, sdSoftOffset, one_mul, ofReal_sub, ite_true]
    ring
  | succ μ =>
    simp only [sdModelSoftWickArg, sdModelShiftedWickArg, sdComplexLine, loopMomenta, Fin.cons_succ,
      sdWickLine, sdSoftOffset, sdModel_softSpatialShift_zero, Pi.zero_apply, ofReal_zero,
      sub_zero, add_zero,
      Fin.succ_ne_zero, ite_false]

end QED.ChainProof.SetDModel
