/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelClearedWord
public import QED.ChainProof.SetDModelParentPolynomial
public import QED.ChainProof.SetDWordTracePauli
import QED.ChainProof.SetDModelPolynomialIdentity

/-!
# The polynomial numerator of the projected physical sum

The trace comparison is stated on real regular loop momenta. After clearing
the common parent denominator it implies equality in the loop polynomial
ring, which also supplies equality on the shifted Wick contour.
-/

public section

open Complex Matrix MvPolynomial
open QED.Dirac QED.Algebra.IBPCert
open QED.ChainProof.SetDPauli QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.ChainProof.SetDWordTrace
open QED.Integration.LoopParam
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopD.SetDCertFull
open QED.ThreeLoopD.SetDLift (sdParent sdMergedNumerator sdScaleless)
open QED.TwoLoop.Bridge QED.TwoLoop.PauliZero

namespace QED.ChainProof.SetDModel

private abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Tensor := Fin 4 → Fin 4 → Spin

private theorem rest_spin : electronNumerator 1 (restMomentum 1) = sdRestSpinSum := by
  have h : Dirac.slash (restMomentum 1) = -gamma 0 := by
    simp [Dirac.slash, restMomentum, Minkowski.lower_eq, Fin.sum_univ_four]
  simp [electronNumerator, sdRestSpinSum, h]

private theorem transverse (a b : Fin 4) :
    pauliTransverseMetric 1 a b = if a = 0 then 0 else if b = a then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliTransverseMetric, Minkowski.metric, Minkowski.lower_eq, restMomentum]

private noncomputable def projectorWeight (u ρ : Fin 4) : Spin :=
  let p := restMomentum 1
  let N := electronNumerator 1 p
  let P := pauliTransverseMetric 1
  N * ((4 : ℂ) • gammaLower ρ +
      (-(2 : ℂ) * (Minkowski.lower (p + p) ρ : ℂ)) • (1 : Spin)) *
    (∑ b, (P u b : ℂ) • gamma b) +
    N * ((2 * (P u ρ : ℂ)) • (1 : Spin)) * N

private theorem projectorWeight_zero (ρ : Fin 4) : projectorWeight 0 ρ = 0 := by
  simp [projectorWeight, transverse]

private theorem projectorWeight_spatial (u ρ : Fin 4) (hu : u ≠ 0) :
    projectorWeight u ρ = -sdCovRestWeight u ρ := by
  have hb : (∑ b, (pauliTransverseMetric 1 u b : ℂ) • gamma b) = gamma u := by
    simp [transverse, hu, apply_ite (fun x : ℝ => (x : ℂ)), ite_smul]
  have hc : -(2 : ℂ) * (Minkowski.lower (restMomentum 1 + restMomentum 1) ρ : ℂ) =
      if ρ = 0 then 4 else 0 := by
    fin_cases ρ <;> norm_num [restMomentum, Minkowski.lower_eq]
  rw [projectorWeight, sdCovRestWeight]
  rw [rest_spin, hb, hc]
  simp only [transverse, hu, ite_false]
  simp only [neg_add, neg_neg, Matrix.mul_smul, Matrix.mul_one, ← neg_smul]
  by_cases h : ρ = u <;> norm_num [h]

/-- At unit mass the Pauli projection is a finite sum over the spatial indices. -/
theorem sdModel_unit_project (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    covariantPauliValue 1 1 W = (-1 / 48 : ℂ) * ∑ u : Fin 3, ∑ ρ : Fin 3,
      (W u.succ ρ.succ * sdCovRestWeight u.succ ρ.succ).trace := by
  rw [covariantPauliValue_eq_transverse]
  simp only [Complex.ofReal_one, one_pow, mul_one, one_mul]
  change ((∑ u, ∑ ρ, (W u ρ * projectorWeight u ρ).trace) / (4 : ℂ) ^ 2) / 3 = _
  rw [Fin.sum_univ_succ]
  simp only [projectorWeight_zero, Matrix.mul_zero, Matrix.trace_zero, Finset.sum_const_zero,
    zero_add]
  simp_rw [projectorWeight_spatial _ _ (Fin.succ_ne_zero _), Matrix.mul_neg,
    Matrix.trace_neg, Finset.sum_neg_distrib]
  have ht (u : Fin 3) : (∑ ρ, (W u.succ ρ * sdCovRestWeight u.succ ρ).trace) =
      ∑ ρ : Fin 3, (W u.succ ρ.succ * sdCovRestWeight u.succ ρ.succ).trace := by
    rw [Fin.sum_univ_succ, sdCovRestWeight_temporal _ (Fin.succ_ne_zero u)]
    simp
  simp_rw [ht]
  ring

/-- Spatial rest-frame projection over the loop polynomial ring. -/
@[expose] noncomputable def sdModelProjectPolynomial
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3 × Fin 4) ℂ)) :
    MvPolynomial (Fin 3 × Fin 4) ℂ :=
  C (-1 / 48 : ℂ) * ∑ u : Fin 3, ∑ ρ : Fin 3, ∑ α : Fin 4, ∑ β : Fin 4,
    W u.succ ρ.succ α β * C (sdCovRestWeight u.succ ρ.succ β α)

/-- The finite spatial projection commutes with polynomial evaluation. -/
theorem sdModel_eval_projectPolynomial (z : Fin 3 × Fin 4 → ℂ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3 × Fin 4) ℂ)) :
    eval z (sdModelProjectPolynomial W) =
      covariantPauliValue 1 1 (fun μ ρ => Matrix.of fun α β => eval z (W μ ρ α β)) := by
  simp only [sdModelProjectPolynomial, map_mul, eval_C, map_sum, sdModel_unit_project,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]

/-- The completed trace numerator at the smaller DR parent. -/
@[expose] noncomputable def sdModelDRParentPolynomial : MvPolynomial (Fin 3 × Fin 4) ℂ :=
  (sdMergedNumerator.map fun t =>
    C (Poly.eval (4 : ℂ) t.2) * ∏ i, sdModelFamilyDenPolynomial i ^ t.1 i).sum

/-- The projected soft tensor, with each spin word put over the common model parent. -/
@[expose] noncomputable def sdModelClearedTensor :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3 × Fin 4) ℂ) :=
  fun μ ρ => Matrix.of fun α β =>
    C (sdSoftVertexNorm 1) * ∑ o : Bool, ∑ g : Fin 3,
      ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4,
        ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
          ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
            sdModelClearedWord o g j bump ρ (sdParamSpinPairs a b)
              ((∏ i, sdParamPhotonFactor ![u₀, u₁, u₂] i false) *
                sdParamSpinCoeff (fun i => Dirac.gamma (![u₀, u₁, u₂] i))
                  (sdParamGammas o g ![u₀, u₁, u₂] (Dirac.gamma μ)) α β a b)

private theorem parent_plus_extra (i : Fin 9) :
    (sdModelCommonParent i : ℤ) = sdParent i + (![0, 0, 0, 0, 0, 1, 1, 1, 0] : Fin 9 → ℤ) i := by
  fin_cases i <;> decide +kernel

private theorem prod_extra (D : Fin 9 → ℂ) (hD : ∀ i, D i ≠ 0) :
    (∏ i, D i ^ sdModelCommonParent i) =
      (∏ i, D i ^ sdParent i) * (D 5 * D 6 * D 7) := by
  simp_rw [← zpow_natCast, parent_plus_extra, zpow_add₀ (hD _)]
  rw [Finset.prod_mul_distrib]
  simp [Fin.prod_univ_succ, mul_assoc]

/-- The common-parent numerator identity as polynomials in the loop momenta. -/
theorem sdModel_pauliPolynomial_eq :
    sdModelProjectPolynomial sdModelClearedTensor =
      C (sdWordTraceCoeff / 48) *
        (sdModelDRParentPolynomial * (sdModelFamilyDenPolynomial 5 *
          sdModelFamilyDenPolynomial 6 * sdModelFamilyDenPolynomial 7)) := by
  apply sdModel_polynomial_eq_of_regular_eval sdModelFamilyDenPolynomial
    sdModel_familyDenPolynomial_ne_zero
  intro k hk
  let z : Fin 3 × Fin 4 → ℂ := fun j => (k j.1 j.2 : ℂ)
  let D := sdTraceDen (Complex.ofReal ∘ k 0) (Complex.ofReal ∘ k 1) (Complex.ofReal ∘ k 2)
  have he (i : Fin 9) : eval z (sdModelFamilyDenPolynomial i) = D i :=
    sdModel_eval_familyDenPolynomial i z
  have hd (i : Fin 9) : D i ≠ 0 := by
    rw [← he i]
    exact hk i
  let b := ∏ i, D i ^ sdModelCommonParent i
  let T := ∑ o : Bool, ∑ g : Fin 3, sdPhysicalSoftKernel o g (sdWordTraceUnroute o k)
  have hWord (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool) (ρ : Fin 4)
      (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) :
      eval z (sdModelClearedWord o g j bump ρ rs K) =
        b * sdParamWordKernel o g 0 1 1 0 (restMomentum 1) 0 (sdRaisedDirection ρ)
          false (some bump) j rs K (sdWordTraceUnroute o k) :=
    sdModel_eval_clearedWord o g j bump ρ rs K k hd
  have hv : (fun μ ρ => Matrix.of fun α β => eval z (sdModelClearedTensor μ ρ α β)) =
      b • T := by
    funext μ ρ
    ext α β
    simp only [sdModelClearedTensor, Matrix.of_apply, map_mul, eval_C, map_sum,
      T, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.sum_apply,
      sdPhysicalSoftKernel]
    simp_rw [hWord]
    simp only [← Finset.mul_sum]
    ring
  change eval z _ = eval z _
  rw [sdModel_eval_projectPolynomial, hv]
  have hs : covariantPauliValue 1 1 (b • T) = b * covariantPauliValue 1 1 T := by
    simp only [sdModel_unit_project, Pi.smul_apply, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hs, sdWordTrace_pauli_sum k hd]
  change (∏ i, D i ^ sdModelCommonParent i) * (sdWordTraceCoeff / 48 *
    (LinComb.eval (sdTraceEvalLabel D) 4 sdTarget +
      LinComb.eval (sdTraceEvalLabel D) 4 sdScaleless)) = _
  rw [prod_extra D hd]
  have hnum : eval z sdModelDRParentPolynomial =
      (sdMergedNumerator.map fun t =>
        Poly.eval (4 : ℂ) t.2 * ∏ i, D i ^ t.1 i).sum := by
    simp only [sdModelDRParentPolynomial, map_list_sum, List.map_map, Function.comp_def,
      map_mul, eval_C, map_prod, map_pow, he]
  simp only [map_mul, eval_C, he, hnum, ← sdModel_mergedNumerator_eval_clear D hd]
  change _ = _ * (_ * (D 5 * D 6 * D 7))
  ring

end QED.ChainProof.SetDModel
