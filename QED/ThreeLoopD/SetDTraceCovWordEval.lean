/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovPairings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Matrix interpretation of the pairings for ordering 123 -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.DiracTrace QED.Dirac

/-- Substitution of momentum atoms and coordinate gamma atoms for the trace words. -/
@[expose] noncomputable def sdTraceVectors (k₁ k₂ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : ℕ → Fin 4 → ℂ
  | 0 => sdUnitRestMomentum
  | 1 => sdUnitRestMomentum - k₁
  | 2 => sdUnitRestMomentum - k₁ - k₂
  | 3 => L
  | 4 => L + k₁
  | 5 => L + k₁ + k₂
  | 6 => traceIndexVector (a 0)
  | 7 => traceIndexVector (a 1)
  | 8 => traceIndexVector (a 2)
  | 9 => traceIndexVector ρ
  | 10 => traceIndexVector u
  | _ => 0

/-- Matrix trace of a word of unit numerators and coordinate gammas. -/
@[expose] noncomputable def sdTraceFactorTrace (v : ℕ → Fin 4 → ℂ)
    (w : List (TraceFactor ℕ)) : ℂ :=
  Matrix.trace ((w.map (traceFactorMatrix v)).prod)

private theorem gamma_index_vector (i : Fin 4) : slashV (traceIndexVector i) = gamma i :=
  (gamma_eq_slashV i).symm

private theorem slashV_sd_rest : slashV sdUnitRestMomentum = -gamma 0 := by
  simp [slashV, Minkowski.metric, sdUnitRestMomentum, Fin.sum_univ_four]

private theorem gamma_lower_spatial (ρ : Fin 4) (hρ : ρ ≠ 0) : gammaLower ρ = gamma ρ := by
  rw [gammaLower_eq]
  fin_cases ρ <;> simp_all

/-- Spin-sandwiched commutator with both indices raised. -/
@[expose] noncomputable def sdTraceUpperCommutator (u ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  sdRestSpinSum * (gamma ρ * gamma u - gamma u * gamma ρ) * sdRestSpinSum

/-- The difference of the open words is the raised-index commutator trace. -/
theorem sdTraceOpenFactors_eval_upper (k₁ k₂ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) :
    let v := sdTraceVectors k₁ k₂ L a u ρ
    sdTraceFactorTrace v (sdTraceOpenFactors false) -
        sdTraceFactorTrace v (sdTraceOpenFactors true) =
      Matrix.trace (sdTraceOpen k₁ k₂ a * sdTraceUpperCommutator u ρ) := by
  simp only [sdTraceFactorTrace, sdTraceOpenFactors, sdTraceOpen, sdTraceUpperCommutator,
    Bool.false_eq_true, ite_false, ite_true,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    traceFactorMatrix, sdTraceVectors, gamma_index_vector, Int.cast_neg, Int.cast_one,
    neg_one_smul, slashV_sd_rest, neg_neg, ← sdRestSpinSum.eq_def, ← sub_eq_add_neg,
    ← sdUnitNumerator.eq_def, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  congr 1 <;> (conv_lhs => rw [Matrix.trace_mul_comm]) <;> simp only [Matrix.mul_assoc]

/-- At a spatial index, the raised-index commutator already has the P6 index placement. -/
theorem sdTraceUpperCommutator_of_spatial (u ρ : Fin 4) (hρ : ρ ≠ 0) :
    sdTraceUpperCommutator u ρ = sdRestCommutator u ρ := by
  rw [sdTraceUpperCommutator, sdRestCommutator, gamma_lower_spatial ρ hρ]

/-- The first coordinate of the spin-sandwiched projector vanishes on one index. -/
theorem sdTraceUpperCommutator_zero_right (u : Fin 4) :
    sdTraceUpperCommutator u 0 = 0 := by
  by_cases hu : u = 0
  · simp [sdTraceUpperCommutator, hu]
  · have h := sdRestCommutator_temporal u hu
    have hg : gammaLower 0 = -gamma 0 := by simp [gammaLower_eq]
    rw [sdRestCommutator, hg, Matrix.neg_mul, Matrix.mul_neg,
      ← neg_sub, Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero] at h
    simpa [sdTraceUpperCommutator, sub_eq_add_neg, add_comm] using h

/-- The other temporal index also gives zero. -/
theorem sdTraceUpperCommutator_zero_left (ρ : Fin 4) :
    sdTraceUpperCommutator 0 ρ = 0 := by
  have h := sdTraceUpperCommutator_zero_right ρ
  rw [sdTraceUpperCommutator] at h ⊢
  rw [← neg_sub, Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero]
  exact h

/-- The three closed words of ordering 123 give its inserted matrix traces. -/
theorem sdTraceClosedFactors_eval123 (j : Fin 4) (k₁ k₂ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) :
    sdTraceFactorTrace (sdTraceVectors k₁ k₂ L a u ρ) (sdTraceClosedFactors 0 j) =
      sdTraceClosed 0 j k₁ k₂ L a u ρ := by
  fin_cases j <;>
    simp [sdTraceFactorTrace, sdTraceClosedFactors, sdTraceClosed, sdTraceRouteSignInt,
      sdTraceRouteSign, sdTraceLoopOrder, sdTracePhotonOrder, sdTraceVectors, traceFactorMatrix,
      sdCanonicalLoop, sdUnitNumerator, gamma_index_vector, Matrix.mul_assoc, sub_eq_add_neg]

/-- Product of the two trace words in a single contraction summand. -/
@[expose] noncomputable def sdTraceWordProduct (σ : Fin 6) (j : Fin 4)
    (v : ℕ → Fin 4 → ℂ) : ℂ :=
  sdTraceFactorTrace v (sdTraceClosedFactors σ j) *
    (sdTraceFactorTrace v (sdTraceOpenFactors false) -
      sdTraceFactorTrace v (sdTraceOpenFactors true))

private theorem sum_spatial_pair (f : Fin 4 → Fin 4 → ℂ)
    (hu : ∀ ρ, f 0 ρ = 0) (hρ : ∀ u, f u 0 = 0) :
    (∑ u : Fin 4, ∑ ρ : Fin 4, traceIndexSign u * traceIndexSign ρ * f u ρ) =
      ∑ u : Fin 3, ∑ ρ : Fin 3, f u.succ ρ.succ := by
  rw [Fin.sum_univ_succ (f := fun u : Fin 4 =>
    ∑ ρ : Fin 4, traceIndexSign u * traceIndexSign ρ * f u ρ)]
  simp only [hu, mul_zero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fin.sum_univ_succ (f := fun ρ : Fin 4 =>
    traceIndexSign u.succ * traceIndexSign ρ * f u.succ ρ)]
  simp only [hρ, mul_zero, zero_add, traceIndexSign, Fin.succ_ne_zero, ite_false, one_mul]

/-- The transverse projection is the full metric contraction of both trace words, divided by 48. -/
theorem sdTraceInsertion_eq_wordProduct (σ : Fin 6) (j : Fin 4) (k₁ k₂ L : Fin 4 → ℂ)
    (hclosed : ∀ a u ρ,
      sdTraceFactorTrace (sdTraceVectors k₁ k₂ L a u ρ) (sdTraceClosedFactors σ j) =
        sdTraceClosed σ j k₁ k₂ L a u ρ) :
    sdTraceInsertion σ j k₁ k₂ L sdCovRestWeight =
      (1 / 48 : ℂ) *
        ∑ a₁ : Fin 4, ∑ a₂ : Fin 4, ∑ a₃ : Fin 4,
          traceIndexSign a₁ * traceIndexSign a₂ * traceIndexSign a₃ *
            ∑ u : Fin 4, ∑ ρ : Fin 4,
              traceIndexSign u * traceIndexSign ρ *
                sdTraceWordProduct σ j (sdTraceVectors k₁ k₂ L ![a₁, a₂, a₃] u ρ) := by
  have keepSpatial (a : Fin 3 → Fin 4) :
      (∑ u : Fin 4, ∑ ρ : Fin 4, traceIndexSign u * traceIndexSign ρ *
          sdTraceWordProduct σ j (sdTraceVectors k₁ k₂ L a u ρ)) =
        ∑ u : Fin 3, ∑ ρ : Fin 3,
          sdTraceClosed σ j k₁ k₂ L a u.succ ρ.succ *
            Matrix.trace (sdTraceOpen k₁ k₂ a * sdRestCommutator u.succ ρ.succ) := by
    simp only [sdTraceWordProduct, hclosed, sdTraceOpenFactors_eval_upper]
    rw [sum_spatial_pair]
    · simp only [sdTraceUpperCommutator_of_spatial _ _ (Fin.succ_ne_zero _)]
    · intro ρ
      rw [sdTraceUpperCommutator_zero_left, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
    · intro u
      rw [sdTraceUpperCommutator_zero_right, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
  have hsgn (i : Fin 4) : sdTraceMetricSign i = traceIndexSign i := rfl
  simp only [sdTraceInsertion, hsgn, keepSpatial,
    sdCovRestWeight_spatial _ _ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _),
    mul_neg, Matrix.trace_neg, Finset.sum_neg_distrib]
  ring

/-- At each inserted trace of ordering 123 the transverse projection is the
full metric contraction of the two trace words, divided by 48. -/
theorem sdTraceInsertion_eq_wordProduct123 (j : Fin 4) (k₁ k₂ L : Fin 4 → ℂ) :
    sdTraceInsertion 0 j k₁ k₂ L sdCovRestWeight =
      (1 / 48 : ℂ) *
        ∑ a₁ : Fin 4, ∑ a₂ : Fin 4, ∑ a₃ : Fin 4,
          traceIndexSign a₁ * traceIndexSign a₂ * traceIndexSign a₃ *
            ∑ u : Fin 4, ∑ ρ : Fin 4,
              traceIndexSign u * traceIndexSign ρ *
                sdTraceWordProduct 0 j (sdTraceVectors k₁ k₂ L ![a₁, a₂, a₃] u ρ) :=
  sdTraceInsertion_eq_wordProduct 0 j k₁ k₂ L
    (fun a u ρ => sdTraceClosedFactors_eval123 j k₁ k₂ L a u ρ)

end QED.ThreeLoopD.SetDTrace

end
