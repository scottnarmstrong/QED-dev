/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovRepresentatives
public import QED.ThreeLoopD.SetDTraceCovDen
public import QED.ThreeLoopD.SetDTraceDataCheck
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! # The transverse set (d) trace at dimension four -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.IBPCert QED.ThreeLoopD.SetDCertFull

/-- An insertion evaluated with the reciprocal of its own propagator denominators. -/
@[expose] noncomputable def sdTraceWeightedInsertion (σ : Fin 6) (j : Fin 4)
    (k₁ k₂ L : Fin 4 → ℂ) : ℂ :=
  sdTraceInsertion σ j k₁ k₂ L sdCovRestWeight *
    sdTraceEvalLabel (sdTraceDen k₁ k₂ L) (sdTraceInsertionLabel σ j)

private theorem paired_insertion (σ τ : Fin 6) (j k : Fin 4) (k₁ k₂ L : Fin 4 → ℂ)
    (hlabel : sdTraceInsertionLabel σ j = sdTraceInsertionLabel τ k)
    (h : ∀ a u ρ, sdTraceClosed σ j k₁ k₂ L a u ρ = -sdTraceClosed τ k k₁ k₂ L a ρ u) :
    sdTraceWeightedInsertion σ j k₁ k₂ L = sdTraceWeightedInsertion τ k k₁ k₂ L := by
  rw [sdTraceWeightedInsertion, sdTraceWeightedInsertion, hlabel,
    sdTraceInsertion_eq_of_reversedClosed σ τ j k k₁ k₂ L h]

private theorem pair1322 (k₁ k₂ L : Fin 4 → ℂ) :
    sdTraceWeightedInsertion 1 2 k₁ k₂ L = sdTraceWeightedInsertion 0 2 k₁ k₂ L :=
  paired_insertion _ _ _ _ k₁ k₂ L (by decide +kernel) (sdTraceClosedReverse_132_2 k₁ k₂ L)

private theorem pair2131 (k₁ k₂ L : Fin 4 → ℂ) :
    sdTraceWeightedInsertion 2 1 k₁ k₂ L = sdTraceWeightedInsertion 0 1 k₁ k₂ L :=
  paired_insertion _ _ _ _ k₁ k₂ L (by decide +kernel) (sdTraceClosedReverse_213_1 k₁ k₂ L)

private theorem pair2312 (k₁ k₂ L : Fin 4 → ℂ) :
    sdTraceWeightedInsertion 3 2 k₁ k₂ L = sdTraceWeightedInsertion 2 2 k₁ k₂ L :=
  paired_insertion _ _ _ _ k₁ k₂ L (by decide +kernel) (sdTraceClosedReverse_231_2 k₁ k₂ L)

private theorem pair2313 (k₁ k₂ L : Fin 4 → ℂ) :
    sdTraceWeightedInsertion 3 3 k₁ k₂ L = sdTraceWeightedInsertion 1 3 k₁ k₂ L :=
  paired_insertion _ _ _ _ k₁ k₂ L (by decide +kernel) (sdTraceClosedReverse_231_3 k₁ k₂ L)

private theorem pair3123 (k₁ k₂ L : Fin 4 → ℂ) :
    sdTraceWeightedInsertion 4 3 k₁ k₂ L = sdTraceWeightedInsertion 2 3 k₁ k₂ L :=
  paired_insertion _ _ _ _ k₁ k₂ L (by decide +kernel) (sdTraceClosedReverse_312_3 k₁ k₂ L)

private theorem pair3213 (k₁ k₂ L : Fin 4 → ℂ) :
    sdTraceWeightedInsertion 5 3 k₁ k₂ L = sdTraceWeightedInsertion 0 3 k₁ k₂ L :=
  paired_insertion _ _ _ _ k₁ k₂ L (by decide +kernel) (sdTraceClosedReverse_321_3 k₁ k₂ L)

private theorem sum_insertions_representatives (k₁ k₂ L : Fin 4 → ℂ)
    (hD : ∀ i, sdTraceDen k₁ k₂ L i ≠ 0) :
    (∑ σ : Fin 6, sdCovNumerator σ k₁ k₂ L / sdCovDenominator σ k₁ k₂ L) =
      2 * (sdCovNumerator 0 k₁ k₂ L / sdCovDenominator 0 k₁ k₂ L +
        sdTraceWeightedInsertion 1 3 k₁ k₂ L +
        sdTraceWeightedInsertion 2 2 k₁ k₂ L +
        sdTraceWeightedInsertion 2 3 k₁ k₂ L) := by
  have H (σ : Fin 6) := sdCov_eq_sum_insertions σ k₁ k₂ L hD
  have i1 : (0 : Fin 5).succ = (1 : Fin 6) := rfl
  have i2 : (0 : Fin 4).succ.succ = (2 : Fin 6) := rfl
  have i3 : (0 : Fin 3).succ.succ.succ = (3 : Fin 6) := rfl
  have i4 : (0 : Fin 2).succ.succ.succ.succ = (4 : Fin 6) := rfl
  have i5 : (0 : Fin 1).succ.succ.succ.succ.succ = (5 : Fin 6) := rfl
  have s0 : sdTraceActiveSlots 0 = [1, 2, 3] := rfl
  have s1 : sdTraceActiveSlots 1 = [2, 3] := rfl
  have s2 : sdTraceActiveSlots 2 = [1, 2, 3] := rfl
  have s3 : sdTraceActiveSlots 3 = [2, 3] := rfl
  have s4 : sdTraceActiveSlots 4 = [3] := rfl
  have s5 : sdTraceActiveSlots 5 = [3] := rfl
  simp only [H, ← sdTraceWeightedInsertion.eq_def, Fin.sum_univ_succ, Fin.sum_univ_zero,
    i1, i2, i3, i4, i5, s0, s1, s2, s3, s4, s5, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [pair1322, pair2131, pair2312, pair2313, pair3123, pair3213]
  ring

private noncomputable def pd1Total : LinComb :=
  LinComb.sumTree 14 ((List.range 10).map pd1FourBlock)

private theorem representative_coefficients :
    LinComb.sumTree 14 [LinComb.smul [32] sdTracePD1Coeffs123,
      LinComb.smul [2] (LinComb.sumTree 14 sdTraceLabel132Data3),
      LinComb.smul [2] (LinComb.sumTree 14 sdTraceLabel213Data2),
      LinComb.smul [2] (LinComb.sumTree 14 sdTraceLabel213Data3)] =
      LinComb.smul [16] pd1Total := by decide +kernel

private theorem pd1Total_constant : ∀ t ∈ pd1Total, t.2.length ≤ 1 := by decide +kernel

private theorem eval_constant_poly {K : Type*} [CommRing K] (d : K)
    (p : Poly) (h : p.length ≤ 1) : Poly.eval 0 p = Poly.eval d p := by
  rcases p with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · simp
  · simp at h

private theorem pd1Total_eval (J : List ℤ → ℂ) :
    LinComb.eval J 0 pd1Total =
      LinComb.eval J 4 sdTarget + LinComb.eval J 4 pd1ScalelessRemainder := by
  have H (l : LinComb) (h : ∀ t ∈ l, t.2.length ≤ 1) :
      LinComb.eval J 0 l = LinComb.eval J 4 l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [LinComb.eval_cons, LinComb.eval_cons, eval_constant_poly 4 _ (h a (by simp)),
        ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
  rw [H pd1Total pd1Total_constant, pd1Total, LinComb.eval_sumTree]
  exact pd1_trace_data_four J

/-- The covariant set (d) numerator, summed over all six orderings at dimension
four, equals the projected label combination up to the two scaleless terms. -/
theorem sdCovTrace_eq_sdTarget (k₁ k₂ L : Fin 4 → ℂ)
    (hD : ∀ i, sdTraceDen k₁ k₂ L i ≠ 0) :
    (∑ σ : Fin 6, sdCovNumerator σ k₁ k₂ L / sdCovDenominator σ k₁ k₂ L) =
      (1 / 48 : ℂ) *
        (LinComb.eval (sdTraceEvalLabel (sdTraceDen k₁ k₂ L)) 4 sdTarget +
          LinComb.eval (sdTraceEvalLabel (sdTraceDen k₁ k₂ L)) 4 pd1ScalelessRemainder) := by
  let J := sdTraceEvalLabel (sdTraceDen k₁ k₂ L)
  have E := congrArg (LinComb.eval J 0) representative_coefficients
  rw [LinComb.eval_sumTree] at E
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    LinComb.eval_smul, Poly.eval_cons, Poly.eval_nil, mul_zero, Int.cast_ofNat] at E
  rw [sum_insertions_representatives k₁ k₂ L hD, sdCov123_eq_pd1 k₁ k₂ L hD,
    sdTraceWeightedInsertion, sdTraceWeightedInsertion, sdTraceWeightedInsertion,
    sdTraceRepresentative132_3_eval k₁ k₂ L hD,
    sdTraceRepresentative213_2_eval k₁ k₂ L hD,
    sdTraceRepresentative213_3_eval k₁ k₂ L hD]
  change _ = (1 / 48 : ℂ) * (LinComb.eval J 4 sdTarget + _)
  rw [← pd1Total_eval J]
  linear_combination E / 768

end QED.ThreeLoopD.SetDTrace

end
