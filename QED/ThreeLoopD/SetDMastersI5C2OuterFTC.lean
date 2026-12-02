/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterWords
public import QED.ThreeLoopD.SetDMastersI5C2MPLLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QED.ThreeLoopD.SetDMastersI5C2FinitePart
import QED.Polylog.HPLLowWeight
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite parts of integrated outer word sums

An integrable derivative has a continuous integral up to both endpoints.
Its integral is the difference of the constants in the two logarithmic
polynomials of its word primitive.
-/

public section

open Set Filter Topology MeasureTheory Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

private noncomputable def lowerWordMonomial (w : List I5C2Pole) : Polynomial ℂ :=
  if AllZero (w.map shadow) then monomial w.length (w.length.factorial : ℂ)⁻¹ else 0

private theorem tendsto_iterated_sub_lowerWordMonomial {s : ℝ} (hs : s ∈ Ioo 0 1)
    (w : List I5C2Pole) :
    Tendsto (fun v => iterated s w v - (lowerWordMonomial w).eval (Real.log v : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  by_cases hw : AllZero (w.map shadow)
  · have he (v : ℝ) : iterated s w v = (lowerWordMonomial w).eval (Real.log v : ℂ) := by
      rw [iterated_of_allZero hw, hpl_of_allZero hw]
      simp only [lowerWordMonomial, ite_eq_left hw, eval_monomial, List.length_map]
      push_cast
      rw [div_eq_mul_inv, mul_comm]
    simpa only [he, sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0) (𝓝 0))
  · simpa only [lowerWordMonomial, ite_eq_right hw, eval_zero, sub_zero] using
      tendsto_iterated_zero hs hw

private theorem lowerWordMonomial_eval_zero (w : List I5C2Pole) :
    (lowerWordMonomial w).eval 0 = if w = [] then 1 else 0 := by
  cases w with
  | nil => simp [lowerWordMonomial, allZero_nil]
  | cons a w =>
    by_cases hw : AllZero ((a :: w).map shadow)
    · simp only [lowerWordMonomial, ite_eq_left, hw]; simp
    · simp only [lowerWordMonomial, hw]; simp

private noncomputable def upperWordPolynomial (s : ℝ) (w : List I5C2Pole) :
    Polynomial ℂ :=
  ((endpointTerms w).map fun p => monomial p.1 ((p.2.1 : ℂ) * iterated s p.2.2 1)).sum

private theorem upperWordPolynomial_eval (s : ℝ) (w : List I5C2Pole) (q : ℂ) :
    (upperWordPolynomial s w).eval q =
      evalEndpointTerms q (fun u => iterated s u 1) (endpointTerms w) := by
  unfold upperWordPolynomial evalEndpointTerms
  induction endpointTerms w with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, eval_add, eval_monomial, ih]
    ring

private theorem tendsto_iterated_sub_upperWordPolynomial {s : ℝ} (hs : s ∈ Ioo 0 1)
    (w : List I5C2Pole) :
    Tendsto (fun v => iterated s w v - (upperWordPolynomial s w).eval (Real.log (1 - v) : ℂ))
      (𝓝[<] 1) (𝓝 0) := by
  apply (tendsto_iterated_sub_endpointPolynomial hs w).congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
  rw [upperWordPolynomial_eval, iterated_one_singleton hs hv]

private noncomputable def weightedPolynomial (P : List I5C2Pole → Polynomial ℂ)
    (L : List (ℂ × List I5C2Pole)) : Polynomial ℂ :=
  (L.map fun p => C p.1 * P p.2).sum

private theorem tendsto_weightedPolynomial {s : ℝ} {a : Filter ℝ}
    (P : List I5C2Pole → Polynomial ℂ) (z : ℝ → ℂ)
    (hp : ∀ w, Tendsto (fun v => iterated s w v - (P w).eval (z v)) a (𝓝 0))
    (L : List (ℂ × List I5C2Pole)) :
    Tendsto (fun v => evalDeletions s L v - (weightedPolynomial P L).eval (z v)) a (𝓝 0) := by
  induction L with
  | nil =>
    change Tendsto (fun v => (0 : ℂ) - (0 : Polynomial ℂ).eval (z v)) a (𝓝 0)
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) a (𝓝 0))
  | cons p L ih =>
    have h := (hp p.2).const_mul p.1 |>.add ih
    rw [mul_zero, zero_add] at h
    apply h.congr'
    exact Filter.Eventually.of_forall fun v => by
      simp only [weightedPolynomial, evalDeletions, List.map_cons, List.sum_cons, eval_add,
        eval_mul, eval_C]
      ring

/-- Constant part of the upper endpoint expansion for the weighted words. -/
@[expose] noncomputable def wordUpperConstant (s : ℝ) (L : List (ℂ × List I5C2Pole)) : ℂ :=
  (L.map fun p => p.1 * evalEndpointTerms 0 (fun u => iterated s u 1) (endpointTerms p.2)).sum

private theorem weightedLowerPolynomial_eval_zero (L : List (ℂ × List I5C2Pole)) :
    (weightedPolynomial lowerWordMonomial L).eval 0 = wordConstant L := by
  induction L with
  | nil => simp [weightedPolynomial, wordConstant]
  | cons p L ih =>
    simp only [weightedPolynomial, wordConstant, List.map_cons, List.sum_cons] at ih ⊢
    rw [eval_add, eval_mul, eval_C, lowerWordMonomial_eval_zero, ih]
    split <;> simp

private theorem weightedUpperPolynomial_eval_zero (s : ℝ) (L : List (ℂ × List I5C2Pole)) :
    (weightedPolynomial (upperWordPolynomial s) L).eval 0 = wordUpperConstant s L := by
  induction L with
  | nil => simp [weightedPolynomial, wordUpperConstant]
  | cons p L ih =>
    simp only [weightedPolynomial, wordUpperConstant, List.map_cons, List.sum_cons] at ih ⊢
    rw [eval_add, eval_mul, eval_C, upperWordPolynomial_eval, ih]

/-- Integrate a word derivative by taking the finite parts of its primitive. -/
theorem integral_of_evalDeletions_derivative {s : ℝ} (hs : s ∈ Ioo 0 1)
    (L : List (ℂ × List I5C2Pole)) {f : ℝ → ℂ}
    (hi : IntervalIntegrable f volume 0 1)
    (hd : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt (evalDeletions s L) (f v) v) :
    (∫ v in (0 : ℝ)..1, f v) = wordUpperConstant s L - wordConstant L := by
  let G := fun v : ℝ => ∫ t in (0 : ℝ)..v, f t
  let c := evalDeletions s L (1 / 2) - G (1 / 2)
  have hc : ∀ v ∈ Ioo (0 : ℝ) 1, evalDeletions s L v = c + G v := by
    intro v hv
    let x : ℝ := 1 / 2
    have hx : x ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num [x]
    have hsub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
        IntervalIntegrable f volume 0 u :=
      hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hu.1.le, hu.2.le⟩))
    have hI := (hsub hx).symm.trans (hsub hv)
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hd y (ordConnected_Ioo.uIcc_subset hx hv hy)) hI
    have hG := intervalIntegral.integral_add_adjacent_intervals (hsub hx) hI
    change evalDeletions s L v = evalDeletions s L x - G x + G v
    change G x + (∫ t in x..v, f t) = G v at hG
    rw [hF] at hG
    rw [← hG]
    ring
  have hG : ContinuousOn G (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hi
  have h0 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := by
    apply (hG 0 (by norm_num)).tendsto.mono_left
    apply le_inf nhdsWithin_le_nhds
    exact le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
  have h1 : Tendsto G (𝓝[<] 1) (𝓝 (G 1)) := by
    apply (hG 1 (by norm_num)).tendsto.mono_left
    apply le_inf nhdsWithin_le_nhds
    exact le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
  have hL := tendsto_weightedPolynomial lowerWordMonomial (fun v => (Real.log v : ℂ))
    (tendsto_iterated_sub_lowerWordMonomial hs) L
  have hU := tendsto_weightedPolynomial (upperWordPolynomial s)
    (fun v => (Real.log (1 - v) : ℂ)) (tendsto_iterated_sub_upperWordPolynomial hs) L
  have eL : (weightedPolynomial lowerWordMonomial L).eval 0 = c + G 0 := by
    apply i5C2_polynomial_eval_log_limit
    have ht := (h0.const_add c).sub hL
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
    rw [hc v hv]
    ring
  have eU : (weightedPolynomial (upperWordPolynomial s) L).eval 0 = c + G 1 := by
    apply i5C2_polynomial_eval_log_one_sub_limit
    have ht := (h1.const_add c).sub hU
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
    rw [hc v hv]
    ring
  rw [weightedLowerPolynomial_eval_zero] at eL
  rw [weightedUpperPolynomial_eval_zero] at eU
  have hz : G 0 = 0 := intervalIntegral.integral_same
  change G 1 = _
  rw [eU, eL, hz]
  ring

end QED.ThreeLoopD.I5C2Pole
