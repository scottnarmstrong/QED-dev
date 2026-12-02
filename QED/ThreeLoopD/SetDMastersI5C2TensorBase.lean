/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Tensor

/-!
# Finite parts of tensor word products

A shuffle product has empty-word coefficient equal to the product
of the two empty-word coefficients. This determines the base
finite part without distributing the radial endpoint expansion.
-/

public section

open Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2TensorTerm

open I5C2Pole

/-- Rational base terms of a single tensor monomial. -/
@[expose] def baseTermsSingle (p : I5C2TensorTerm) : List ScaleBaseTerm :=
  if p.2.2.1.isEmpty then
    (freezeScaleBase ((scaleEndpointBase p.2.2.2).getD [])).map
      (fun q => (p.1 * q.1, p.2.1 ++ q.2))
  else []

/-- Collect the finite part of the tensor expression at the radial base. -/
@[expose] def baseTerms (L : List I5C2TensorTerm) : List ScaleBaseTerm :=
  i5C2NormalizeBalanced 8 12 (i5C2ListCode 9 i5C2ScalarCode)
    ((L.flatMap baseTermsSingle).map (fun p => (p.1, i5C2SortScalars p.2)))

private theorem eval_baseTerms (ρ : ℂ) (L : List I5C2TensorTerm) :
    i5C2EvalSum (fun m => (m.map (i5C2ScalePeriods ρ)).prod) (baseTerms L) =
      i5C2EvalSum (fun m => (m.map (i5C2ScalePeriods ρ)).prod) (L.flatMap baseTermsSingle) := by
  rw [baseTerms, i5C2_evalSum_normalizeBalanced]
  simp only [i5C2EvalSum, List.map_map, Function.comp_def, i5C2_prod_sortScalars]

private noncomputable def scaleProjection (p : I5C2TensorTerm) : I5C2ScaleTerm :=
  (p.1, p.2.1, p.2.2.1)

private noncomputable def asScale (L : List I5C2TensorTerm) : List I5C2ScaleTerm :=
  L.flatMap (fun p => I5C2ScaleTerm.mul [scaleProjection p] (endpointExpansion 5 p.2.2.2))

private theorem eval_asScale {s : ℝ} (hs : s ∈ Ioo 0 1) (ρ : ℂ) (L : List I5C2TensorTerm)
    (hL : L.all ready = true) :
    I5C2ScaleTerm.eval (i5C2ScalePeriods ρ) s (asScale L) = eval ρ s L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hb := Bool.and_eq_true_iff.mp (show ready p && L.all ready = true from hL)
    simp only [asScale] at ih ⊢
    rw [List.flatMap_cons, I5C2ScaleTerm.eval_append, ih hb.2,
      I5C2ScaleTerm.eval_mul hs,
      ← iterated_one_eq_endpointExpansion 5 p.2.2.2 ρ
        (ready_convergent hb.1) (ready_endpoint hb.1) hs]
    simp [I5C2ScaleTerm.eval, I5C2ScaleTerm.coefficient, scaleProjection, eval, termValue,
      coefficient]

private theorem baseValue_shufflePair (F : I5C2OuterScalar → ℂ) (p q : I5C2ScaleTerm) :
    I5C2ScaleTerm.baseValue F
      ((shuffle p.2.2 q.2.2).map fun w => (p.1 * q.1, p.2.1 ++ q.2.1, w)) =
      (if p.2.2 = [] ∧ q.2.2 = [] then
        I5C2ScaleTerm.coefficient F p * I5C2ScaleTerm.coefficient F q else 0) := by
  by_cases h : p.2.2 = [] ∧ q.2.2 = []
  · rw [ite_eq_left h, h.1, h.2, shuffle_nil_left]
    simp only [I5C2ScaleTerm.baseValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ite_true, add_zero, I5C2ScaleTerm.coefficient, Rat.cast_mul, List.map_append,
      List.prod_append]
    ring
  · rw [ite_eq_right h]
    unfold I5C2ScaleTerm.baseValue
    rw [List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    have hn : w ≠ [] := by
      intro he
      have ht := length_of_mem_shuffle hw
      rw [he, List.length_nil] at ht
      exact h ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
    exact ite_eq_right hn

private theorem baseValue_mul_singleton (F : I5C2OuterScalar → ℂ) (p : I5C2ScaleTerm)
    (L : List I5C2ScaleTerm) :
    I5C2ScaleTerm.baseValue F (I5C2ScaleTerm.mul [p] L) =
      (if p.2.2 = [] then I5C2ScaleTerm.coefficient F p * I5C2ScaleTerm.baseValue F L else 0) := by
  simp only [I5C2ScaleTerm.mul, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  induction L with
  | nil =>
    simp [I5C2ScaleTerm.baseValue]
  | cons q L ih =>
    simp only [List.flatMap_cons, I5C2ScaleTerm.baseValue_append, baseValue_shufflePair, ih]
    by_cases h : p.2.2 = []
    · simp [h, I5C2ScaleTerm.baseValue, mul_add]
    · simp [h]

private theorem baseValue_endpoint (F : I5C2OuterScalar → ℂ) (n : ℕ) (w : List I5C2Pole) :
    I5C2ScaleTerm.baseValue F (endpointExpansion (n + 1) w) =
      i5C2EvalSum (fun m => (m.map F).prod) (freezeScaleBase ((scaleEndpointBase w).getD [])) := by
  simp only [endpointExpansion, I5C2ScaleTerm.baseValue_append, I5C2ScaleTerm.baseValue_ofScalars]
  suffices hh : I5C2ScaleTerm.baseValue F ((scaleEndpointSteps w).flatMap
      (fun p => I5C2ScaleTerm.prepend p.1 p.2.1 (endpointExpansion n p.2.2))) = 0 by
    rw [hh, add_zero]
  induction scaleEndpointSteps w with
  | nil => rfl
  | cons p L ih =>
    rw [List.flatMap_cons, I5C2ScaleTerm.baseValue_append, I5C2ScaleTerm.baseValue_prepend, ih,
      add_zero]

private theorem eval_base_single (ρ : ℂ) (p : I5C2TensorTerm) :
    I5C2ScaleTerm.baseValue (i5C2ScalePeriods ρ)
        (I5C2ScaleTerm.mul [scaleProjection p] (endpointExpansion 5 p.2.2.2)) =
      i5C2EvalSum (fun m => (m.map (i5C2ScalePeriods ρ)).prod) (baseTermsSingle p) := by
  rcases p with ⟨c,m,w,u⟩
  rw [baseValue_mul_singleton, show (5 : ℕ) = 4 + 1 by rfl, baseValue_endpoint]
  cases w with
  | nil =>
    simp only [baseTermsSingle, scaleProjection, List.isEmpty_nil, ite_true]
    generalize freezeScaleBase ((scaleEndpointBase u).getD []) = L
    induction L with
    | nil => simp [i5C2EvalSum]
    | cons q L ih =>
      simp only [i5C2EvalSum, List.map_cons, List.sum_cons, I5C2ScaleTerm.coefficient,
        Rat.cast_mul, List.map_append, List.prod_append] at ih ⊢
      rw [← ih]
      ring
  | cons a w =>
    simp [baseTermsSingle, scaleProjection, i5C2EvalSum]

private theorem baseValue_asScale (ρ : ℂ) (L : List I5C2TensorTerm) :
    I5C2ScaleTerm.baseValue (i5C2ScalePeriods ρ) (asScale L) =
      i5C2EvalSum (fun m => (m.map (i5C2ScalePeriods ρ)).prod) (baseTerms L) := by
  rw [eval_baseTerms]
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [asScale] at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, I5C2ScaleTerm.baseValue_append,
      i5C2_evalSum_append, eval_base_single, ih]

/-- The constant term of the tensor asymptotic polynomial is the computed finite part. -/
theorem exists_polynomial_eval_tensor (ρ : ℂ) (L : List I5C2TensorTerm) (hL : L.all ready = true) :
    ∃ P : Polynomial ℂ, P.eval 0 =
      i5C2EvalSum (fun m => (m.map (i5C2ScalePeriods ρ)).prod) (baseTerms L) ∧
      Tendsto (fun s => eval ρ s L - P.eval (log s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨P, eP, hP⟩ := I5C2ScaleTerm.exists_polynomial_eval (i5C2ScalePeriods ρ) (asScale L)
  refine ⟨P, eP.trans (baseValue_asScale ρ L), ?_⟩
  apply hP.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  rw [eval_asScale hs ρ L hL]

end QED.ThreeLoopD.I5C2TensorTerm
