/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterDensity
public import QED.ThreeLoopD.SetDMastersI5C2NormalizeBalanced
import Mathlib.Data.Nat.Pairing

/-!
# Exact upper-endpoint collection

The primitive words all have positive length, so their lower finite
part is zero. At the upper endpoint only the constant terms of the
endpoint shuffle polynomials contribute.
-/

public section

open Set Real QED.Polylog MeasureTheory

namespace QED.ThreeLoopD

/-- Order code for the scalar factors. -/
@[expose] def i5C2ScalarCode : I5C2OuterScalar → ℕ
  | .logP => 0
  | .logY => 1
  | .logOneAddP => 2
  | .negLi2P => 3
  | .logTwo => 4
  | .zetaTwo => 5
  | .zetaThree => 6
  | .residueRatio => 7

/-- Order code for the letters in an outer word. -/
@[expose] def i5C2PoleCode : I5C2Pole → ℕ
  | .zero => 0
  | .one => 1
  | .aboveOne => 2
  | .negInv => 3
  | .negSubInv => 4
  | .posImag => 5
  | .negImag => 6

/-- Encode a finite word using nonzero digits. -/
@[expose] def i5C2ListCode {α : Type} (base : ℕ) (key : α → ℕ) (L : List α) : ℕ :=
  L.foldr (fun a n => key a + 1 + base * n) 0

/-- Sort a scalar monomial to compare it independently of factor order. -/
@[expose] def i5C2SortScalars (L : List I5C2OuterScalar) : List I5C2OuterScalar :=
  i5C2OrderSort i5C2ScalarCode L

theorem i5C2_prod_sortScalars (F : I5C2OuterScalar → ℂ) (L : List I5C2OuterScalar) :
    ((i5C2SortScalars L).map F).prod = (L.map F).prod :=
  ((i5C2_orderSort_perm i5C2ScalarCode L).map F).prod_eq

/-- Collect outer words with their scalar monomials. -/
@[expose] def i5C2NormalizeOuter (L : List I5C2OuterTerm) : List I5C2OuterTerm :=
  i5C2NormalizeBalanced 13 13
    (fun p => Nat.pair (i5C2ListCode 9 i5C2ScalarCode p.1) (i5C2ListCode 8 i5C2PoleCode p.2))
    (L.map fun p => (p.1, i5C2SortScalars p.2.1, p.2.2))

/-- Evaluate weighted outer expressions at a chosen word functional. -/
@[expose] noncomputable def i5C2EvalOuterAt (s : ℝ) (G : List I5C2Pole → ℂ)
    (L : List I5C2OuterTerm) : ℂ :=
  i5C2EvalSum (fun p => (p.1.map (I5C2OuterScalar.value s)).prod * G p.2) L

theorem i5C2_evalOuterAt_normalize (s : ℝ) (G : List I5C2Pole → ℂ) (L : List I5C2OuterTerm) :
    i5C2EvalOuterAt s G (i5C2NormalizeOuter L) = i5C2EvalOuterAt s G L := by
  rw [i5C2EvalOuterAt, i5C2NormalizeOuter, i5C2_evalSum_normalizeBalanced]
  simp only [i5C2EvalOuterAt, i5C2EvalSum, List.map_map, Function.comp_def,
    i5C2_prod_sortScalars]

/-- The constant part of the upper endpoint shuffle polynomial, as weighted words. -/
@[expose] def i5C2RegularWords (w : List I5C2Pole) : List (ℚ × List I5C2Pole) :=
  ((I5C2Pole.endpointTerms w).filter fun p => p.1 == 0).map Prod.snd

theorem i5C2_regularWords_convergent {w u : List I5C2Pole} {c : ℚ}
    (hu : (c, u) ∈ i5C2RegularWords w) : ∀ t, u ≠ .one :: t := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hu
  have hh := I5C2Pole.endpointTerms_convergent w (List.mem_filter.mp hp).1
  have hu' : p.2.2 = u := congrArg Prod.snd he
  exact hu' ▸ hh

private theorem evalEndpointTerms_zero (G : List I5C2Pole → ℂ) (L : List I5C2Pole.EndpointTerm) :
    I5C2Pole.evalEndpointTerms 0 G L =
      i5C2EvalSum G ((L.filter fun p => p.1 == 0).map Prod.snd) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨n,c,w⟩
    cases n <;> simp [I5C2Pole.evalEndpointTerms, i5C2EvalSum] at ih ⊢
    all_goals rw [ih]

/-- Expand the regularized upper-endpoint words term by term. -/
@[expose] def i5C2RegularOuter (L : List I5C2OuterTerm) : List I5C2OuterTerm :=
  L.flatMap fun p => (i5C2RegularWords p.2.2).map (fun q => (p.1 * q.1, p.2.1, q.2))

private theorem eval_regular_single (s : ℝ) (G : List I5C2Pole → ℂ)
    (p : I5C2OuterTerm) (L : List (ℚ × List I5C2Pole)) :
    i5C2EvalOuterAt s G (L.map (fun q => (p.1 * q.1, p.2.1, q.2))) =
      I5C2OuterTerm.coefficient s p * i5C2EvalSum G L := by
  induction L with
  | nil => simp [i5C2EvalOuterAt, i5C2EvalSum]
  | cons q L ih =>
    simp only [i5C2EvalOuterAt, i5C2EvalSum, List.map_cons, List.sum_cons,
      I5C2OuterTerm.coefficient, Rat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem evalOuterAt_append (s : ℝ) (G : List I5C2Pole → ℂ) (L M : List I5C2OuterTerm) :
    i5C2EvalOuterAt s G (L ++ M) = i5C2EvalOuterAt s G L + i5C2EvalOuterAt s G M :=
  i5C2_evalSum_append _ L M

theorem i5C2_eval_regularOuter_function (s : ℝ) (G : List I5C2Pole → ℂ)
    (L : List I5C2OuterTerm) :
    i5C2EvalOuterAt s G (i5C2RegularOuter L) =
      i5C2EvalOuterAt s (fun w => i5C2EvalSum G (i5C2RegularWords w)) L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [i5C2RegularOuter] at ih ⊢
    simp only [List.flatMap_cons, evalOuterAt_append, eval_regular_single, ih]
    simp only [i5C2EvalOuterAt, i5C2EvalSum, I5C2OuterTerm.coefficient, List.map_cons,
      List.sum_cons]
    ring

private theorem eval_regularOuter (s : ℝ) (L : List I5C2OuterTerm) :
    i5C2EvalOuterAt s (fun w => I5C2Pole.iterated s w 1) (i5C2RegularOuter L) =
      I5C2Pole.wordUpperConstant s (I5C2OuterTerm.specialize s L) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [i5C2RegularOuter] at ih ⊢
    simp only [List.flatMap_cons, evalOuterAt_append]
    rw [eval_regular_single, ih, i5C2RegularWords, ← evalEndpointTerms_zero]
    rfl

private theorem wordConstant_prependOuter (s : ℝ)
    (K : List (ℚ × List I5C2OuterScalar × I5C2Pole)) (L : List I5C2OuterTerm) :
    I5C2Pole.wordConstant (I5C2OuterTerm.specialize s (I5C2OuterTerm.prepend K L)) = 0 := by
  induction K with
  | nil => rfl
  | cons k K ih =>
    simp only [I5C2OuterTerm.prepend, List.flatMap_cons, I5C2OuterTerm.specialize,
      List.map_append, I5C2Pole.wordConstant, List.sum_append, List.map_map,
      Function.comp_def, List.cons_ne_nil, ite_false, List.map_const', List.sum_replicate,
      nsmul_zero, zero_add] at ih ⊢
    exact ih

private theorem wordConstant_outerPrimitive (s : ℝ) :
    I5C2Pole.wordConstant (I5C2OuterTerm.specialize s i5C2OuterPrimitiveWords) = 0 := by
  unfold i5C2OuterPrimitiveWords
  generalize i5C2OuterGroups = L
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.flatMap_cons, I5C2OuterTerm.specialize, I5C2Pole.wordConstant,
      List.map_append, List.sum_append] at ih ⊢
    rw [ih, add_zero]
    exact wordConstant_prependOuter s p.1 p.2

/-- Collected upper endpoint of the outer primitive. -/
@[expose] def i5C2OuterEndpointWords : List I5C2OuterTerm :=
  i5C2NormalizeOuter (i5C2RegularOuter (i5C2NormalizeOuter i5C2OuterPrimitiveWords))

theorem integral_i5C2KernelV_eq_outerEndpointWords {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (∫ v in (0 : ℝ)..1, (i5C2KernelV (s ^ 2) v : ℂ)) =
      i5C2EvalOuterAt s (fun w => I5C2Pole.iterated s w 1) i5C2OuterEndpointWords := by
  rw [integral_i5C2KernelV_eq_word_constants hs, wordConstant_outerPrimitive, sub_zero,
    ← eval_regularOuter, i5C2OuterEndpointWords, i5C2_evalOuterAt_normalize]
  rw [i5C2_eval_regularOuter_function, i5C2_eval_regularOuter_function, i5C2_evalOuterAt_normalize]

/-- Substitute an evaluated rational representation of the primitive before regularizing. -/
theorem integral_i5C2KernelV_eq_regular_of_eval {s : ℝ} (hs : s ∈ Ioo 0 1)
    (L : List I5C2OuterTerm)
    (h : ∀ G, i5C2EvalOuterAt s G i5C2OuterPrimitiveWords = i5C2EvalOuterAt s G L) :
    (∫ v in (0 : ℝ)..1, (i5C2KernelV (s ^ 2) v : ℂ)) =
      i5C2EvalOuterAt s (fun w => I5C2Pole.iterated s w 1) (i5C2RegularOuter L) := by
  rw [integral_i5C2KernelV_eq_word_constants hs, wordConstant_outerPrimitive, sub_zero,
    ← eval_regularOuter, i5C2_eval_regularOuter_function, i5C2_eval_regularOuter_function, h]

end QED.ThreeLoopD
