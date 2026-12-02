/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleStatic
public import QED.ThreeLoopD.SetDMastersI5C2NormalizeBalanced
import Mathlib.Data.Nat.Pairing

/-!
# Products of radial words and convergent endpoint words

Keeping the two words separate makes it possible to verify the
closed form by differentiation and finite parts. The exact
coefficients are rational multiples of scalar period monomials.
-/

public section

open Set

namespace QED.ThreeLoopD

/-- Rational weight, scalar monomial, radial word, and outer endpoint word. -/
abbrev I5C2TensorTerm := ℚ × List I5C2OuterScalar × List I5C2ScaleLetter × List I5C2Pole

namespace I5C2TensorTerm

/-- Weight after specializing the scalar monomial. -/
@[expose] noncomputable def coefficient (ρ : ℂ) (p : I5C2TensorTerm) : ℂ :=
  (p.1 : ℂ) * (p.2.1.map (i5C2ScalePeriods ρ)).prod

/-- Evaluate the product of the two words. -/
@[expose] noncomputable def termValue (ρ : ℂ) (s : ℝ) (p : I5C2TensorTerm) : ℂ :=
  coefficient ρ p * scaleIterated p.2.2.1 s * I5C2Pole.iterated s p.2.2.2 1

/-- Evaluate a finite sum of word products. -/
@[expose] noncomputable def eval (ρ : ℂ) (s : ℝ) (L : List I5C2TensorTerm) : ℂ :=
  (L.map (termValue ρ s)).sum

theorem eval_append (ρ : ℂ) (s : ℝ) (L M : List I5C2TensorTerm) :
    eval ρ s (L ++ M) = eval ρ s L + eval ρ s M := by
  simp only [eval, List.map_append, List.sum_append]

/-- Code for ordering the radial letters. -/
@[expose] def scaleCode : I5C2ScaleLetter → ℕ
  | .zero => 0
  | .one => 1
  | .negOne => 2
  | .posI => 3
  | .negI => 4
  | .quadPos => 5
  | .quadNeg => 6

/-- Collect equal tensor word products after sorting the scalar monomials. -/
@[expose] def normalize (L : List I5C2TensorTerm) : List I5C2TensorTerm :=
  i5C2NormalizeBalanced 12 13
    (fun p => Nat.pair (i5C2ListCode 9 i5C2ScalarCode p.1)
      (Nat.pair (i5C2ListCode 8 scaleCode p.2.1) (i5C2ListCode 8 i5C2PoleCode p.2.2)))
    (L.map (fun p => (p.1, i5C2SortScalars p.2.1, p.2.2)))

private theorem eval_eq_evalSum (ρ : ℂ) (s : ℝ) (L : List I5C2TensorTerm) :
    eval ρ s L = i5C2EvalSum (fun p =>
      (p.1.map (i5C2ScalePeriods ρ)).prod * scaleIterated p.2.1 s *
        I5C2Pole.iterated s p.2.2 1) L := by
  unfold eval i5C2EvalSum
  congr 1
  apply List.map_congr_left
  intro p _
  unfold termValue coefficient
  ring

theorem eval_normalize (ρ : ℂ) (s : ℝ) (L : List I5C2TensorTerm) :
    eval ρ s (normalize L) = eval ρ s L := by
  rw [eval_eq_evalSum, eval_eq_evalSum, normalize, i5C2_evalSum_normalizeBalanced]
  simp only [i5C2EvalSum, List.map_map, Function.comp_def, i5C2_prod_sortScalars]

/-- Lift an outer word sum, expanding only its scalar factors. -/
@[expose] def ofOuter (L : List I5C2OuterTerm) : List I5C2TensorTerm :=
  L.flatMap (fun p => (i5C2MonomialExpansion p.2.1).map
    (fun q => (p.1 * q.1, q.2.1, q.2.2, p.2.2)))

/-- Lift a radial word sum and multiply all its weights by a rational coefficient. -/
@[expose] def ofScale (d : ℚ) (L : List I5C2ScaleTerm) : List I5C2TensorTerm :=
  L.map (fun p => (d * p.1, p.2.1, p.2.2, []))

private theorem eval_ofOuter_single (ρ : ℂ) (s : ℝ) (p : I5C2OuterTerm)
    (L : List I5C2ScaleTerm) :
    eval ρ s (L.map (fun q => (p.1 * q.1, q.2.1, q.2.2, p.2.2))) =
      (p.1 : ℂ) * I5C2ScaleTerm.eval (i5C2ScalePeriods ρ) s L * I5C2Pole.iterated s p.2.2 1 := by
  induction L with
  | nil => simp [eval, I5C2ScaleTerm.eval]
  | cons q L ih =>
    simp only [eval, I5C2ScaleTerm.eval, List.map_cons, List.sum_cons,
      termValue, coefficient, I5C2ScaleTerm.coefficient, Rat.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem eval_ofOuter {s : ℝ} (hs : s ∈ Ioo 0 1) (L : List I5C2OuterTerm) :
    eval (I5C2OuterScalar.value s .residueRatio) s (ofOuter L) =
      i5C2EvalOuterAt s (fun w => I5C2Pole.iterated s w 1) L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [ofOuter] at ih ⊢
    rw [List.flatMap_cons, eval_append, ih, eval_ofOuter_single, eval_i5C2MonomialExpansion hs]
    simp only [i5C2EvalOuterAt, i5C2EvalSum, List.map_cons, List.sum_cons]
    ring

theorem eval_ofScale (ρ : ℂ) (s : ℝ) (d : ℚ) (L : List I5C2ScaleTerm) :
    eval ρ s (ofScale d L) = (d : ℂ) * I5C2ScaleTerm.eval (i5C2ScalePeriods ρ) s L := by
  induction L with
  | nil => simp [eval, ofScale, I5C2ScaleTerm.eval]
  | cons p L ih =>
    simp only [eval, ofScale, I5C2ScaleTerm.eval, List.map_cons, List.sum_cons, termValue,
      coefficient, I5C2ScaleTerm.coefficient, Rat.cast_mul, I5C2Pole.iterated_nil, mul_one]
      at ih ⊢
    rw [ih]
    ring

/-- Test convergence and the availability of the finite part data. -/
@[expose] def ready (p : I5C2TensorTerm) : Bool :=
  decide (p.2.2.2.head? ≠ some .one) && I5C2Pole.endpointReady 5 p.2.2.2

theorem ready_convergent {p : I5C2TensorTerm} (h : ready p = true)
    (w : List I5C2Pole) : p.2.2.2 ≠ .one :: w := by
  have hc := (Bool.and_eq_true_iff.mp h).1
  intro he
  exact (of_decide_eq_true hc) (by rw [he]; rfl)

theorem ready_endpoint {p : I5C2TensorTerm} (h : ready p = true) :
    I5C2Pole.endpointReady 5 p.2.2.2 = true := (Bool.and_eq_true_iff.mp h).2

end I5C2TensorTerm

end QED.ThreeLoopD
