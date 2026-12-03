/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeWordAlgebra
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Basic

/-!
# Normalization of finite period expressions

The coefficients are rational. Terms with identical word data and
share powers can be combined before the next shuffle. Evaluation
preserves the normalization for any interpretation of the words.
-/

public section

namespace QED.ThreeLoopE

/-- An interpretation of the share words, scale words and endpoint constants. -/
abbrev I6WordValue := List I6MovingLetter → ℝ

namespace I6PeriodTerm

/-- Evaluate a term under a specified interpretation of its three word factors. -/
@[expose] noncomputable def evaluate (r : ℝ) (S T C : I6WordValue) (p : I6PeriodTerm) : ℝ :=
  (p.coefficient : ℝ) * (r ^ p.sharePower * S p.shareWord * T p.scaleWord *
    (p.constants.map C).prod)

/-- The coefficient-independent data of a term. -/
@[expose] def key (p : I6PeriodTerm) : I6PeriodTerm := {p with coefficient := 0}

/-- The letter index in the finite alphabet. -/
@[expose] def letterCode : I6MovingLetter → ℕ
  | .zero => 1
  | .one => 2
  | .negShare => 3
  | .negInvShare => 4

/-- An order on words, used for the factors of a product of constants. -/
@[expose] def wordCode : List I6MovingLetter → ℕ
  | [] => 0
  | a :: w => letterCode a + 5 * wordCode w

/-- Insert one factor by its word index. -/
@[expose] def insertConstant (w : List I6MovingLetter) :
    List (List I6MovingLetter) → List (List I6MovingLetter)
  | [] => [w]
  | v :: vs => if wordCode w ≤ wordCode v then w :: v :: vs else v :: insertConstant w vs

private theorem i6_insertConstant_perm (w : List I6MovingLetter) (W : List (List I6MovingLetter)) :
    (insertConstant w W).Perm (w :: W) := by
  induction W with
  | nil => exact List.Perm.refl _
  | cons v W ih =>
    rw [insertConstant]
    split
    · exact List.Perm.refl _
    · exact (ih.cons v).trans (List.Perm.swap w v W)

/-- Order the factors in the product of endpoint constants. -/
@[expose] def sortConstants (p : I6PeriodTerm) : I6PeriodTerm :=
  {p with constants := p.constants.foldr insertConstant []}

theorem evaluate_sortConstants (r : ℝ) (S T C : I6WordValue) (p : I6PeriodTerm) :
    (sortConstants p).evaluate r S T C = p.evaluate r S T C := by
  unfold sortConstants evaluate
  have h (W : List (List I6MovingLetter)) : (W.foldr insertConstant []).Perm W := by
    induction W with
    | nil => exact List.Perm.refl _
    | cons w W ih => exact (i6_insertConstant_perm w _).trans (ih.cons w)
  rw [((h _).map C).prod_eq]

theorem evaluate_zero (r : ℝ) (S T C : I6WordValue) (p : I6PeriodTerm)
    (h : p.coefficient = 0) : p.evaluate r S T C = 0 := by
  simp [evaluate, h]

theorem evaluate_combine (r : ℝ) (S T C : I6WordValue) (p q : I6PeriodTerm)
    (h : p.key = q.key) :
    ({q with coefficient := p.coefficient + q.coefficient} : I6PeriodTerm).evaluate r S T C =
      p.evaluate r S T C + q.evaluate r S T C := by
  have hp := congrArg I6PeriodTerm.sharePower h
  have hs := congrArg I6PeriodTerm.shareWord h
  have ht := congrArg I6PeriodTerm.scaleWord h
  have hc := congrArg I6PeriodTerm.constants h
  simp only [key] at hp hs ht hc
  simp only [evaluate, Rat.cast_add, hp, hs, ht, hc, add_mul]

end I6PeriodTerm

namespace I6PeriodExpr

/-- Evaluate terms under a specified word interpretation. -/
@[expose] noncomputable def evaluate (r : ℝ) (S T C : I6WordValue) (P : I6PeriodExpr) : ℝ :=
  (P.map (I6PeriodTerm.evaluate r S T C)).sum

theorem evaluate_cons (r : ℝ) (S T C : I6WordValue) (p : I6PeriodTerm) (P : I6PeriodExpr) :
    evaluate r S T C (p :: P) = p.evaluate r S T C + evaluate r S T C P := by
  rfl

theorem evaluate_append (r : ℝ) (S T C : I6WordValue) (P Q : I6PeriodExpr) :
    evaluate r S T C (P ++ Q) = evaluate r S T C P + evaluate r S T C Q := by
  simp [evaluate]

theorem evaluate_scale (r : ℝ) (S T C : I6WordValue) (c : ℚ) (P : I6PeriodExpr) :
    evaluate r S T C (scale c P) = (c : ℝ) * evaluate r S T C P := by
  unfold scale evaluate
  simp only [List.map_map, List.sum_map_mul_left, Function.comp_def, I6PeriodTerm.evaluate,
    I6PeriodTerm.scale, Rat.cast_mul, mul_assoc]
  congr 2
  apply List.map_congr_left
  intro p _
  unfold I6PeriodTerm.evaluate
  ring

theorem evaluate_value (r s t : ℝ) (P : I6PeriodExpr) :
    evaluate r (fun w => i6MovingHPL 1 w s) (fun w => i6MovingHPL s w t) (i6MovingReg 1) P =
      value r s t P := by
  unfold evaluate value
  congr 1
  apply List.map_congr_left
  intro p _
  unfold I6PeriodTerm.evaluate I6PeriodTerm.value I6PeriodTerm.scaleCoefficient
  ring

/-- Compare the word data using their letter indices. -/
@[expose] def sameKey (p q : I6PeriodTerm) : Bool :=
  p.sharePower == q.sharePower &&
    p.shareWord.map I6PeriodTerm.letterCode == q.shareWord.map I6PeriodTerm.letterCode &&
    p.scaleWord.map I6PeriodTerm.letterCode == q.scaleWord.map I6PeriodTerm.letterCode &&
    p.constants.map (List.map I6PeriodTerm.letterCode) ==
      q.constants.map (List.map I6PeriodTerm.letterCode)

private theorem i6_sameKey_true (p q : I6PeriodTerm) (h : sameKey p q = true) :
    p.key = q.key := by
  have he : Function.Injective I6PeriodTerm.letterCode := by
    intro a b
    cases a <;> cases b <;> decide
  have H := List.map_injective_iff.mpr he
  simp only [sameKey, Bool.and_eq_true, beq_iff_eq] at h
  have hp := h.1.1.1
  have hs := H h.1.1.2
  have ht := H h.1.2
  have hc := (List.map_injective_iff.mpr H) h.2
  cases p
  cases q
  cases hp
  cases hs
  cases ht
  cases hc
  rfl

/-- Insert a term, combining coefficients when the word data agree. -/
@[expose] def insertTerm (p : I6PeriodTerm) : I6PeriodExpr → I6PeriodExpr
  | [] => if p.coefficient = 0 then [] else [p]
  | q :: Q =>
    if sameKey p q then
      let c := p.coefficient + q.coefficient
      if c = 0 then Q else {q with coefficient := c} :: Q
    else q :: insertTerm p Q

private theorem i6_evaluate_insertTerm (r : ℝ) (S T C : I6WordValue)
    (p : I6PeriodTerm) (P : I6PeriodExpr) :
    evaluate r S T C (insertTerm p P) = p.evaluate r S T C + evaluate r S T C P := by
  induction P with
  | nil =>
    by_cases h : p.coefficient = 0
    · simp [insertTerm, h, p.evaluate_zero r S T C h]
    · simp [insertTerm, h, evaluate]
  | cons q Q ih =>
    rw [insertTerm]
    split
    next h =>
      have E := p.evaluate_combine r S T C q (i6_sameKey_true p q h)
      dsimp only
      split
      next h0 =>
        have hE := I6PeriodTerm.evaluate_zero r S T C
          {q with coefficient := p.coefficient + q.coefficient} h0
        rw [hE] at E
        rw [evaluate_cons, ← add_assoc, ← E, zero_add]
      next _ => rw [evaluate_cons, E, add_assoc, evaluate_cons]
    next _ => rw [evaluate_cons, ih, evaluate_cons, add_left_comm]

/-- Collect like terms and delete terms with zero coefficient. -/
@[expose] def normalize (P : I6PeriodExpr) : I6PeriodExpr :=
  P.foldr (fun p Q => insertTerm p.sortConstants Q) []

theorem evaluate_normalize (r : ℝ) (S T C : I6WordValue) (P : I6PeriodExpr) :
    evaluate r S T C (normalize P) = evaluate r S T C P := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change evaluate r S T C (insertTerm p.sortConstants (normalize P)) = _
    rw [i6_evaluate_insertTerm, p.evaluate_sortConstants, ih, evaluate_cons]

theorem value_normalize (r s t : ℝ) (P : I6PeriodExpr) :
    value r s t (normalize P) = value r s t P := by
  rw [← evaluate_value, evaluate_normalize, evaluate_value]

end I6PeriodExpr

end QED.ThreeLoopE
