/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeFixedTransport
public import QED.ThreeLoopE.SetEMastersI6DerivativeBlockEvaluation

/-!
# Assembly with fixed coefficient constants

The original and reduced transports give the same coefficient for
any evaluation of the resulting share words. In particular they give
the same regular value after the final share differential is prefixed.
-/

public section

open QED.Polylog.HPL

namespace QED.ThreeLoopE

open I6PeriodExpr

/-- Shuffle a term's share word with a transported word. -/
@[expose] def i6JoinScaleTransfer (p : I6PeriodTerm) (P : I6PeriodExpr) : I6PeriodExpr :=
  P.flatMap fun q =>
    (shuffle p.shareWord q.shareWord).map fun w =>
      ⟨p.coefficient * q.coefficient, p.sharePower, w, [], p.constants ++ q.constants⟩

private theorem i6_joinScaleTransfer_eval (p : I6PeriodTerm) (P : I6PeriodExpr)
    (S C : I6WordValue) :
    evaluate 1 S (fun _ => 1) C (i6JoinScaleTransfer p P) =
      ((p.coefficient : ℝ) * (p.constants.map C).prod) *
      evaluate 1 (fun w => ((shuffle p.shareWord w).map S).sum) (fun _ => 1) C P := by
  let c := (p.coefficient : ℝ) * (p.constants.map C).prod
  have H (q : I6PeriodTerm) (w : List I6MovingLetter) :
      (⟨p.coefficient * q.coefficient, p.sharePower, w, [], p.constants ++ q.constants⟩ :
        I6PeriodTerm).evaluate 1 S (fun _ => 1) C =
      (c * ((q.coefficient : ℝ) * (q.constants.map C).prod)) * S w := by
    simp only [I6PeriodTerm.evaluate, c, Rat.cast_mul, one_pow, one_mul, mul_one, List.map_append,
      List.prod_append]
    ring
  induction P with
  | nil => simp [i6JoinScaleTransfer, evaluate]
  | cons q P ih =>
    rw [i6JoinScaleTransfer, List.flatMap_cons, evaluate_append, evaluate_cons]
    change _ + evaluate 1 S (fun _ => 1) C (i6JoinScaleTransfer p P) = _
    rw [ih]
    simp only [evaluate, List.map_map, Function.comp_def, H, List.sum_map_mul_left]
    simp only [I6PeriodTerm.evaluate, one_pow, one_mul, mul_one]
    ring

/-- Use expanded endpoint factors in the scale-word transport. -/
@[expose] def i6FixedTransportTerm (F : List I6MovingLetter → I6PeriodExpr)
    (p : I6PeriodTerm) : I6PeriodExpr :=
  (i6FixedExpandProduct p.constants).flatMap fun c =>
    i6JoinScaleTransfer {p with
      coefficient := p.coefficient * c.coefficient
      constants := c.constants} (F p.scaleWord)

private theorem i6_fixedTransportTerm_eval (p : I6PeriodTerm)
    (F : List I6MovingLetter → I6PeriodExpr)
    (h : ∀ S : I6WordValue, evaluate 1 S (fun _ => 1) i6FixedValue (F p.scaleWord) =
      i6EvalFixedWordCombination S (i6EndpointTransfer p.scaleWord.length p.scaleWord))
    (hp : p.scaleWord.head? ≠ some I6MovingLetter.one) (S : I6WordValue) :
    evaluate 1 S (fun _ => 1) i6FixedValue (i6FixedTransportTerm F p) =
      evaluate 1 S (fun _ => 1) (i6MovingReg 1) (i6TransportScaleTerm p) := by
  let T (u : List I6MovingLetter) := ((shuffle p.shareWord u).map S).sum
  let v := i6EvalFixedWordCombination T (i6EndpointTransfer p.scaleWord.length p.scaleWord)
  have he (P : I6PeriodExpr) :
      evaluate 1 S (fun _ => 1) i6FixedValue
        (P.flatMap fun c =>
          i6JoinScaleTransfer {p with
            coefficient := p.coefficient * c.coefficient
            constants := c.constants} (F p.scaleWord)) =
        (p.coefficient : ℝ) * evaluate 1 (fun _ => 1) (fun _ => 1) i6FixedValue P * v := by
    induction P with
    | nil => simp only [List.flatMap_nil, evaluate, List.map_nil, List.sum_nil, mul_zero, zero_mul]
    | cons c P ih =>
      rw [List.flatMap_cons, evaluate_append, i6_joinScaleTransfer_eval, ih, evaluate_cons]
      change _ * evaluate 1 T (fun _ => 1) i6FixedValue (F p.scaleWord) + _ = _
      rw [h T]
      simp only [I6PeriodTerm.evaluate, one_pow, mul_one, Rat.cast_mul, v]
      ring
  rw [i6FixedTransportTerm, he, i6_fixedExpandProduct_eval]
  change _ = evaluate 1 S (fun _ => 1) (i6MovingReg 1)
    (i6JoinScaleTransfer p (i6SymbolicTransfer p.scaleWord.length p.scaleWord))
  rw [i6_joinScaleTransfer_eval, i6_symbolicTransfer_eval _ _ le_rfl hp]
  rfl

private theorem i6_endpoint_sharePrefix_eval (p : I6PeriodTerm) (Q : I6PeriodExpr) (C : I6WordValue)
    (hQ : ∀ q ∈ Q, q.sharePower = p.sharePower) :
    evaluate 1 (i6MovingReg 1) (fun _ => 1) C (i6SharePrimitive Q) =
      evaluate 1 (fun w => i6MovingReg 1
        ((if p.sharePower = 0 then I6MovingLetter.zero else I6MovingLetter.negShare) :: w))
        (fun _ => 1) C Q := by
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    rw [i6SharePrimitive, List.map_cons, evaluate_cons, evaluate_cons]
    change _ + evaluate 1 (i6MovingReg 1) (fun _ => 1) C (i6SharePrimitive Q) = _
    rw [ih (fun q hq => hQ q (List.mem_cons_of_mem _ hq))]
    simp only [I6PeriodTerm.evaluate, one_pow, hQ q List.mem_cons_self]

private theorem i6_endpoint_joinPower (p : I6PeriodTerm) (P : I6PeriodExpr) :
    ∀ q ∈ i6JoinScaleTransfer p P, q.sharePower = p.sharePower := by
  intro q hq
  unfold i6JoinScaleTransfer at hq
  obtain ⟨_,_,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
  rfl

private theorem i6_endpoint_oldValue (Q : I6PeriodExpr) :
    i6WordCombinationReg 1 (i6ShareWords Q) =
      evaluate 1 (i6MovingReg 1) (fun _ => 1) (i6MovingReg 1) Q := by
  simp only [i6WordCombinationReg, i6ShareWords, evaluate, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [I6PeriodTerm.evaluate, one_pow, one_mul, mul_one]
  ring

/-- Evaluate a single regular scale term using the reduced transfer. -/
@[expose] def i6FixedCloseTerm (F : List I6MovingLetter → I6PeriodExpr)
    (p : I6PeriodTerm) : I6PeriodExpr :=
  i6ExpandShare (i6SharePrimitive (i6FixedTransportTerm F p))

private theorem i6_fixedCloseTerm_eval (p : I6PeriodTerm) (F : List I6MovingLetter → I6PeriodExpr)
    (h : ∀ S : I6WordValue, evaluate 1 S (fun _ => 1) i6FixedValue (F p.scaleWord) =
      i6EvalFixedWordCombination S (i6EndpointTransfer p.scaleWord.length p.scaleWord))
    (hp : p.scaleWord.head? ≠ some I6MovingLetter.one) :
    i6BlockValue (i6FixedCloseTerm F p) =
      i6BlockValue (i6FixedExpand (i6SharePrimitive (i6TransportScaleTerm p))) := by
  simp only [i6BlockValue, i6FixedCloseTerm, i6_expandShare_eval, i6_fixedExpand_eval,
    i6_endpoint_oldValue]
  rw [one_mul]
  have hP : ∀ q ∈ i6FixedTransportTerm F p, q.sharePower = p.sharePower := by
    intro q hq
    unfold i6FixedTransportTerm at hq
    obtain ⟨c,_,he⟩ := List.mem_flatMap.mp hq
    exact (i6_endpoint_joinPower (P := F p.scaleWord)
      {p with coefficient := p.coefficient * c.coefficient, constants := c.constants} q he)
  have hQ : ∀ q ∈ i6TransportScaleTerm p, q.sharePower = p.sharePower := by
    exact i6_endpoint_joinPower _ _
  rw [i6_endpoint_sharePrefix_eval p _ _ hP, i6_endpoint_sharePrefix_eval p _ _ hQ]
  exact i6_fixedTransportTerm_eval p F h hp _

/-- Close a list of regular scale terms, using a specified transfer table. -/
@[expose] def i6FixedClose (F : List I6MovingLetter → I6PeriodExpr)
    (P : I6PeriodExpr) : I6PeriodExpr :=
  P.flatMap (i6FixedCloseTerm F)

theorem i6_fixedClose_eval (F : List I6MovingLetter → I6PeriodExpr) (P : I6PeriodExpr)
    (h : ∀ p ∈ P, ∀ S : I6WordValue, evaluate 1 S (fun _ => 1) i6FixedValue (F p.scaleWord) =
      i6EvalFixedWordCombination S (i6EndpointTransfer p.scaleWord.length p.scaleWord))
    (hp : ∀ p ∈ P, p.scaleWord.head? ≠ some I6MovingLetter.one) :
    i6BlockValue (i6FixedClose F P) =
      i6BlockValue (i6FixedExpand (i6SharePrimitive (i6TransportScale P))) := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    simp only [i6FixedClose, List.flatMap_cons, i6_blockValue_append, i6TransportScale,
      i6SharePrimitive, List.map_append, i6FixedExpand, List.flatMap_append]
    have e := i6_fixedCloseTerm_eval p F (h p List.mem_cons_self) (hp p List.mem_cons_self)
    have E := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    simpa only [i6FixedClose, i6TransportScale, i6SharePrimitive, i6FixedExpand] using
      congrArg₂ (· + ·) e E

end QED.ThreeLoopE
