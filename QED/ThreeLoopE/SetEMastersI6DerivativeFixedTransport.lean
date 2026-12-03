/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeFixedData

/-!
# Transport with the endpoint constants reduced at each stage

The endpoint constant of every integrated differential can be expressed
in ordinary fixed HPL values before the next elimination. This keeps
the rational expressions small enough for a finite certificate.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopE

open I6PeriodExpr

/-- Replace a term's share word by its expanded fixed endpoint value. -/
@[expose] def i6ExpandShareTerm (p : I6PeriodTerm) : I6PeriodExpr :=
  (i6FixedExpandWord p.shareWord).map fun q =>
    {p with
      coefficient := p.coefficient * q.1
      shareWord := []
      constants := if q.2.isEmpty then p.constants else q.2 :: p.constants}

/-- Apply the share endpoint to every term, keeping fixed HPL constants. -/
@[expose] def i6ExpandShare (P : I6PeriodExpr) : I6PeriodExpr :=
  P.flatMap i6ExpandShareTerm

theorem i6_expandShare_eval (r : ℝ) (S T : I6WordValue) (P : I6PeriodExpr) :
    evaluate r S T i6FixedValue (i6ExpandShare P) =
      S [] * evaluate r (i6MovingReg 1) T i6FixedValue P := by
  have H (p : I6PeriodTerm) :
      evaluate r S T i6FixedValue (i6ExpandShareTerm p) =
        S [] * p.evaluate r (i6MovingReg 1) T i6FixedValue := by
    let c := (p.coefficient : ℝ) * (r ^ p.sharePower * S [] * T p.scaleWord *
      (p.constants.map i6FixedValue).prod)
    have h (q : ℚ × List I6MovingLetter) :
        ({p with
          coefficient := p.coefficient * q.1
          shareWord := []
          constants := if q.2.isEmpty then p.constants else q.2 :: p.constants} :
          I6PeriodTerm).evaluate r S T i6FixedValue = c * ((q.1 : ℝ) * i6FixedValue q.2) := by
      obtain ⟨q,w⟩ := q
      simp only [I6PeriodTerm.evaluate, c, Rat.cast_mul]
      cases w with
      | nil =>
        have e : i6FixedValue [] = 1 := rfl
        simp only [List.isEmpty_nil, ite_true, e, mul_one]
        ring
      | cons a w =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.map_cons, List.prod_cons]
        ring
    simp only [evaluate, i6ExpandShareTerm, List.map_map, Function.comp_def, h,
      List.sum_map_mul_left, i6_fixedExpandWord_eval]
    unfold I6PeriodTerm.evaluate c
    ring
  induction P with
  | nil => simp [i6ExpandShare, evaluate]
  | cons p P ih =>
    rw [i6ExpandShare, List.flatMap_cons, evaluate_append, H, evaluate_cons]
    change _ + evaluate r S T i6FixedValue (i6ExpandShare P) = _
    rw [ih, mul_add]

/-- Fixed HPL constant for the value at the collision share. -/
@[expose] def i6FixedTransferBoundary (w : List I6MovingLetter) : I6PeriodExpr :=
  (i6FixedExpandWord w).map fun q =>
    {coefficient := q.1, constants := if q.2.isEmpty then [] else [q.2]}

/-- Advance one step of the triangular endpoint recurrence. -/
@[expose] def i6FixedTransferStep (w : List I6MovingLetter)
    (F : List I6MovingLetter → I6PeriodExpr) : I6PeriodExpr :=
  let P := normalize ((i6EndpointPairTerms I6MovingLetter.one w).flatMap fun p =>
    p.1.flatMap fun q => scale q.1 (prefixShare q.2 (F p.2)))
  normalize (i6FixedTransferBoundary w ++ P ++ scale (-1) (i6ExpandShare P))

private theorem i6_fixedTransferBoundary_eval (w : List I6MovingLetter) (S : I6WordValue) :
    evaluate 1 S (fun _ => 1) i6FixedValue (i6FixedTransferBoundary w) =
      i6MovingReg 1 w * S [] := by
  unfold i6FixedTransferBoundary evaluate
  rw [← i6_fixedExpandWord_eval w, ← List.sum_map_mul_right, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  obtain ⟨q,u⟩ := p
  simp only [Function.comp_def, I6PeriodTerm.evaluate, pow_zero, mul_one, one_mul]
  cases u with
  | nil =>
    have e : i6FixedValue [] = 1 := rfl
    simp [e]
  | cons a u =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring

/-- The factor polynomial interpreted as a fixed word combination. -/
@[expose] noncomputable def i6EvalFixedWordCombination (S : I6WordValue)
    (P : I6WordCombination) : ℝ :=
  (P.map fun p => p.1 * S p.2).sum

/-- One step realizes the endpoint recurrence whenever its nonzero subterms do. -/
theorem i6_evalFixedTransferStep (w : List I6MovingLetter)
    (hw : w.head? ≠ some I6MovingLetter.one) (F : List I6MovingLetter → I6PeriodExpr)
    (G : List I6MovingLetter → I6WordCombination)
    (h : ∀ p ∈ i6EndpointPairTerms I6MovingLetter.one w, p.1 ≠ [] → ∀ S : I6WordValue,
      evaluate 1 S (fun _ => 1) i6FixedValue (F p.2) = i6EvalFixedWordCombination S (G p.2))
    (S : I6WordValue) :
    evaluate 1 S (fun _ => 1) i6FixedValue (i6FixedTransferStep w F) =
      i6EvalFixedWordCombination S
        ((i6MovingHPL 1 w 1 - i6WordCombinationReg 1
          (i6EndpointPrimitive G (i6EndpointPairTerms I6MovingLetter.one w)), []) ::
          i6EndpointPrimitive G (i6EndpointPairTerms I6MovingLetter.one w)) := by
  let fs := i6EndpointPairTerms I6MovingLetter.one w
  let P := fs.flatMap fun p => p.1.flatMap fun q => scale q.1 (prefixShare q.2 (F p.2))
  have he (S : I6WordValue) :
      evaluate 1 S (fun _ => 1) i6FixedValue P =
        i6EvalFixedWordCombination S (i6EndpointPrimitive G fs) := by
    have H (p : I6FixedForms × List I6MovingLetter) (hp : p ∈ fs) :
        evaluate 1 S (fun _ => 1) i6FixedValue
          (p.1.flatMap fun q => scale q.1 (prefixShare q.2 (F p.2))) =
          i6EvalFixedWordCombination S (i6PrimitiveForms p.1 (G p.2)) := by
      by_cases hh : p.1 = []
      · simp [hh, evaluate, i6EvalFixedWordCombination, i6PrimitiveForms]
      have K (L : I6FixedForms) :
          evaluate 1 S (fun _ => 1) i6FixedValue
            (L.flatMap fun q => scale q.1 (prefixShare q.2 (F p.2))) =
            i6EvalFixedWordCombination S (i6PrimitiveForms L (G p.2)) := by
        induction L with
        | nil => rfl
        | cons a L ih =>
          rw [List.flatMap_cons, evaluate_append, evaluate_scale, evaluate_prefixShare,
            h p hp hh, ih]
          simp only [i6PrimitiveForms, i6EvalFixedWordCombination, List.flatMap_cons,
            List.map_append,
            List.sum_append, i6WordPrefix, List.map_map, Function.comp_def, mul_assoc,
            List.sum_map_mul_left]
      exact K p.1
    have K (L : I6EndpointForms) (hL : L ⊆ fs) :
        evaluate 1 S (fun _ => 1) i6FixedValue
          (L.flatMap fun p => p.1.flatMap fun q => scale q.1 (prefixShare q.2 (F p.2))) =
          i6EvalFixedWordCombination S (i6EndpointPrimitive G L) := by
      induction L with
      | nil => rfl
      | cons p L ih =>
        rw [List.flatMap_cons, evaluate_append, H p (hL List.mem_cons_self),
          ih (fun q hq => hL (List.mem_cons_of_mem _ hq))]
        simp only [i6EndpointPrimitive, i6EvalFixedWordCombination, List.flatMap_cons,
          List.map_append, List.sum_append]
    exact K fs (fun _ h => h)
  change evaluate 1 S (fun _ => 1) i6FixedValue
    (normalize (i6FixedTransferBoundary w ++ normalize P ++
      scale (-1) (i6ExpandShare (normalize P)))) = _
  rw [evaluate_normalize, evaluate_append, evaluate_append, evaluate_scale, i6_expandShare_eval,
    evaluate_normalize, evaluate_normalize, he, he, i6_fixedTransferBoundary_eval,
    i6MovingReg_eq_hpl_one hw]
  change _ = (i6MovingHPL 1 w 1 - i6WordCombinationReg 1 (i6EndpointPrimitive G fs)) * S [] +
    i6EvalFixedWordCombination S (i6EndpointPrimitive G fs)
  rw [show i6EvalFixedWordCombination (i6MovingReg 1) (i6EndpointPrimitive G fs) =
    i6WordCombinationReg 1 (i6EndpointPrimitive G fs) from rfl, Rat.cast_neg, Rat.cast_one]
  ring

/-- Rational transfer whose coefficient constants are ordinary HPL values. -/
@[expose] def i6FixedTransfer : ℕ → List I6MovingLetter → I6PeriodExpr
  | 0, _ => [{coefficient := 1}]
  | n + 1, w => i6FixedTransferStep w (i6FixedTransfer n)

/-- Transport is exact as a fixed-word expression for any share word functional. -/
theorem i6_fixedTransfer_eq (n : ℕ) (w : List I6MovingLetter) (hn : w.length ≤ n)
    (hw : w.head? ≠ some I6MovingLetter.one) (S : I6WordValue) :
    evaluate 1 S (fun _ => 1) i6FixedValue (i6FixedTransfer n w) =
      i6EvalFixedWordCombination S (i6EndpointTransfer n w) := by
  induction n generalizing w S with
  | zero =>
    simp [i6FixedTransfer, i6EndpointTransfer, i6EvalFixedWordCombination, evaluate,
      I6PeriodTerm.evaluate]
  | succ n ih =>
    apply i6_evalFixedTransferStep w hw
    intro p hp hP T
    have hl := i6_endpointPairTerms_length _ _ p hp
    exact ih p.2 (by omega) (i6_endpointPairTerms_regular w hw p hp hP) T

end QED.ThreeLoopE
