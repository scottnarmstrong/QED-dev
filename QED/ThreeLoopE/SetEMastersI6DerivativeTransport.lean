/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeNormalize

/-!
# Rational transport of a regular scale word

The triangular differential is integrated in the share coordinate.
Its integration constant is recorded as a product of regular
endpoint words. This version of the recurrence has rational data.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopE

namespace I6PeriodExpr

/-- Prefix a fixed letter to the share word. -/
@[expose] def prefixShare (a : I6MovingLetter) (P : I6PeriodExpr) : I6PeriodExpr :=
  P.map fun p => {p with shareWord := a :: p.shareWord}

/-- Move the share word into the product of endpoint constants. -/
@[expose] def boundaryShare (P : I6PeriodExpr) : I6PeriodExpr :=
  P.map fun p =>
    {p with
      shareWord := []
      constants := if p.shareWord.isEmpty then p.constants else p.shareWord :: p.constants}

theorem evaluate_prefixShare (r : ℝ) (S T C : I6WordValue) (a : I6MovingLetter) (P : I6PeriodExpr) :
    evaluate r S T C (prefixShare a P) = evaluate r (fun w => S (a :: w)) T C P := by
  unfold evaluate prefixShare
  rw [List.map_map]
  rfl

theorem evaluate_boundaryShare (r : ℝ) (S T C : I6WordValue) (hC : C [] = 1) (P : I6PeriodExpr) :
    evaluate r S T C (boundaryShare P) = S [] * evaluate r C T C P := by
  unfold evaluate boundaryShare
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_def, I6PeriodTerm.evaluate]
  cases h : p.shareWord with
  | nil => simp [hC]; ring
  | cons a w => simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.map_cons,
      List.prod_cons]; ring

end I6PeriodExpr

open I6PeriodExpr

private theorem i6_movingReg_nil : i6MovingReg 1 [] = 1 := by
  rw [i6MovingReg_eq_hpl_one (by simp)]
  rfl

/-- Rational version of endpoint transport via the fixed forms. -/
@[expose] def i6SymbolicTransfer : ℕ → List I6MovingLetter → I6PeriodExpr
  | 0, _ => [{coefficient := 1}]
  | n + 1, w =>
    let P := normalize ((i6EndpointPairTerms I6MovingLetter.one w).flatMap fun p =>
      p.1.flatMap fun q => scale q.1 (prefixShare q.2 (i6SymbolicTransfer n p.2)))
    normalize ((if w.isEmpty then [{coefficient := 1}] else [{constants := [w]}]) ++
      P ++ scale (-1) (boundaryShare P))

private def i6_evalFixed (S : I6WordValue) (P : I6WordCombination) : ℝ :=
  (P.map fun p => p.1 * S p.2).sum

private theorem i6_evalFixed_append (S : I6WordValue) (P Q : I6WordCombination) :
    i6_evalFixed S (P ++ Q) = i6_evalFixed S P + i6_evalFixed S Q := by
  simp [i6_evalFixed]

private theorem i6_evalFixed_prefix (S : I6WordValue) (q : ℚ) (a : I6MovingLetter)
    (P : I6WordCombination) :
    i6_evalFixed S (i6WordPrefix q a P) = (q : ℝ) * i6_evalFixed (fun w => S (a :: w)) P := by
  simp only [i6_evalFixed, i6WordPrefix, List.map_map, List.sum_map_mul_left, Function.comp_def,
    mul_assoc]

private theorem i6_evalFixed_is_wordSum (s : ℝ) (W : I6WordCombination) :
    i6_evalFixed (fun w => i6MovingHPL 1 w s) W = i6MovingWordSum 1 s W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    obtain ⟨c,w⟩ := a
    change c * i6MovingHPL 1 w s + i6_evalFixed (fun w => i6MovingHPL 1 w s) W = _
    rw [ih]
    rfl

private theorem i6_evaluate_transfer (n : ℕ) (w : List I6MovingLetter) (hn : w.length ≤ n)
    (hw : w.head? ≠ some I6MovingLetter.one) (S : I6WordValue) :
    evaluate 1 S (fun _ => 1) (i6MovingReg 1) (i6SymbolicTransfer n w) =
      i6_evalFixed S (i6EndpointTransfer n w) := by
  induction n generalizing w S with
  | zero =>
    simp [i6SymbolicTransfer, i6EndpointTransfer, evaluate, I6PeriodTerm.evaluate, i6_evalFixed]
  | succ n ih =>
    let fs := i6EndpointPairTerms I6MovingLetter.one w
    let P := fs.flatMap fun p =>
      p.1.flatMap fun q => scale q.1 (prefixShare q.2 (i6SymbolicTransfer n p.2))
    have step (S : I6WordValue) :
        evaluate 1 S (fun _ => 1) (i6MovingReg 1) P =
          i6_evalFixed S (i6EndpointPrimitive (i6EndpointTransfer n) fs) := by
      have hp (p : I6FixedForms × List I6MovingLetter) (hm : p ∈ fs) :
          evaluate 1 S (fun _ => 1) (i6MovingReg 1)
            (p.1.flatMap fun q => scale q.1 (prefixShare q.2 (i6SymbolicTransfer n p.2))) =
              i6_evalFixed S (i6PrimitiveForms p.1 (i6EndpointTransfer n p.2)) := by
        by_cases h : p.1 = []
        · simp [h, evaluate, i6_evalFixed, i6PrimitiveForms]
        have hl := i6_endpointPairTerms_length _ _ p hm
        have hr := i6_endpointPairTerms_regular w hw p hm h
        have he (f : I6FixedForms) :
            evaluate 1 S (fun _ => 1) (i6MovingReg 1)
              (f.flatMap fun q => scale q.1 (prefixShare q.2 (i6SymbolicTransfer n p.2))) =
                i6_evalFixed S (i6PrimitiveForms f (i6EndpointTransfer n p.2)) := by
          induction f with
          | nil => rfl
          | cons a f ihf =>
            rw [List.flatMap_cons, evaluate_append, i6PrimitiveForms, List.flatMap_cons,
              i6_evalFixed_append, ihf, evaluate_scale, evaluate_prefixShare,
              ih p.2 (by omega) hr, i6_evalFixed_prefix]
            rfl
        exact he p.1
      have hF (L : I6EndpointForms) (hL : L ⊆ fs) :
          evaluate 1 S (fun _ => 1) (i6MovingReg 1)
            (L.flatMap fun p =>
              p.1.flatMap fun q => scale q.1 (prefixShare q.2 (i6SymbolicTransfer n p.2))) =
            i6_evalFixed S (i6EndpointPrimitive (i6EndpointTransfer n) L) := by
        induction L with
        | nil => rfl
        | cons a L ihL =>
          rw [List.flatMap_cons, evaluate_append, i6EndpointPrimitive, List.flatMap_cons,
            i6_evalFixed_append, hp a (hL List.mem_cons_self),
            ihL (fun _ h => hL (List.mem_cons_of_mem _ h))]
          rfl
      exact hF fs (fun _ h => h)
    have hC :
        evaluate 1 S (fun _ => 1) (i6MovingReg 1)
          (if w.isEmpty then [{coefficient := 1}] else [{constants := [w]}]) =
        i6MovingHPL 1 w 1 * S [] := by
      cases w with
      | nil =>
        simp [evaluate, I6PeriodTerm.evaluate, i6MovingHPL]
      | cons a w =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, evaluate, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, I6PeriodTerm.evaluate, Rat.cast_one, pow_zero,
          List.prod_cons, List.prod_nil, mul_one, one_mul, add_zero]
        rw [i6MovingReg_eq_hpl_one hw, mul_comm]
    change evaluate 1 S (fun _ => 1) (i6MovingReg 1)
      (normalize ((if w.isEmpty then [{coefficient := 1}] else [{constants := [w]}]) ++
        normalize P ++ scale (-1) (boundaryShare (normalize P)))) =
      i6_evalFixed S ((i6MovingHPL 1 w 1 - i6WordCombinationReg 1
        (i6EndpointPrimitive (i6EndpointTransfer n) fs), []) ::
        i6EndpointPrimitive (i6EndpointTransfer n) fs)
    rw [evaluate_normalize, evaluate_append, evaluate_append, evaluate_scale,
      evaluate_boundaryShare _ _ _ _ i6_movingReg_nil, evaluate_normalize, evaluate_normalize,
      step, step, hC]
    have hR : i6_evalFixed (i6MovingReg 1) (i6EndpointPrimitive (i6EndpointTransfer n) fs) =
        i6WordCombinationReg 1 (i6EndpointPrimitive (i6EndpointTransfer n) fs) := rfl
    rw [hR]
    change _ = (i6MovingHPL 1 w 1 -
      i6WordCombinationReg 1 (i6EndpointPrimitive (i6EndpointTransfer n) fs)) * S [] +
      i6_evalFixed S (i6EndpointPrimitive (i6EndpointTransfer n) fs)
    ring

/-- The rational endpoint transport with an arbitrary share word value. -/
theorem i6_symbolicTransfer_eval (n : ℕ) (w : List I6MovingLetter) (hn : w.length ≤ n)
    (hw : w.head? ≠ some I6MovingLetter.one) (S : I6WordValue) :
    evaluate 1 S (fun _ => 1) (i6MovingReg 1) (i6SymbolicTransfer n w) =
      ((i6EndpointTransfer n w).map fun p => p.1 * S p.2).sum :=
  i6_evaluate_transfer n w hn hw S

/-- Transport a term's scale word and shuffle the resulting share words. -/
@[expose] def i6TransportScaleTerm (p : I6PeriodTerm) : I6PeriodExpr :=
  (i6SymbolicTransfer p.scaleWord.length p.scaleWord).flatMap fun q =>
    (shuffle p.shareWord q.shareWord).map fun w =>
      ⟨p.coefficient * q.coefficient, p.sharePower, w, [], p.constants ++ q.constants⟩

private theorem i6_eval_transportTerm {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (p : I6PeriodTerm)
    (hp : p.scaleWord.head? ≠ some I6MovingLetter.one) :
    evaluate r (fun w => i6MovingHPL 1 w s) (fun _ => 1) (i6MovingReg 1)
      (i6TransportScaleTerm p) = p.value r s 1 := by
  let S : I6WordValue := fun w => i6MovingHPL 1 w s
  let C := i6MovingReg 1
  let T (q : I6PeriodTerm) : I6PeriodExpr :=
    (shuffle p.shareWord q.shareWord).map fun w =>
      ⟨p.coefficient * q.coefficient, p.sharePower, w, [], p.constants ++ q.constants⟩
  let c := (p.coefficient : ℝ) * r ^ p.sharePower * S p.shareWord * (List.map C p.constants).prod
  have he (q : I6PeriodTerm) :
      evaluate r S (fun _ => 1) C (T q) = c * q.evaluate 1 S (fun _ => 1) C := by
    have H (w : List I6MovingLetter) :
        (⟨p.coefficient * q.coefficient, p.sharePower, w, [], p.constants ++ q.constants⟩ :
          I6PeriodTerm).evaluate r S (fun _ => 1) C =
        ((p.coefficient : ℝ) * r ^ p.sharePower * (List.map C p.constants).prod *
          (q.coefficient : ℝ) * (List.map C q.constants).prod) * S w := by
      simp only [I6PeriodTerm.evaluate, Rat.cast_mul, List.map_append, List.prod_append, mul_one]
      ring
    simp only [T, evaluate, List.map_map, Function.comp_def, H, List.sum_map_mul_left]
    rw [← i6_movingHPL_mul ⟨by norm_num,le_rfl⟩ p.shareWord q.shareWord hs]
    simp only [I6PeriodTerm.evaluate, one_pow, one_mul, mul_one, c, S]
    ring
  have h (P : I6PeriodExpr) : evaluate r S (fun _ => 1) C (P.flatMap T) =
      c * evaluate 1 S (fun _ => 1) C P := by
    induction P with
    | nil => simp [evaluate]
    | cons q P ih => rw [List.flatMap_cons, evaluate_append, he, ih, evaluate_cons, mul_add]
  change evaluate r S (fun _ => 1) C
    ((i6SymbolicTransfer p.scaleWord.length p.scaleWord).flatMap T) = _
  rw [h, i6_evaluate_transfer _ _ le_rfl hp, i6_evalFixed_is_wordSum,
    i6_endpointTransfer_eq _ _ le_rfl hp hs]
  rfl

/-- Replace all scale words by fixed share words and endpoint constants. -/
@[expose] def i6TransportScale (P : I6PeriodExpr) : I6PeriodExpr :=
  P.flatMap i6TransportScaleTerm

theorem i6_evaluate_transportScale {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (P : I6PeriodExpr) (h : ∀ p ∈ P, p.scaleWord.head? ≠ some I6MovingLetter.one) :
    evaluate r (fun w => i6MovingHPL 1 w s) (fun _ => 1) (i6MovingReg 1) (i6TransportScale P) =
      value r s 1 P := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [i6TransportScale, List.flatMap_cons, evaluate_append,
      i6_eval_transportTerm hs p (h p List.mem_cons_self)]
    have he := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    unfold i6TransportScale at he
    rw [he]
    rfl

end QED.ThreeLoopE
