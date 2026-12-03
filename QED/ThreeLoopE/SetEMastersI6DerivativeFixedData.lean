/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeTrailing
public import QED.ThreeLoopE.SetEMastersI6DerivativeShareEndpoint

/-!
# Rational expansion of the fixed endpoint values

First remove the leading singular letter by shuffle regularization.
At the collision share the moving kernels become the standard HPL
kernels, and the trailing zero expansion finishes the conversion.
-/

public section

open QED.Polylog.HPL

namespace QED.ThreeLoopE

open I6PeriodExpr

/-- Write a fixed letter in the common data alphabet. -/
@[expose] def i6EncodeFixedLetter : Letter → I6MovingLetter
  | .zero => .zero
  | .one => .one
  | .negOne => .negShare

/-- Rational orientation of the fixed kernel. -/
@[expose] def i6FixedOrientation : I6MovingLetter → ℚ
  | .one => -1
  | _ => 1

private theorem i6_fixedOrientation_val (a : I6MovingLetter) :
    (i6FixedOrientation a : ℝ) = a.orientation := by
  cases a <;> norm_num [i6FixedOrientation, I6MovingLetter.orientation]

private theorem i6_fixedOrientation_prod (w : List I6MovingLetter) :
    ((w.map i6FixedOrientation).prod : ℝ) = (w.map I6MovingLetter.orientation).prod := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.map_cons, List.prod_cons, Rat.cast_mul, ih,
      i6_fixedOrientation_val]

/-- A fixed endpoint word evaluated in the common alphabet. -/
@[expose] noncomputable def i6FixedValue (w : List I6MovingLetter) : ℝ :=
  hpl (w.map I6MovingLetter.fixed) 1

private theorem i6_fixedValue_encode (w : List Letter) :
    i6FixedValue (w.map i6EncodeFixedLetter) = hpl w 1 := by
  unfold i6FixedValue
  congr 1
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, ih]
    cases a <;> rfl

/-- The nonzero rational coefficients of the regular endpoint expansion. -/
@[expose] def i6LeadingTerms (w : List I6MovingLetter) : List (ℚ × List I6MovingLetter) :=
  (i6MovingRegExpandWord w).filterMap fun p =>
    if p.2.1 = 0 then some (p.1,p.2.2) else none

private theorem i6_leadingTerms_eval (w : List I6MovingLetter) :
    ((i6LeadingTerms w).map fun p => (p.1 : ℝ) * i6MovingHPL 1 p.2 1).sum =
      i6MovingReg 1 w := by
  unfold i6LeadingTerms i6MovingReg i6MovingEvalExp
  generalize i6MovingRegExpandWord w = L
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨q,k,u⟩
    cases k with
    | zero =>
      simp only [List.filterMap_cons, ite_true, List.map_cons, List.sum_cons, pow_zero, mul_one]
      rw [ih]
    | succ k =>
      have hk : k + 1 ≠ 0 := Nat.succ_ne_zero _
      simpa only [List.filterMap_cons, ite_eq_right hk, List.map_cons, List.sum_cons,
        zero_pow hk, mul_zero, zero_mul, zero_add] using ih

private theorem i6_leadingTerms_head (w : List I6MovingLetter) (p : ℚ × List I6MovingLetter)
    (hp : p ∈ i6LeadingTerms w) : (p.2.map I6MovingLetter.fixed).head? ≠ some Letter.one := by
  unfold i6LeadingTerms at hp
  obtain ⟨u, hu, he⟩ := List.mem_filterMap.mp hp
  split at he
  next _ =>
    cases he
    have H := head_ne_one_of_mem_i6MovingRegExpandWord w hu
    rcases u with ⟨q,n,w⟩
    cases w with
    | nil => exact (by decide : none ≠ some Letter.one)
    | cons a w =>
      cases a with
      | one => exact (H rfl).elim
      | zero => exact (by decide : some Letter.zero ≠ some Letter.one)
      | negShare | negInvShare => exact (by decide : some Letter.negOne ≠ some Letter.one)
  next _ => contradiction

/-- Fixed HPL expression for one regular endpoint word. -/
@[expose] def i6FixedExpandWord (w : List I6MovingLetter) : List (ℚ × List I6MovingLetter) :=
  (i6LeadingTerms w).flatMap fun p =>
    (i6TrailingWord (p.2.map I6MovingLetter.fixed)).map fun u =>
      (p.1 * (p.2.map i6FixedOrientation).prod * u.1, u.2.map i6EncodeFixedLetter)

theorem i6_fixedExpandWord_eval (w : List I6MovingLetter) :
    ((i6FixedExpandWord w).map fun p => (p.1 : ℝ) * i6FixedValue p.2).sum = i6MovingReg 1 w := by
  rw [← i6_leadingTerms_eval w]
  have H (L : List (ℚ × List I6MovingLetter)) (hL : L ⊆ i6LeadingTerms w) :
      ((L.flatMap (fun p =>
        (i6TrailingWord (p.2.map I6MovingLetter.fixed)).map fun u =>
          (p.1 * (p.2.map i6FixedOrientation).prod * u.1, u.2.map i6EncodeFixedLetter))).map
            fun p => (p.1 : ℝ) * i6FixedValue p.2).sum =
        (L.map fun p => (p.1 : ℝ) * i6MovingHPL 1 p.2 1).sum := by
    induction L with
    | nil => rfl
    | cons p L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append,
        ih (fun _ hx => hL (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons]
      congr 1
      simp only [List.map_map, Function.comp_def, Rat.cast_mul, i6_fixedValue_encode, mul_assoc,
        i6_fixedOrientation_prod, List.sum_map_mul_left]
      rw [i6_hpl_trailing_word _ (i6_leadingTerms_head w p (hL List.mem_cons_self)),
        i6_movingHPL_at_one]
  exact H _ (fun _ h => h)

/-- Expand products of regular endpoint words into rational products of ordinary HPL values. -/
@[expose] def i6FixedExpandProduct : List (List I6MovingLetter) → I6PeriodExpr
  | [] => [{coefficient := 1}]
  | w :: W =>
    let P := i6FixedExpandProduct W
    (i6FixedExpandWord w).flatMap fun q =>
      P.map fun p =>
        {p with
          coefficient := q.1 * p.coefficient
          constants := if q.2.isEmpty then p.constants else q.2 :: p.constants}

private theorem i6_fixedValue_empty : i6FixedValue [] = 1 := rfl

theorem i6_fixedExpandProduct_eval (W : List (List I6MovingLetter)) :
    evaluate 1 (fun _ => 1) (fun _ => 1) i6FixedValue (i6FixedExpandProduct W) =
      (W.map (i6MovingReg 1)).prod := by
  induction W with
  | nil => simp [i6FixedExpandProduct, evaluate, I6PeriodTerm.evaluate]
  | cons w W ih =>
    let P := i6FixedExpandProduct W
    let V := evaluate 1 (fun _ => 1) (fun _ => 1) i6FixedValue P
    have H (q : ℚ × List I6MovingLetter) :
        evaluate 1 (fun _ => 1) (fun _ => 1) i6FixedValue
          (P.map fun p =>
            {p with
              coefficient := q.1 * p.coefficient
              constants := if q.2.isEmpty then p.constants else q.2 :: p.constants}) =
          ((q.1 : ℝ) * i6FixedValue q.2) * V := by
      unfold V evaluate
      rw [List.map_map, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_def, I6PeriodTerm.evaluate, Rat.cast_mul, mul_one, one_pow, one_mul]
      rcases q with ⟨c,u⟩
      cases u with
      | nil => simp [i6_fixedValue_empty, mul_assoc]
      | cons a u =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.map_cons, List.prod_cons]
        ring
    let f (q : ℚ × List I6MovingLetter) := P.map fun p =>
      {p with
        coefficient := q.1 * p.coefficient
        constants := if q.2.isEmpty then p.constants else q.2 :: p.constants}
    have he (Q : List (ℚ × List I6MovingLetter)) :
        evaluate 1 (fun _ => 1) (fun _ => 1) i6FixedValue (Q.flatMap f) =
          (Q.map (fun q => (q.1 : ℝ) * i6FixedValue q.2)).sum * V := by
      induction Q with
      | nil => simp [evaluate]
      | cons q Q ihQ =>
        rw [List.flatMap_cons, evaluate_append, H q, ihQ, List.map_cons, List.sum_cons, add_mul]
    change evaluate 1 (fun _ => 1) (fun _ => 1) i6FixedValue
      ((i6FixedExpandWord w).flatMap f) = _
    rw [he, i6_fixedExpandWord_eval]
    unfold V P
    rw [ih, List.map_cons, List.prod_cons]

/-- Convert the share primitive's endpoint into a polynomial in ordinary HPL values. -/
@[expose] def i6FixedExpand (P : I6PeriodExpr) : I6PeriodExpr :=
  P.flatMap fun p => scale p.coefficient (i6FixedExpandProduct (p.shareWord :: p.constants))

theorem i6_fixedExpand_eval (P : I6PeriodExpr) :
    evaluate 1 (fun _ => 1) (fun _ => 1) i6FixedValue (i6FixedExpand P) =
      i6WordCombinationReg 1 (i6ShareWords P) := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [i6FixedExpand, List.flatMap_cons, evaluate_append, evaluate_scale,
      i6_fixedExpandProduct_eval]
    change _ + evaluate 1 (fun _ => 1) (fun _ => 1) i6FixedValue (i6FixedExpand P) = _
    rw [ih]
    simp only [i6WordCombinationReg, i6ShareWords, List.map_cons, List.sum_cons, List.prod_cons]
    ring

end QED.ThreeLoopE
