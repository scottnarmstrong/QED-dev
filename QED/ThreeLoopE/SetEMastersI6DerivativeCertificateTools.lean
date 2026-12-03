/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeNormalize
import Mathlib.Data.List.Basic

/-!
# Reflection for finite coefficient certificates

Term equality is checked on rational numerators, denominators, and
lists of small letter indices. The encoding is injective.
-/

public section

namespace QED.ThreeLoopE

namespace I6PeriodTerm

/-- An arithmetic encoding of the term data. -/
@[expose] def code (p : I6PeriodTerm) :
    ℤ × ℕ × ℕ × List ℕ × List ℕ × List (List ℕ) :=
  (p.coefficient.num,p.coefficient.den,p.sharePower,p.shareWord.map letterCode,
    p.scaleWord.map letterCode,p.constants.map (List.map letterCode))

private theorem i6_letterCode_injective : Function.Injective letterCode := by
  intro a b
  cases a <;> cases b <;> decide

theorem code_injective : Function.Injective code := by
  intro p q h
  have hw := List.map_injective_iff.mpr i6_letterCode_injective
  have hs := hw (congrArg (fun x => x.2.2.2.1) h)
  have ht := hw (congrArg (fun x => x.2.2.2.2.1) h)
  have hc := (List.map_injective_iff.mpr hw) (congrArg (fun x => x.2.2.2.2.2) h)
  have hp := congrArg (fun x => x.2.2.1) h
  have hr := Rat.ext (congrArg Prod.fst h) (congrArg (fun x => x.2.1) h)
  cases p
  cases q
  cases hs
  cases ht
  cases hc
  cases hp
  cases hr
  rfl

end I6PeriodTerm

/-- Turn equality of the arithmetic encodings into equality of the expressions. -/
theorem i6_periodExpr_eq_of_codes {P Q : I6PeriodExpr}
    (h : P.map I6PeriodTerm.code = Q.map I6PeriodTerm.code) : P = Q :=
  (List.map_injective_iff.mpr I6PeriodTerm.code_injective) h

/-- Compare the components using arithmetic and list Boolean equality. -/
@[expose] def i6ComparePeriodTerms (p q : I6PeriodTerm) : Bool :=
  let a := p.code
  let b := q.code
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 &&
    a.2.2.2.1 == b.2.2.2.1 && a.2.2.2.2.1 == b.2.2.2.2.1 && a.2.2.2.2.2 == b.2.2.2.2.2

private theorem i6_comparePeriodTerms_true {p q : I6PeriodTerm}
    (h : i6ComparePeriodTerms p q = true) :
    p = q := by
  apply I6PeriodTerm.code_injective
  simp only [i6ComparePeriodTerms, Bool.and_eq_true, beq_iff_eq] at h
  exact Prod.ext h.1.1.1.1.1 (Prod.ext h.1.1.1.1.2 (Prod.ext h.1.1.1.2
    (Prod.ext h.1.1.2 (Prod.ext h.1.2 h.2))))

/-- A Boolean calculation proves equality of two finite expressions. -/
theorem i6_periodExpr_eq_of_compare {P Q : I6PeriodExpr}
    (h : P.isEqv Q i6ComparePeriodTerms = true) : P = Q := by
  induction P generalizing Q with
  | nil => cases Q <;> simp_all
  | cons p P ih =>
    cases Q with
    | nil => simp at h
    | cons q Q =>
      rw [List.isEqv_cons_cons, Bool.and_eq_true] at h
      rw [i6_comparePeriodTerms_true h.1, ih h.2]

end QED.ThreeLoopE
