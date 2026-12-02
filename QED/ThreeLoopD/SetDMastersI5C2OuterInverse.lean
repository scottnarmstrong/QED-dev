/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterPolylogWords
import QED.ThreeLoopD.SetDMastersI5C2TriInv

/-!
# Outer words at inverse arguments

The inverse polylogarithms use the positive-magnitude inversion
identities and rational word products of logarithms.
-/

public section

open Set Real QED.Polylog

namespace QED.ThreeLoopD.I5C2OuterArgument

open I5C2OuterFactor I5C2OuterTerm

/-- Rational words for the logarithm of an argument. -/
@[expose] def argLog (a : I5C2OuterArgument) : List I5C2OuterTerm := exactLog (argFactors a)

/-- Rational words for the logarithm of the signed complement. -/
@[expose] def complementLog (a : I5C2OuterArgument) : List I5C2OuterTerm :=
  exactLog (complementFactors a)

theorem eval_argLog {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterArgument) : eval s v (argLog a) = (log (arg s v a) : ℂ) := by
  rw [argLog, exactLog_eq hs hv, arg_eq_factorProduct hs hv a]

theorem eval_complementLog {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterArgument) :
    eval s v (complementLog a) =
      (log (if negative a then 1 + arg s v a else 1 - arg s v a) : ℂ) := by
  rw [complementLog, exactLog_eq hs hv, complement_eq_factorProduct hs hv a]

/-- Words for the logarithm of the reciprocal of an argument. -/
@[expose] def inverseLog (a : I5C2OuterArgument) : List I5C2OuterTerm := scale (-1) (argLog a)

theorem eval_inverseLog {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterArgument) : eval s v (inverseLog a) = (log (arg s v a)⁻¹ : ℂ) := by
  rw [inverseLog, eval_scale, eval_argLog hs hv, log_inv, Complex.ofReal_neg]
  simp

/-- Words for the negative dilogarithm at the reciprocal magnitude. -/
@[expose] def inverseWords2 (a : I5C2OuterArgument) : List I5C2OuterTerm :=
  const (-1) [.zetaTwo] ++ scale (-1 / 2) (mul (inverseLog a) (inverseLog a)) ++
    scale (-1) (words2 a)

/-- Words for the negative trilogarithm at the reciprocal magnitude. -/
@[expose] def inverseWords3 (a : I5C2OuterArgument) : List I5C2OuterTerm :=
  words3 a ++ scale (-1) (mul (const 1 [.zetaTwo]) (inverseLog a)) ++
    scale (-1 / 6) (mul (mul (inverseLog a) (inverseLog a)) (inverseLog a))

theorem eval_inverseWords2 {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    {a : I5C2OuterArgument} (ha : negative a = true) :
    eval s v (inverseWords2 a) = (i5C2NegLi2 (arg s v a)⁻¹ : ℂ) := by
  have hh := polylog2_eq_words2 hs hv a
  rw [polylog2, ha, ite_eq_left rfl] at hh
  simp only [inverseWords2, eval_append, eval_scale, eval_const, eval_mul hs hv,
    eval_inverseLog hs hv, ← hh, I5C2OuterScalar.value, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have he := congrArg Complex.ofReal
    (i5C2NegLi2_inv (inv_pos.mpr (arg_pos hs hv a)))
  rw [inv_inv] at he
  push_cast at he
  norm_num at he ⊢
  linear_combination -he

theorem eval_inverseWords3 {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    {a : I5C2OuterArgument} (ha : negative a = true) :
    eval s v (inverseWords3 a) = (i5C2NegLi3 (arg s v a)⁻¹ : ℂ) := by
  have hh := polylog3_eq_words3 hs hv a
  rw [polylog3, ha, ite_eq_left rfl] at hh
  simp only [inverseWords3, eval_append, eval_scale, eval_const, eval_mul hs hv,
    eval_inverseLog hs hv, ← hh, I5C2OuterScalar.value, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have he := congrArg Complex.ofReal
    (i5C2NegLi3_inv (inv_pos.mpr (arg_pos hs hv a)))
  rw [inv_inv] at he
  push_cast at he
  norm_num at he ⊢
  linear_combination -he

end QED.ThreeLoopD.I5C2OuterArgument
