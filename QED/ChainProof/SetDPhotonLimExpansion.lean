/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-! # The even part of a product of affine loop factors -/

public section

namespace QED.ChainProof.SetDWard

/-- Centered reversal keeps precisely the even-cardinality selections of the
centered factors of an affine product. -/
theorem sd_prod_central_even {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ) :
    ((∏ i ∈ s, (a i + b i)) + ∏ i ∈ s, (a i - b i)) / 2 =
      ∑ t ∈ s.powerset.filter (fun t => Even t.card),
        (∏ i ∈ t, b i) * ∏ i ∈ s \ t, a i := by
  simp_rw [sub_eq_add_neg, add_comm (a _), Finset.prod_add, Finset.prod_neg]
  rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases Nat.even_or_odd t.card with he | ho
  · have hh : (-1 : ℂ) ^ t.card = 1 := he.neg_one_pow
    rw [ite_eq_left he, hh, one_mul]
    ring
  · have hh : (-1 : ℂ) ^ t.card = -1 := ho.neg_one_pow
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), hh, neg_one_mul, neg_mul,
      add_neg_cancel, zero_mul]

end QED.ChainProof.SetDWard

end
