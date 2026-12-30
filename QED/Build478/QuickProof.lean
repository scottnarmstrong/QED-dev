/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.Build478.RowQuick
import Mathlib.Tactic.Ring

/-!
# The four natural accumulators give the tested integer
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB.Ratio.Quick

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindZ bindN_eq bindZ_eq)

noncomputable section

private def current (z p n a b : ℕ) : ℤ := ((p + z * b : ℕ) : ℤ) - (n + z * a : ℕ)

private theorem step (z u p n a b : ℕ) (m : ℤ) (c : ℤ → Bool) :
    sparse z [u] [m] p n a b (fun p n a b => c (current z p n a b)) =
      c (Int.add (current z p n a b) (Int.mul (Int.subNatNat u z) m)) := by
  have ia (x y : ℤ) : Int.add x y = x + y := rfl
  have im (x y : ℤ) : Int.mul x y = x * y := rfl
  rw [ia, im, Int.subNatNat_eq_coe]
  cases m with
  | ofNat k =>
    change (bif Nat.beq u z then c (current z p n a b)
      else carry u (p + u * k) (a + k) fun x y => c (current z x n y b)) = _
    rw [carry_eq]
    cases h : Nat.beq u z with
    | true => simp [Nat.eq_of_beq_eq_true h]
    | false =>
      simp only [Bool.cond_false, current, Int.ofNat_eq_natCast]
      congr 1
      push_cast
      ring
  | negSucc k =>
    change (bif Nat.beq u z then c (current z p n a b)
      else carry u (n + u * (k + 1)) (b + (k + 1)) fun x y => c (current z p x a y)) = _
    rw [carry_eq]
    cases h : Nat.beq u z with
    | true => simp [Nat.eq_of_beq_eq_true h]
    | false =>
      simp only [Bool.cond_false, current, Int.negSucc_eq]
      congr 1
      push_cast
      ring

/-- The column sum passed to the continuation equals the signed version. -/
theorem sum_eq (U : ITree Vals) (z : ℕ) (Y : List ℕ) (es : List (ℕ × List (List ℤ)))
    (c : ℤ → Bool) : sum U z Y es c = accum U z Y es 0 c := by
  have aux : ∀ l p n a b, add U z Y l p n a b (fun p n a b => c (current z p n a b)) =
      accum U z Y l (current z p n a b) c := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons e l ih =>
      intro p n a b
      let u := at' z (logOf 0 (U.get e.1).u).1 0
      change bindN u (fun u => evaluate (first e.2) Y e.1 e.1 fun m => tagged e.1 m fun m =>
        sparse z [u] [m] p n a b fun p n a b =>
          add U z Y l p n a b (fun p n a b => c (current z p n a b))) =
        bindZ (Int.subNatNat u z) fun u => evaluate (first e.2) Y e.1 e.1 fun m =>
          tagged e.1 m fun m => bindZ (Int.add (current z p n a b) (Int.mul u m)) fun t =>
            accum U z Y l t c
      simp only [bindN_eq, bindZ_eq, ih]
      refine congrArg _ (funext fun m => congrArg _ (funext fun t => ?_))
      exact step z u p n a b t (fun x => accum U z Y l x c)
  simpa only [sum, bindZ_eq, Int.subNatNat_eq_coe, Nat.add_eq, Nat.mul_eq, current, mul_zero,
    add_zero, Nat.cast_zero, sub_zero] using aux es 0 0 0 0

/-- The delayed offset gives the same column test. -/
theorem one_eq (s : Spec) (U : ITree Vals) (low lowS : ℕ) (Y : List ℕ) (j : ℕ) (c : Col) :
    one s U low lowS Y j c = Ratio.one s U low lowS Y j c := by
  simp only [one, Ratio.one, sum_eq]

/-- The two ordinary checks give identical answers on every range. -/
theorem part_eq (U : ITree Vals) (S : List Col) (L : LegData) (e a : ℕ) (f df : ℤ) (j : ℕ) :
    part U S L e a f df j = Ratio.part U S L e a f df j := by
  simp only [part, Ratio.part, many, Ratio.many, one_eq]

end

end QED.FourLoop.GroupV.LegsB.Ratio.Quick
