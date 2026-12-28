/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SideBound
public import QED.FourLoop.Passage.RowStored

/-!
# The bounds of the functions in a stored row

* `sideQ`: the bound `sideB` of a combination of labels with rational numbers;
* `boundTest`: the comparison of these bounds with the stored bounds of one function, on all legs;
* `boundTest_fin`, `boundTest_far`, `boundTest_pow`: it gives the three conditions of
  `bounded_of_labels` for this function.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.FourLoop.Passage.Leg (Stored allBelow allBelow_sound)

/-- The bound `sideB` with rational numbers. -/
def sideQ (B : ℕ → ℚ) (n : ℕ → ℕ) (S : Side) (f : ℤ → ℚ) : ℚ :=
  (S.map fun u => B u.1 * ((low u.2).map fun t => |(t.2.2 : ℚ)| * f (t.1 - n u.1)).sum).sum

theorem cast_sideQ (B : ℕ → ℚ) (n : ℕ → ℕ) (S : Side) (f : ℤ → ℚ) :
    (sideQ B n S f : ℝ) = sideB (fun κ => B κ) n S fun e => f e := by
  have h1 {α : Type} (l : List α) (g : α → ℚ) :
      (((l.map g).sum : ℚ) : ℝ) = (l.map fun a => (g a : ℝ)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, Rat.cast_add, ih, List.map_cons, List.sum_cons]
  rw [sideQ, sideB, h1]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  rw [Rat.cast_mul, h1]
  congr 2
  refine List.map_congr_left fun t _ => ?_
  rw [Rat.cast_mul, Rat.cast_abs, Rat.cast_intCast]

/-- **The test of the stored bounds of the function `i`**, which is the combination `S`. The label
`κ` has the bound `B κ * x ^ (-n κ)` for `x ≥ 1`. -/
def boundTest (D : Stored) (B : ℕ → ℚ) (n : ℕ → ℕ) (S : Side) (i : ℕ) : Bool :=
  and (allBelow (fun k => decide (sideQ B n S (fun e => max (D.x k ^ e) (D.x (k + 1) ^ e)) ≤
      D.b k i)) D.K)
    (and (decide (sideQ B n S (fun _ => 1) ≤ D.b D.K i))
      (S.all fun u => (low u.2).all fun t => decide ((t.1 : ℤ) - n u.1 ≤ D.as.getD i 0)))

variable {N : ℕ} {D : Stored} {B : ℕ → ℚ} {n : ℕ → ℕ} {S : Side} {i : Fin N}

/-- **The bounds on the legs at finite `x`.** -/
theorem boundTest_fin (h : boundTest D B n S i = true) (k : ℕ) (hk : k < (D.row N).K) :
    sideB (fun κ => B κ) n S (fun e => max ((D.row N).p k ^ e) ((D.row N).p (k + 1) ^ e)) ≤
      (D.row N).B k ⟨i, 0⟩ := by
  have h1 := of_decide_eq_true (allBelow_sound ((Bool.and_eq_true _ _).to_iff.1 h).1 k hk)
  have h2 := (Rat.cast_le (K := ℝ)).2 h1
  rw [cast_sideQ] at h2
  refine le_of_eq_of_le ?_ h2
  congr 1
  funext e
  rw [Rat.cast_max, Rat.cast_zpow, Rat.cast_zpow]
  rfl

/-- **The bound on the last leg.** -/
theorem boundTest_far (h : boundTest D B n S i = true) :
    sideB (fun κ => B κ) n S (fun _ => 1) ≤ (D.row N).B (D.row N).K ⟨i, 0⟩ := by
  have h1 := of_decide_eq_true ((Bool.and_eq_true _ _).to_iff.1
    ((Bool.and_eq_true _ _).to_iff.1 h).2).1
  have h2 := (Rat.cast_le (K := ℝ)).2 h1
  rw [cast_sideQ] at h2
  refine le_of_eq_of_le ?_ h2
  congr 1
  funext e
  exact Rat.cast_one.symm

/-- **The exponent on the last leg.** -/
theorem boundTest_pow (h : boundTest D B n S i = true) : ∀ u ∈ S, ∀ t ∈ low u.2,
    (t.1 : ℤ) - n u.1 ≤ (D.row N).a ⟨i, 0⟩ := fun u hu t ht =>
  of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 ((Bool.and_eq_true _ _).to_iff.1
    ((Bool.and_eq_true _ _).to_iff.1 h).2).2 u hu) t ht)

end QED.FourLoop.LoopB.Passage
