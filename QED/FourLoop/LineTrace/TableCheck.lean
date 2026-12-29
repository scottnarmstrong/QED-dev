/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Kernel
public import QED.FourLoop.LineTrace.Code

/-!
# The check of the tables of the program

The four tables of `QED.FourLoop.LineTrace.Kernel` contain the bits, the grades and the parities of
the 2048 blades. Here the kernel compares every entry with the definition.

* `allB`, `blades`: a statement about all blades, checked by the kernel;
* `bit_check`, `list_check`, `grade_check`, `parity_check`: the four tables.
-/

public section

open QED.FourLoop.TraceKernel (force)

namespace QED.FourLoop.LineTrace.Kernel

/-- `f` is true below `n`. -/
def allB (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => Bool.rec false ih (f k)) n

/-- If `allB f n` is true then `f k` is true for all `k < n`. -/
theorem allB_true {f : ℕ → Bool} {n : ℕ} (h : allB f n = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => exact fun k hk => absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    have e : allB f (n + 1) = Bool.rec false (allB f n) (f n) := rfl
    rw [e] at h
    cases hf : f n with
    | false => rw [hf] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hf] at h
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact ih h k hk
      · exact hf

/-- `f` is true for all blades. -/
def blades (f : ℕ → Bool) : Bool := allB (fun i => allB (fun j => f (64 * i + j)) 64) 32

/-- If `blades f` is true then `f b` is true for all `b < 2048`. -/
theorem blades_true {f : ℕ → Bool} (h : blades f = true) : ∀ b < 2048, f b = true := by
  intro b hb
  have h1 := allB_true (allB_true h (b / 64) (by omega)) (b % 64) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at h1

/-- Every entry of the table of the bits is correct: the row `i + 11 * v` contains the blade `b` if
and only if the bit `i` of `b` is `v`. -/
theorem bit_check : allB (fun r => force (row bitTable r) fun x => blades fun b =>
    Nat.beq (Nat.land (Nat.shiftRight x b) 1)
      (Bool.rec 0 1 (Nat.beq (Nat.land (Nat.shiftRight b (r % 11)) 1) (r / 11)))) 22 = true := by
  decide +kernel

/-- The list of the grades gives the number of factors of every blade. -/
theorem list_check : blades (fun b => Nat.beq (gradeK gradeList b) (grade b)) = true := by
  decide +kernel

/-- Every entry of the table of the grades is correct: the row `g < 16` contains the blade `b` if
and only if `b` has at most `g` factors. -/
theorem grade_check : allB (fun g => force (row gradeTable g) fun x => blades fun b =>
    Nat.beq (Nat.land (Nat.shiftRight x b) 1)
      (Bool.rec 0 1 (Nat.ble (gradeK gradeList b) g))) 16 = true := by
  decide +kernel

/-- Every entry of the table of the parities is correct: the rows `i` and `i + 11` give the parities
of the numbers of letters after and before the place `i`. -/
theorem parity_check : allB (fun i => blades fun b =>
    Nat.beq (Nat.land (Nat.shiftRight (row parityTable i) b) 1) (pas false b i % 2) &&
    Nat.beq (Nat.land (Nat.shiftRight (row parityTable (i + 11)) b) 1) (pas true b i % 2))
      11 = true := by
  decide +kernel

end QED.FourLoop.LineTrace.Kernel

end
