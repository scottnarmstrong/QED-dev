/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Core
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-!
# Lists of integers from one number

A long list of integers is slow to elaborate, one large numeral is not. `polyOfNat` reads a list of
lists of integers from a number: bits 0 to 7 are the number `w` of bits of a digit, bits 8 to 15 the
length `n` of the inner lists, bits 16 to 23 the number of inner lists, and then the digits follow,
the first one lowest. The digit `x` stands for the integer `x - 2 ^ (w - 1)`.
-/

@[expose] public section

open QED.Algebra.CompactCert (force)

namespace QED.FourLoop.SetThree.Num

/-- The lowest `n` digits with `w` bits of a number, as integers. -/
def digitsOf (w n x : ℕ) : List ℤ :=
  Nat.rec (motive := fun _ => ℕ → List ℤ) (fun _ => [])
    (fun _ ih x => force (Nat.mod x (Nat.shiftLeft (nat_lit 1) w))
        (fun a => Int.subNatNat a (Nat.shiftLeft (nat_lit 1) (Nat.pred w))) ::
      force (Nat.shiftRight x w) ih) n x

/-- `k` lists of `n` digits. -/
def rowsOf (w n k x : ℕ) : List (List ℤ) :=
  Nat.rec (motive := fun _ => ℕ → List (List ℤ)) (fun _ => [])
    (fun _ ih x => digitsOf w n x :: force (Nat.shiftRight x (Nat.mul w n)) ih) k x

/-- **A list of lists of integers from a number.** -/
def polyOfNat (x : ℕ) : List (List ℤ) :=
  force (Nat.mod x 256) fun w => force (Nat.mod (Nat.shiftRight x 8) 256) fun n =>
    force (Nat.mod (Nat.shiftRight x 16) 256) fun k => force (Nat.shiftRight x 24) (rowsOf w n k)

example : polyOfNat 0x79404b020304 = [[3, -4, -8], [-4, 1, -1]] := by decide +kernel

end QED.FourLoop.SetThree.Num

end
