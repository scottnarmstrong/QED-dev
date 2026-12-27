/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Core

/-!
# Unpacking the stored multipliers of certificates in two variables

`storedY` and `powersY` give the same numbers as `stored` and `powers`, up to multiples of the
modulus, for polynomials without the third variable. It first
moves all coefficients to their final distance, in a number which is as short as the polynomial
allows, and only then the powers of the second variable. The kernel keeps all intermediate results,
so this takes less memory.

Nothing is proved about these functions: the numbers which they give are only guesses, and the check
of the columns decides whether they are accepted.
-/

@[expose] public section

namespace QED.Algebra.CompactCert

noncomputable section

/-- `bias + r (p - o)` for the polynomial `p - o` packed in `a` as for `unpack`, if it does not
contain the third variable. -/
def unpackY (W s bias r a : Nat) : Nat :=
  force (cut a (nat_lit 0) (nat_lit 8)) fun w => force (cut a (nat_lit 8) (nat_lit 8)) fun i =>
  force (cut a (nat_lit 16) (nat_lit 8)) fun j =>
  Nat.sub (Nat.add bias (Nat.mul r (spread (nat_lit 7) (Nat.mul W i) s j (nat_lit 1)
    (spread (nat_lit 11) w W (Nat.mul i j) (nat_lit 1) (Nat.shiftRight a (nat_lit 32))))))
    (Nat.mul r (Nat.mul (Nat.shiftLeft (nat_lit 1) (Nat.pred w)) (Nat.mul (rep W i) (rep s j))))

/-- A product of powers as `powers`, reduced modulo `M` after each multiplication. -/
def powersY (M : Nat) (f : Nat → Nat) (ps : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => nat_lit 1)
    (fun p _ ih e => cif Nat.beq e (nat_lit 0) then nat_lit 1 else
      force (Nat.mod e (nat_lit 16)) fun n => cif Nat.beq n (nat_lit 0)
        then ih (Nat.shiftRight e (nat_lit 4))
        else Nat.mod (Nat.mul (Nat.mod (Nat.pow (f p) n) M) (ih (Nat.shiftRight e (nat_lit 4)))) M)
    ps

/-- A stored multiplier, in the format of `stored`: 16 bits for the number of a factor, 96 bits for
an integer factor, and a packed polynomial in two variables. -/
def storedY (W s bias : Nat) (fac : Nat → Nat) (a : Nat) : Nat :=
  unpackY W s bias (Nat.mul (force (cut a (nat_lit 0) (nat_lit 16)) fac)
    (cut a (nat_lit 16) (nat_lit 96))) (Nat.shiftRight a (nat_lit 112))

end

end QED.Algebra.CompactCert
