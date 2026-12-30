/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextTableFunctions

/-!
# Unpacking of the multipliers, 5248 bits

A record of a 24-order table stores the multipliers of its rows as one number `M`: the numerators
over the denominator `D` of the record, `g` rows side by side in each coefficient, beginning with
the order number `k`. The functions of this file move the 32 multipliers to their places and bring
them to the common denominator `N` of the file, or of the table of closing rows. That the results
are multipliers of the right size is proved for all numbers `M` in `NextUnpackingBounds.lean`;
whether they are the right ones is decided by the sums at the labels, which use only their values.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Next

/-- The number of bits of one coefficient of a multiplier in this library; the loader of the tables
reads it. -/
def coefficientBits : Nat := 5248

/-- The number of orders of a multiplier in this library; the loader of the tables reads it. -/
def orderCount : Nat := 24

/-- The number whose lowest `q` bits are one. -/
def lowBits (q : Nat) : Nat := Nat.sub (Nat.pow (nat_lit 2) q) (nat_lit 1)

/-- A one in the lowest bit of each coefficient of `w` bits, for all coefficients in `q` bits. -/
def coefficientOnes (w q : Nat) : Nat := Nat.div (lowBits q) (lowBits w)

/-- The mask for the numerators of one row, `b` bits in each coefficient. -/
def rowMask (w b q : Nat) : Nat := Nat.mul (coefficientOnes w q) (lowBits b)

/-- The number that takes away the bias `2 ^ (b - 1)` of all numerators, times the factor `S`. -/
def biasCorrection (w b q S : Nat) : Nat :=
  Nat.sub (Nat.pow (nat_lit 2) (Nat.add q w))
    (Nat.mul (Nat.shiftLeft (coefficientOnes w q) (Nat.sub b (nat_lit 1))) S)

/-- One multiplier. Its numerators stand in `M` from the bit `o` on, in the places of the mask `K`;
they are multiplied by `S`, the number `C` takes away their bias, and `E` cuts the result to its
bits. It is moved up by `s` bits and gets the tag 1. -/
def multiplier (M K S C E s o : Nat) : Nat :=
  Nat.succ (Nat.shiftLeft (Nat.land (Nat.add (Nat.mul (Nat.land (Nat.shiftRight M o) K) S) C) E) s)

/-- The first bit of the row `r` if `g` rows stand side by side at the distance `d`, with `q` bits
for all coefficients. -/
def rowStart (g d q r : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.mod r g) d) (Nat.mul (Nat.div r g) q)

/-- The 32 multipliers of `M`, for the constants of `multiplier` and `rowStart`. -/
def unpackRows (M g d q S K C E s : Nat) : VR :=
  VR.mk
    (multiplier M K S C E s (rowStart g d q (nat_lit 0)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 1)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 2)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 3)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 4)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 5)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 6)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 7)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 8)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 9)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 10)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 11)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 12)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 13)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 14)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 15)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 16)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 17)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 18)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 19)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 20)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 21)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 22)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 23)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 24)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 25)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 26)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 27)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 28)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 29)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 30)))
    (multiplier M K S C E s (rowStart g d q (nat_lit 31)))

/-- The first `n` multipliers of `M`; the others are 1, the tag alone. -/
def unpackSomeRows (n M g d q S K C E s : Nat) : VR :=
  VR.mk
    (one (Nat.ble (nat_lit 1) n) (multiplier M K S C E s (rowStart g d q (nat_lit 0))))
    (one (Nat.ble (nat_lit 2) n) (multiplier M K S C E s (rowStart g d q (nat_lit 1))))
    (one (Nat.ble (nat_lit 3) n) (multiplier M K S C E s (rowStart g d q (nat_lit 2))))
    (one (Nat.ble (nat_lit 4) n) (multiplier M K S C E s (rowStart g d q (nat_lit 3))))
    (one (Nat.ble (nat_lit 5) n) (multiplier M K S C E s (rowStart g d q (nat_lit 4))))
    (one (Nat.ble (nat_lit 6) n) (multiplier M K S C E s (rowStart g d q (nat_lit 5))))
    (one (Nat.ble (nat_lit 7) n) (multiplier M K S C E s (rowStart g d q (nat_lit 6))))
    (one (Nat.ble (nat_lit 8) n) (multiplier M K S C E s (rowStart g d q (nat_lit 7))))
    (one (Nat.ble (nat_lit 9) n) (multiplier M K S C E s (rowStart g d q (nat_lit 8))))
    (one (Nat.ble (nat_lit 10) n) (multiplier M K S C E s (rowStart g d q (nat_lit 9))))
    (one (Nat.ble (nat_lit 11) n) (multiplier M K S C E s (rowStart g d q (nat_lit 10))))
    (one (Nat.ble (nat_lit 12) n) (multiplier M K S C E s (rowStart g d q (nat_lit 11))))
    (one (Nat.ble (nat_lit 13) n) (multiplier M K S C E s (rowStart g d q (nat_lit 12))))
    (one (Nat.ble (nat_lit 14) n) (multiplier M K S C E s (rowStart g d q (nat_lit 13))))
    (one (Nat.ble (nat_lit 15) n) (multiplier M K S C E s (rowStart g d q (nat_lit 14))))
    (one (Nat.ble (nat_lit 16) n) (multiplier M K S C E s (rowStart g d q (nat_lit 15))))
    (one (Nat.ble (nat_lit 17) n) (multiplier M K S C E s (rowStart g d q (nat_lit 16))))
    (one (Nat.ble (nat_lit 18) n) (multiplier M K S C E s (rowStart g d q (nat_lit 17))))
    (one (Nat.ble (nat_lit 19) n) (multiplier M K S C E s (rowStart g d q (nat_lit 18))))
    (one (Nat.ble (nat_lit 20) n) (multiplier M K S C E s (rowStart g d q (nat_lit 19))))
    (one (Nat.ble (nat_lit 21) n) (multiplier M K S C E s (rowStart g d q (nat_lit 20))))
    (one (Nat.ble (nat_lit 22) n) (multiplier M K S C E s (rowStart g d q (nat_lit 21))))
    (one (Nat.ble (nat_lit 23) n) (multiplier M K S C E s (rowStart g d q (nat_lit 22))))
    (one (Nat.ble (nat_lit 24) n) (multiplier M K S C E s (rowStart g d q (nat_lit 23))))
    (one (Nat.ble (nat_lit 25) n) (multiplier M K S C E s (rowStart g d q (nat_lit 24))))
    (one (Nat.ble (nat_lit 26) n) (multiplier M K S C E s (rowStart g d q (nat_lit 25))))
    (one (Nat.ble (nat_lit 27) n) (multiplier M K S C E s (rowStart g d q (nat_lit 26))))
    (one (Nat.ble (nat_lit 28) n) (multiplier M K S C E s (rowStart g d q (nat_lit 27))))
    (one (Nat.ble (nat_lit 29) n) (multiplier M K S C E s (rowStart g d q (nat_lit 28))))
    (one (Nat.ble (nat_lit 30) n) (multiplier M K S C E s (rowStart g d q (nat_lit 29))))
    (one (Nat.ble (nat_lit 31) n) (multiplier M K S C E s (rowStart g d q (nat_lit 30))))
    (one (Nat.ble (nat_lit 32) n) (multiplier M K S C E s (rowStart g d q (nat_lit 31))))

/-- The multipliers with `w` bits for a coefficient, `b` bits for a numerator, `q` bits for all
coefficients and the factor `S` to the common denominator, moved up by `s` bits; `n = 32` rows, or
the first `n` ones. -/
noncomputable def unpack (n M g w b q S s : Nat) : VR :=
  Bool.rec
    (unpackSomeRows n M g (Nat.div w g) q S (rowMask w b q) (biasCorrection w b q S) (lowBits q) s)
    (unpackRows M g (Nat.div w g) q S (rowMask w b q) (biasCorrection w b q S) (lowBits q) s)
    (Nat.beq n (nat_lit 32))

/-- The multipliers of a record with `n` rows: `g` rows side by side, `b` bits for a numerator,
first order `k`, denominator `D`, packed numerators `M`; `N` is the common denominator of the file,
or of the table of closing rows. -/
noncomputable def multipliers (N n g b k D M : Nat) : VR :=
  unpack n M g (nat_lit 5248) b (Nat.mul (nat_lit 5248) (Nat.sub (nat_lit 24) k)) (Nat.div N D)
    (Nat.add (nat_lit 64) (Nat.mul (nat_lit 5248) k))

end QED.FourLoop.GroupV.Relations.Next
