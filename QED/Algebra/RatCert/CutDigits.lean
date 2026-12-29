/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.StoredFast
public import QED.Algebra.CompactCert.Core

/-!
# Stored labels: the rows of one function, cut out of a block

`blockDigits` widens a whole block and takes the rows of one function from the result. A block has
64 rows or more and a function has about ten, so most of the work is lost, and the kernel keeps all
of it in memory. `cutDigits` takes the rows of the function first and widens only these.

One multiplication moves `n` digits of `p` bits from the distance `p` to the distance `q`: the
product with `1 + 2 ^ (q - p) + 2 ^ (2 (q - p)) + ...` has the digit `i` at the bit `q i`, and a
mask removes the rest. The copies do not overlap if `p (n + 1) ≤ q`. The rows are moved like this
first, and then the digits in all rows, in one step or in two. If the numbers do not fit, the cut
rows are widened with `spreadBlock`.

The digits are read as `S.x`, and the block `S` should be a name or an expression that tells the
blocks apart, not the block written out. The kernel finds the terms that it knows by a hash that
sees only the lowest 64 bits of a number, and these agree for all blocks that begin with a zero.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open QED.Algebra.CompactCert (force)

noncomputable section

/-- `a` rows of `z` digits with `b` bits: each row gets the distance `w nz`. -/
def widenRows (w nz b z a x : Nat) : Nat :=
  Nat.land (Nat.mul x (copies (nat_lit 1) (Nat.sub (Nat.mul w nz) (Nat.mul b z)) a))
    (copies (ones (Nat.mul b z)) (Nat.mul w nz) a)

/-- In each of `a` rows, `n` groups of `h` digits: each group gets the distance `w h`. -/
def widenGroups (w nz b h n a x : Nat) : Nat :=
  Nat.land (Nat.mul x (copies (nat_lit 1) (Nat.sub (Nat.mul w h) (Nat.mul b h)) n))
    (copies (copies (ones (Nat.mul b h)) (Nat.mul w h) n) (Nat.mul w nz) a)

/-- In each of `n` groups in `a` rows, `h` digits: each digit gets the distance `w`. -/
def widenDigits (w nz b h n a x : Nat) : Nat :=
  Nat.land (Nat.mul x (copies (nat_lit 1) (Nat.sub w b) h))
    (copies (copies (copies (ones b) w h) (Nat.mul w h) n) (Nat.mul w nz) a)

/-- So many digits of `b` bits can be moved to the distance `w` in one step. -/
def widenCount (w b : Nat) : Nat := Nat.pred (Nat.div w b)

/-- The number of groups of `h` digits for `z` digits. -/
def groupCount (z h : Nat) : Nat := Nat.div (Nat.pred (Nat.add z h)) h

/-- The rows and their digits can be moved by multiplications. -/
def widenFits (w nz b z a : Nat) : Bool :=
  lazyAnd (lazyAnd (Nat.ble (Nat.mul (Nat.mul b z) (Nat.succ a)) (Nat.mul w nz))
    (Nat.ble (Nat.succ a) (nat_lit 65536))) <|
  force (widenCount w b) fun h => lazyAnd (Nat.ble (nat_lit 1) h)
    (Bool.rec (lazyAnd (Nat.ble (groupCount z h) h) (Nat.ble (Nat.mul h (groupCount z h)) nz))
      (Nat.ble z nz) (Nat.ble z h))

/-- The `a` rows `x` of `z` digits with `b` bits at the distances of a class, by multiplications. -/
def widen (w nz b z a x : Nat) : Nat :=
  force (widenCount w b) fun h => Bool.rec
    (force (groupCount z h) fun n =>
      widenDigits w nz b h n a (widenGroups w nz b h n a (widenRows w nz b z a x)))
    (widenDigits w nz b z (nat_lit 1) a (widenRows w nz b z a x)) (Nat.ble z h)

/-- The block with `2 ^ l` rows from the row `r` of a block on. -/
def cutBlock (S : DigitBlock) (r l : Nat) : DigitBlock :=
  DigitBlock.rec (fun b z _ _ _ => ⟨b, z, Nat.succ (Nat.log2 (Nat.mul z (twoPow l))), l,
    bitField S.x (Nat.mul (Nat.mul b z) r) (Nat.mul (Nat.mul b z) (twoPow l))⟩) S

/-- **The rows `r, ..., r + a - 1` of a block at the distances of the class**, as `blockDigits`, but
only these rows are widened. -/
def cutDigits (c : DigitClass) (S : DigitBlock) (r a : Nat) : Nat :=
  force r fun r => force a fun a => DigitClass.rec (fun w nz => DigitBlock.rec (fun b z _ _ _ =>
    Bool.rec
      (Bool.rec (blockDigits c S r a)
        (bitField (spreadBlock c (cutBlock S r (Nat.succ (Nat.log2 a)))) (nat_lit 0) (rows c a))
        (lazyAnd (Nat.ble b w) (Nat.ble z nz)))
      (widen w nz b z a (bitField S.x (Nat.mul (Nat.mul b z) r) (Nat.mul (Nat.mul b z) a)))
      (widenFits w nz b z a)) S) c

end

end QED.Algebra.RatCert.Replay

end
