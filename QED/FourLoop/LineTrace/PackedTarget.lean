/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedText

/-! # The rows of a stored target as a register

A row has 256 bits: 14 fields of 4 bits (exponent + 6), host, mark, and from the bit 72 on seven
coefficients of 24 bits, plus `2 ^ 23`, of the powers of `d - 4`. 32 rows stand in one number of the
list. The key of a label is 15 minus the field, in fields of 5 bits. A row `0` is not there: its
lane is 0. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedTest
/-- neighbours are joined; `y` waits if `h` holds -/
noncomputable def pairs (s : Nat) (l : List Nat) : Bool → Nat → List Nat :=
  List.rec (motive := fun _ => Bool → Nat → List Nat) (fun h y => cif h (List.cons y List.nil)
      List.nil)
    (fun x _ ih h y => cif h (List.cons (Nat.add y (Nat.shiftLeft x s)) (ih false (nat_lit 0)))
        (ih true x)) l
/-- all numbers in one, each with `s` bits -/
noncomputable def joined (l : List Nat) (s : Nat) : Nat :=
  Nat.rec (motive := fun _ => List Nat → Nat → Nat) (fun _ _ => nat_lit 0) (fun _ ih l s =>
    List.rec (motive := fun _ => Nat) (nat_lit 0) (fun x tl _ => List.rec (motive := fun _ => Nat) x
      (fun _ _ _ => ih (pairs s l false (nat_lit 0)) (Nat.mul (nat_lit 2) s)) tl) l) (nat_lit 24) l
          s
/-- the field of `k` bits at `a` of every lane, brought to `b` -/
noncomputable def field (u y a k b : Nat) : Nat :=
  let z := Nat.land y (Nat.mul u (Nat.shiftLeft (low k) a))
  cif (Nat.ble a b) (Nat.shiftLeft z (Nat.sub b a)) (Nat.shiftRight z (Nat.sub a b))
/-- `Σ_{i < n}` of the fields at `a + k i`, brought to `b + t i` -/
noncomputable def fields (u y a k b t n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) (nat_lit 0)
  (fun i ih => Nat.add ih (field u y (Nat.add a (Nat.mul k i)) k (Nat.add b (Nat.mul t i)))) n
/-- `Σ_{i < n} c * 2 ^ (b + t i)` -/
noncomputable def every (c b t n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) (nat_lit 0)
  (fun i ih => Nat.add ih (Nat.shiftLeft c (Nat.add b (Nat.mul t i)))) n
/-- 1 in the lanes of the rows that are not 0 -/
noncomputable def there (u y : Nat) : Nat :=
  Nat.shiftRight (Nat.land (Nat.add y (Nat.mul u (low (nat_lit 256))))
      (Nat.shiftLeft u (nat_lit 256))) (nat_lit 256)
/-- the lanes of the rows `y`; `t` is 1 where a row is -/
noncomputable def laneOf (u y t : Nat) : Nat :=
  Nat.add (Nat.land (Nat.sub (Nat.add (fields u y (nat_lit 72) (nat_lit 24) (nat_lit 0) bd
      (nat_lit 7)) (Nat.shiftLeft t V))
      (Nat.mul t (every (nat_lit 8388608) (nat_lit 0) bd (nat_lit 7)))) (Nat.mul u (low V)))
    (Nat.sub (Nat.mul t (Nat.add (every (nat_lit 15) V (nat_lit 5) (nat_lit 8))
        (every (nat_lit 15) (Nat.add V E) (nat_lit 5) (nat_lit 6))))
      (Nat.add (fields u y (nat_lit 0) (nat_lit 4) V (nat_lit 5) (nat_lit 8))
        (fields u y (nat_lit 32) (nat_lit 4) (Nat.add V E) (nat_lit 5) (nat_lit 6))))
/-- the lanes of the rows of `l`; `2 ^ p` is at least their number, `es` is `p - 1, ..., 0` -/
noncomputable def rowLanes (p : Nat) (es : NL) (l : List Nat) : Nat := wide (nat_lit 256) p es
    (joined l (nat_lit 8192)) fun y =>
  let u := U (Nat.shiftLeft (nat_lit 1) p)
  laneOf u y (there u y)
/-- the register of the rows; `n` is their number -/
noncomputable def rowBlk (p n : Nat) (es : NL) (l : List Nat) : Blk := .cons (nat_lit 0) n
    (rowLanes p es l) .nil

/-- the exponents `p - 1, ..., 0` -/
noncomputable def isDown (es : NL) : Nat → Bool := NL.rec (motive := fun _ => Nat → Bool)
    (fun p => Nat.beq p (nat_lit 0))
  (fun e _ ih p => cif (Nat.beq p (Nat.succ e)) (ih e) false) es
/-- each number has 32 rows, `2 ^ p` lanes are enough, `joined` has rounds enough, and there is no
row from the place `n` on -/
noncomputable def okRows (p n : Nat) (es : NL) (l : List Nat) : Bool :=
  cif (Nat.ble p (nat_lit 28)) (cif (isDown es p)
      (cif (Nat.ble (Nat.mul (nat_lit 32) l.length) (Nat.shiftLeft (nat_lit 1) p))
      (cif (Nat.ble n (Nat.shiftLeft (nat_lit 1) p))
    (cif (Nat.beq (Nat.shiftRight (joined l (nat_lit 8192)) (Nat.mul (nat_lit 256) n)) (nat_lit 0))
      (List.rec (motive := fun _ => Bool) true (fun s _ ih =>
          cif (Nat.beq (Nat.shiftRight s (nat_lit 8192)) (nat_lit 0)) ih false) l) false) false)
          false) false) false
end QED.FourLoop.LineTrace.PackedTest
