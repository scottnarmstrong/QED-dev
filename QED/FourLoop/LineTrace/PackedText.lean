/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLayouts

/-! # Registers of the text as dense numbers, spread into lanes

Nothing has to be proved about these numbers. Only the value of these closed expressions matters:
the same constant stands at the end of a part and at the start of the next one. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedTest
/-- a part of a run: the instructions are in order and the test is passed -/
noncomputable def testP (N : Nat) (l : LP) (e : Env) (z : End) : Bool := cif (okL l) (testT N l e z)
    false
/-! ### Dense numbers -/
/-- the block `a` repeated `2 ^ k` times with the distance `g` -/
noncomputable def rept (a g k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun j ih =>
    Nat.add ih (Nat.shiftLeft ih (Nat.shiftLeft g j))) k
/-- `2 ^ p` places of `w0` bits, one after the other, are moved to lanes; `es` is `p - 1, ..., 0` -/
noncomputable def wide (w0 p : Nat) (es : NL) : Nat → (Nat → Nat) → Nat :=
  NL.rec (motive := fun _ => Nat → (Nat → Nat) → Nat) (fun x k => k x) (fun e _ ih x k =>
    let h := Nat.shiftLeft w0 e
    let y := Nat.land x (rept (Nat.shiftLeft (low h) h) (Nat.shiftLeft w (Nat.succ e))
        (Nat.sub p (Nat.succ e)))
    ih (Nat.add (Nat.sub x y) (Nat.shiftLeft y (Nat.shiftLeft (Nat.sub w w0) e))) k) es
/-- parts of the lanes `y`: mask, shift upwards or downwards -/
noncomputable def part (u y : Nat) (l : Mv) : Nat := Mv.rec (motive := fun _ => Nat) (nat_lit 0)
  (fun m s _ ih => Nat.add ih (Nat.shiftLeft (Nat.land y (Nat.mul u m)) s)) (fun m s _ ih =>
      Nat.add ih (Nat.shiftRight (Nat.land y (Nat.mul u m)) s)) l
/-- `n` lanes from a dense number: the digits with the offset `o` (all together), the parts of the
key -/
noncomputable def dense (w0 p n : Nat) (es : NL) (vs ks : Mv) (o x : Nat) : Nat :=
    wide w0 p es x fun y =>
  let u := Nat.land (low (len n)) (U (Nat.shiftLeft (nat_lit 1) p))
  Nat.add (Nat.land (Nat.sub (Nat.add (part u y vs) (Nat.shiftLeft u V)) (Nat.mul u o))
      (Nat.mul u (low V))) (part u y ks)
/-- the blocks of a register: head and number of lanes; or two parts, the first with `m` lanes -/
inductive BT | leaf (c n : Nat) | node (m : Nat) (a b : BT)
/-- the lanes `x` cut into the blocks -/
noncomputable def BT.blk (t : BT) : Nat → Blk → Blk := BT.rec (motive := fun _ => Nat → Blk → Blk)
    (fun c n x acc => .cons c n x acc)
  (fun m _ _ iha ihb x acc => iha (Nat.land (low (len m)) x) (ihb (Nat.shiftRight x (len m)) acc)) t
end QED.FourLoop.LineTrace.PackedTest
