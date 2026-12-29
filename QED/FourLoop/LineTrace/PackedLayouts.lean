/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedProgramTest

/-! # Programs with changes of the layout

A program is a list of steps of `PackedTest` and of changes of the layout (`relay`): fields of the
full key move to other places, fields that move to the same place are added. The values of the
records do not change.

The masks are tested: a mask above the key would read the value of the next lane, and a field that
moves down with a bit below its shift would write into the value of its own lane. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedTest
/-- fields of the key: mask, shift upwards or downwards -/
inductive Mv | nil | up (m s : Nat) (tl : Mv) | dn (m s : Nat) (tl : Mv)
/-- the largest new key; it has to be below the guard bit -/
noncomputable def Mv.top (l : Mv) : Nat := Mv.rec (motive := fun _ => Nat) (nat_lit 0)
  (fun m s _ ih => Nat.add ih (Nat.shiftLeft m s)) (fun m s _ ih => Nat.add ih (Nat.shiftRight m s))
      l
/-- the masks are inside the key, and a field that moves down has no bit below its shift -/
noncomputable def Mv.safe (l : Mv) : Bool := Mv.rec (motive := fun _ => Bool) true
  (fun m _ _ ih => cif (Nat.beq (Nat.shiftRight m K) (nat_lit 0)) ih false)
  (fun m s _ ih => cif (Nat.beq (Nat.shiftRight m K) (nat_lit 0))
      (cif (Nat.beq (Nat.shiftLeft (Nat.shiftRight m s) s) m) ih false) false) l
/-- the fields of the lanes `y` at their new places, added to `z`; `u` is 1 in each lane -/
noncomputable def moved (u y : Nat) (l : Mv) (z : Nat) (k : Nat → Bool) : Bool :=
  Mv.rec (motive := fun _ => Nat → Bool) (fun z => k z)
    (fun m s _ ih z => ih (Nat.add z (Nat.shiftLeft (Nat.land y (Nat.mul u (Nat.shiftLeft m V)))
        s)))
    (fun m s _ ih z => ih (Nat.add z (Nat.shiftRight (Nat.land y (Nat.mul u (Nat.shiftLeft m V)))
        s))) l z
/-- the register in the new layout, with the head 0 -/
noncomputable def relay (N : Nat) (l : Mv) (t : Blk) (k : KB) : Bool :=
  cif l.safe (cif (Nat.beq (Nat.shiftRight l.top (Nat.sub K (nat_lit 1))) (nat_lit 0))
    (Blk.rec (motive := fun _ => Blk → KB → Bool) (fun acc k => k acc) (fun c n x _ ih acc k =>
      cif (Nat.ble n N) (cif (Nat.beq (Nat.shiftRight c (nat_lit 35)) (nat_lit 0))
        (let u := Nat.land (low (len n)) (U N)
         go (moved u (Nat.add x (Nat.mul u (Nat.shiftLeft c (Nat.add E V)))) l
             (Nat.land x (Nat.mul u (low V))) fun z => ih (.cons (nat_lit 0) n z acc) k)) false)
             false)
      t .nil k) false) false
/-- programs: a register in a new layout, or a step with its claims -/
inductive LP | nil | rel (i : Nat) (l : Mv) (tl : LP) | st (g b D R : Nat) (s : Sum) (h : Hint)
    (tl : LP)
noncomputable def runL (N : Nat) (l : LP) : Env → (Env → Bool) → Bool :=
  LP.rec (motive := fun _ => Env → (Env → Bool) → Bool) (fun r k => k r)
    (fun i l _ ih e k => e.get i fun b D t => go (relay N l t fun t => ih (.cons b D t e) k))
    (fun g b D R s h _ ih e k => go (step N g b D R s h e fun t => ih (.cons b D t e) k)) l
/-- the run ends with these registers -/
noncomputable def testT (N : Nat) (l : LP) (e : Env) (z : End) : Bool :=
    cif (small N e) (runL N l e fun r =>
  End.rec (motive := fun _ => Bool) (fun i b D t => ends r i b D t) (fun i b D t _ ih =>
      cif (ends r i b D t) ih false) z) false
/-- **the instructions of the program are in order**; the masks of the changes of the layout are
tested in `relay` -/
noncomputable def okL (l : LP) : Bool := LP.rec (motive := fun _ => Bool) true (fun _ _ _ ih => ih)
  (fun _ _ _ _ s _ _ ih => cif (okS s) ih false) l
end QED.FourLoop.LineTrace.PackedTest
