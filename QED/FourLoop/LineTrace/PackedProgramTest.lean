/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedTest

/-! # The conditions on a program, as a test for the kernel

`okP l` runs once over the instructions of the program; it does not look at the hints, so it never
touches a long number. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedTest
/-- the generators are below 5, and none is there twice -/
noncomputable def okV (v : NL) : Bool := NL.rec (motive := fun _ => Bool) true (fun e tl ih =>
  cif (Nat.ble (Nat.succ e) (nat_lit 5)) (cif (mem tl e) false ih) false) v
/-- digits of generators, 1 to 5, or of indices, 8 to 13 -/
noncomputable def okT (ts : NL) : Bool := NL.rec (motive := fun _ => Bool) true (fun t _ ih =>
  cif (Nat.ble (nat_lit 1) t) (cif (cif (Nat.ble t (nat_lit 5)) true
      (cif (Nat.ble (nat_lit 8) t) (Nat.ble t (nat_lit 13)) false)) ih false) false) ts
noncomputable def okI (i : Ins) : Bool :=
  Ins.rec (motive := fun _ => Bool) true (fun v _ => okV v) (fun q _ => Nat.ble q (nat_lit 5))
      (fun q ts _ => cif (Nat.ble q (nat_lit 5)) (okT ts) false)
    (fun mask _ _ _ => Nat.beq (Nat.shiftRight mask (nat_lit 35)) (nat_lit 0)) i
noncomputable def okS (s : Sum) : Bool := Sum.rec (motive := fun _ => Bool) true
    (fun _ _ i _ _ ih => cif (okI i) ih false) s
/-- **the instructions of the program are in order** -/
noncomputable def okP (l : Prog) : Bool := Prog.rec (motive := fun _ => Bool) true
    (fun _ _ _ _ s _ _ ih => cif (okS s) ih false) l
end QED.FourLoop.LineTrace.PackedTest
