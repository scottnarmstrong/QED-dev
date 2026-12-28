/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceShare

/-!
# The numbers of the runs for the traces of group IV(b)

Each trace is computed in some passes. A pass has its own words and its own lists of labels; the
other numbers depend only on the arrangement. They are here: the packed scalar products, the lists
of steps, and the numbers for the reading of a label. This file was written by a program. That the
numbers are right is proved in `TraceArgsOk.lean`.

* `passCheck`: the comparison of a pass with its lists of labels;
* `Run0`, `Run1`, `Run2`: the three arrangements; `RunOne`: the loop without inner photon.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel

namespace QED.FourLoop.TraceModel

/-- The start of a pass: each word gets the factor `u`. -/
def passStart (M u : Nat) (start : Col) : Quad :=
  .mk (mapC (fun x => El.rec (motive := fun _ => El) .nil (fun b p _ ih =>
    .cons b (smul (scM M) (nat_lit 0) (nat_lit 0) u (nat_lit 0) p) ih) x) start) .nil .nil .nil

/-- **The comparison of a pass with its lists**, modulo `2 ^ N - 1`, with fields of `h` bits and the
factor `3 ^ e`. The mass has the key `mk`. -/
def passCheck (N e h mk : Nat) (rd : Read) (basis : Nat → Vec) (k1 k3 pv : Vec) (lineV : Nat → Vec)
    (lineD : Nat → Nat → Dot) (kx sx : Nat → Nat) (l : Steps) (start : Col) (n : Nat)
    (t : Tabs) : Bool :=
  force (Nat.sub (Nat.shiftLeft (nat_lit 1) N) (nat_lit 1)) fun M =>
  force (Nat.mod (Nat.pow (nat_lit 3) e) M) fun u => force (Nat.pow (nat_lit 2) h) fun b =>
    checkRun M b u rd n (run (adM M) (scM M) (dmM M h) basis k1 k3 pv mk (nat_lit 0) lineV lineD
      kx sx l (passStart M u start)) t

/-- Five scalar products as a function. -/
def selD (a b c d e : Dot) (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) a (fun i _ => (Nat.rec (motive := fun _ => Dot) b (fun i _ =>
  (Nat.rec (motive := fun _ => Dot) c (fun i _ => (Nat.rec (motive := fun _ => Dot) d (fun _ _ =>
  e) i)) i)) i)) i)

/-! ### The arrangement `0` -/

namespace Run0

/-- The vectors of the generators, for contracted letters. -/
def basis (i : Nat) : Vec :=
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 1) (selD (.cons (nat_lit 0) (nat_lit 4096)
  (nat_lit 2) (nat_lit 0) .nil) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 2088) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296)
  (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0)
  .nil)))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0)
  .nil))) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ =>
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 4) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 2088) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) .nil) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) (fun i _ =>
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 16) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496)
  (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 2) (nat_lit 0) .nil)) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) (fun i _ => (Nat.rec (motive := fun _
  => Vec) (.mk (nat_lit 64) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456)
  (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0)
  (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) .nil) (.cons (nat_lit
  0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (fun _ _ => (.mk (nat_lit 256) (selD
  (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil) (.cons (nat_lit 0)
  (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0)
  (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit
  0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit
  0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil) (.cons (nat_lit 1) (nat_lit 0)
  (nat_lit 1) (nat_lit 0) .nil)))) i)) i)) i)) i)

/-- The vector of the letter `1`. -/
def k1 : Vec :=
  (.mk (nat_lit 132) (selD (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  256) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0)
  .nil))))

/-- The vector of the letter `3`. -/
def k3 : Vec :=
  (.mk (nat_lit 144) (selD (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0)
  .nil) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 1)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit
  0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 1) (nat_lit 0)
  (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit
  0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit
  256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0)
  .nil))))

/-- The vector of the letter `5`. -/
def pv : Vec :=
  (.mk (nat_lit 256) (selD (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0)
  .nil) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0)
  .nil))) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)
  (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil)))

/-- The momenta of the lines. The line `0` is not used. -/
def lineV (i : Nat) : Vec :=
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 0) (selD .nil .nil .nil .nil .nil)) (fun i _ =>
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 64) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 268435456) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0)
  (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) .nil) (.cons (nat_lit
  0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun
  _ => Vec) (.mk (nat_lit 65) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons
  (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456)
  (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 1)
  (nat_lit 0) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0)
  (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456)
  (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit
  0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))) (fun i _ =>
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 5) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 2088) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0)
  .nil)))) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit
  0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))))) (fun i _ =>
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 4) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 2088) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) .nil) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) (fun _ _ => (.mk
  (nat_lit 16) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1)
  (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 2) (nat_lit 0) .nil)) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))))) i)) i)) i)) i)) i)

/-- The scalar products of the line `1` with the vectors of the letters. -/
def lineD1 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (fun i _ => (Nat.rec
  (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 1)
  (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec
  (motive := fun _ => Dot) .nil (fun _ _ => (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit
  1) (nat_lit 0) .nil)) i)) i)) i)) i)) i)

/-- The scalar products of the line `2` with the vectors of the letters. -/
def lineD2 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 268435456) (nat_lit
  1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (fun i _
  => (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))) (fun i _ => (Nat.rec (motive := fun _
  => Dot) .nil (fun _ _ => (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) i)) i)) i)) i)) i)

/-- The scalar products of the line `3` with the vectors of the letters. -/
def lineD3 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 268435456) (nat_lit
  1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (fun i _
  => (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1)
  (nat_lit 0) .nil))))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil (fun _ _ => (.cons
  (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit
  0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) i)) i)) i)) i)) i)

/-- The scalar products of the line `4` with the vectors of the letters. -/
def lineD4 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (fun i _ => (Nat.rec
  (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 1)
  (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil)))) (fun i _ => (Nat.rec (motive := fun _ => Dot)
  .nil (fun _ _ => (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil)))) i)) i)) i)) i)) i)

/-- The scalar products of the line `5` with the vectors of the letters. -/
def lineD5 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  256) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil (fun i _
  => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232)
  (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil
  (fun _ _ => (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil)))) i)) i)) i)) i)) i)

/-- The scalar products of the lines with the vectors of the letters. -/
def lineD (i : Nat) : (Nat → Dot) :=
  (Nat.rec (motive := fun _ => (Nat → Dot)) (fun _ => .nil) (fun i _ => (Nat.rec (motive := fun _
  => (Nat → Dot)) lineD1 (fun i _ => (Nat.rec (motive := fun _ => (Nat → Dot)) lineD2 (fun i _ =>
  (Nat.rec (motive := fun _ => (Nat → Dot)) lineD3 (fun i _ => (Nat.rec (motive := fun _ => (Nat →
  Dot)) lineD4 (fun _ _ => lineD5) i)) i)) i)) i)) i)

/-- The keys of the factors of the lines. -/
def kx (i : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) (nat_lit 4096) (fun i _ => (Nat.rec (motive := fun _ => Nat)
  (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 268435456) (fun i _ =>
  (Nat.rec (motive := fun _ => Nat) (nat_lit 4294967296) (fun i _ => (Nat.rec (motive := fun _ =>
  Nat) (nat_lit 0) (fun _ _ => (nat_lit 1099511627776)) i)) i)) i)) i)) i)

/-- The shifts of the factors of the lines. -/
def sx (i : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat)
  (nat_lit 232) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec
  (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 2088)
  (fun _ _ => (nat_lit 0)) i)) i)) i)) i)) i)

/-- The numbers in the reading of a label. -/
def rd : Read :=
  .mk (nat_lit 28824833348826999) (nat_lit 72056562994118655) (nat_lit 6) (nat_lit 10) (nat_lit
  232) (nat_lit 9) (nat_lit 8) (nat_lit 2088) (nat_lit 84)

/-- The smallest digits of a label. -/
def lo : Nat :=
  (nat_lit 206191984640)

/-- The largest digits of a label. -/
def up : Nat :=
  (nat_lit 28825383272413047)

/-- The steps for an inner photon around an outer photon. -/
def stepsV : Steps :=
  (.line (nat_lit 4) (.site (nat_lit 1) (.line (nat_lit 5) (.site (nat_lit 2) (.flip (.line
  (nat_lit 1) (.photon (.line (nat_lit 2) (.site (nat_lit 0) (.line (nat_lit 3) (.square (nat_lit
  1) .done)))))))))))

/-- The steps for an inner photon around no outer photon. -/
def stepsS : Steps :=
  (.line (nat_lit 1) (.site (nat_lit 0) (.line (nat_lit 4) (.site (nat_lit 1) (.line (nat_lit 5)
  (.site (nat_lit 2) (.flip (.line (nat_lit 1) (.photon (.line (nat_lit 2) (.square (nat_lit 3)
  .done)))))))))))

/-- The comparison of a pass with its lists `t`, for an inner photon around an outer photon. -/
def checkV (start : Col) (n : Nat) (t : Tabs) : Bool :=
  passCheck (nat_lit 12529) (nat_lit 8352) (nat_lit 58) (nat_lit 0) rd basis k1 k3 pv lineV
    lineD kx sx stepsV start n t

/-- The comparison of a pass with its lists `t`, for an inner photon around no outer photon. -/
def checkS (start : Col) (n : Nat) (t : Tabs) : Bool :=
  passCheck (nat_lit 12529) (nat_lit 8352) (nat_lit 58) (nat_lit 0) rd basis k1 k3 pv lineV
    lineD kx sx stepsS start n t

end Run0

/-! ### The arrangement `1` -/

namespace Run1

/-- The vectors of the generators, for contracted letters. -/
def basis (i : Nat) : Vec :=
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 1) (selD (.cons (nat_lit 0) (nat_lit 4096)
  (nat_lit 2) (nat_lit 0) .nil) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1)
  (nat_lit 1392) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496)
  (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1392) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296)
  (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit
  0) .nil))) (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 4) (selD (.cons (nat_lit
  1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons
  (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776)
  (nat_lit 2) (nat_lit 0) .nil)) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) (fun i _ => (Nat.rec (motive := fun _
  => Vec) (.mk (nat_lit 16) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1392) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0)
  .nil)))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) .nil) (.cons (nat_lit
  0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _
  => Vec) (.mk (nat_lit 64) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1392) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296)
  (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) .nil) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil))))) (fun _ _ => (.mk (nat_lit 256) (selD (.cons (nat_lit 1) (nat_lit
  17592186044416) (nat_lit 1) (nat_lit 0) .nil) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit
  281474976710656) (nat_lit 1) (nat_lit 0) .nil) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 0) .nil)))) i)) i)) i)) i)

/-- The vector of the letter `1`. -/
def k1 : Vec :=
  (.mk (nat_lit 96) (selD (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0)
  .nil) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  256) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0)
  .nil))))

/-- The vector of the letter `3`. -/
def k3 : Vec :=
  (.mk (nat_lit 36) (selD (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1392) (.cons (nat_lit
  1) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit
  1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit
  0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))) (.cons (nat_lit 1) (nat_lit 0)
  (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit
  0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit
  0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776)
  (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) .nil))))

/-- The vector of the letter `5`. -/
def pv : Vec :=
  (.mk (nat_lit 256) (selD (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0)
  .nil) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)
  (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0)
  .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil)))

/-- The momenta of the lines. The line `0` is not used. -/
def lineV (i : Nat) : Vec :=
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 0) (selD .nil .nil .nil .nil .nil)) (fun i _ =>
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 64) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 1392) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) .nil) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil))))) (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 65) (selD
  (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1392) (.cons (nat_lit 0) (nat_lit 4096)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil)))
  (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0)
  .nil)))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit
  0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil)))))) (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 5) (selD
  (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1099511627776) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil)))) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffe)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))))) (.cons (nat_lit 0)
  (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit
  0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))))) (fun i _ => (Nat.rec (motive := fun
  _ => Vec) (.mk (nat_lit 4) (selD (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 2) (nat_lit 0) .nil)) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) (fun _ _ => (.mk (nat_lit 16) (selD
  (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1392) (.cons (nat_lit 1) (nat_lit 4096)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0)
  (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) .nil) (.cons (nat_lit
  0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))) i)) i)) i)) i)) i)

/-- The scalar products of the line `1` with the vectors of the letters. -/
def lineD1 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (fun i _ => (Nat.rec
  (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 1)
  (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil)))) (fun i _ => (Nat.rec (motive := fun _ => Dot)
  .nil (fun _ _ => (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil)))) i)) i)) i)) i)) i)

/-- The scalar products of the line `2` with the vectors of the letters. -/
def lineD2 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  4503599627370496) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _ => Dot)
  .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))) (fun i _ => (Nat.rec (motive := fun _ =>
  Dot) .nil (fun _ _ => (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) i))
  i)) i)) i)) i)

/-- The scalar products of the line `3` with the vectors of the letters. -/
def lineD3 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit
  0) .nil)))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive :=
  fun _ => Dot) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  4294967296) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit
  0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))) (fun i _ =>
  (Nat.rec (motive := fun _ => Dot) .nil (fun _ _ => (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656)
  (nat_lit 1) (nat_lit 0) .nil))))) i)) i)) i)) i)) i)

/-- The scalar products of the line `4` with the vectors of the letters. -/
def lineD4 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  256) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil (fun i _
  => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232)
  (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil
  (fun _ _ => (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil)))) i)) i)) i)) i)) i)

/-- The scalar products of the line `5` with the vectors of the letters. -/
def lineD5 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (fun i _ => (Nat.rec
  (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 1)
  (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec
  (motive := fun _ => Dot) .nil (fun _ _ => (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit
  1) (nat_lit 0) .nil)) i)) i)) i)) i)) i)

/-- The scalar products of the lines with the vectors of the letters. -/
def lineD (i : Nat) : (Nat → Dot) :=
  (Nat.rec (motive := fun _ => (Nat → Dot)) (fun _ => .nil) (fun i _ => (Nat.rec (motive := fun _
  => (Nat → Dot)) lineD1 (fun i _ => (Nat.rec (motive := fun _ => (Nat → Dot)) lineD2 (fun i _ =>
  (Nat.rec (motive := fun _ => (Nat → Dot)) lineD3 (fun i _ => (Nat.rec (motive := fun _ => (Nat →
  Dot)) lineD4 (fun _ _ => lineD5) i)) i)) i)) i)) i)

/-- The keys of the factors of the lines. -/
def kx (i : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) (nat_lit 4096) (fun i _ => (Nat.rec (motive := fun _ => Nat)
  (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 4294967296) (fun i _ =>
  (Nat.rec (motive := fun _ => Nat) (nat_lit 68719476736) (fun i _ => (Nat.rec (motive := fun _ =>
  Nat) (nat_lit 1099511627776) (fun _ _ => (nat_lit 0)) i)) i)) i)) i)) i)

/-- The shifts of the factors of the lines. -/
def sx (i : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat)
  (nat_lit 1392) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec
  (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 0)
  (fun _ _ => (nat_lit 232)) i)) i)) i)) i)) i)

/-- The numbers in the reading of a label. -/
def rd : Read :=
  .mk (nat_lit 28825380957157239) (nat_lit 72057589759737855) (nat_lit 6) (nat_lit 8) (nat_lit 232)
  (nat_lit 7) (nat_lit 10) (nat_lit 1392) (nat_lit 84)

/-- The smallest digits of a label. -/
def lo : Nat :=
  (nat_lit 587202560)

/-- The largest digits of a label. -/
def up : Nat :=
  (nat_lit 28825383775729527)

/-- The steps for an inner photon around an outer photon. -/
def stepsV : Steps :=
  (.line (nat_lit 4) (.site (nat_lit 2) (.line (nat_lit 5) (.site (nat_lit 0) (.flip (.line
  (nat_lit 1) (.photon (.line (nat_lit 2) (.site (nat_lit 1) (.line (nat_lit 3) (.square (nat_lit
  1) .done)))))))))))

/-- The steps for an inner photon around no outer photon. -/
def stepsS : Steps :=
  (.line (nat_lit 1) (.site (nat_lit 1) (.line (nat_lit 4) (.site (nat_lit 2) (.line (nat_lit 5)
  (.site (nat_lit 0) (.flip (.line (nat_lit 1) (.photon (.line (nat_lit 2) (.square (nat_lit 3)
  .done)))))))))))

/-- The comparison of a pass with its lists `t`, for an inner photon around an outer photon. -/
def checkV (start : Col) (n : Nat) (t : Tabs) : Bool :=
  passCheck (nat_lit 12529) (nat_lit 8352) (nat_lit 58) (nat_lit 0) rd basis k1 k3 pv lineV
    lineD kx sx stepsV start n t

/-- The comparison of a pass with its lists `t`, for an inner photon around no outer photon. -/
def checkS (start : Col) (n : Nat) (t : Tabs) : Bool :=
  passCheck (nat_lit 12529) (nat_lit 8352) (nat_lit 58) (nat_lit 0) rd basis k1 k3 pv lineV
    lineD kx sx stepsS start n t

end Run1

/-! ### The arrangement `2` -/

namespace Run2

/-- The vectors of the generators, for contracted letters. -/
def basis (i : Nat) : Vec :=
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 1) (selD (.cons (nat_lit 0) (nat_lit 4096)
  (nat_lit 2) (nat_lit 0) .nil) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0)
  .nil)))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0)
  .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1392) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0)
  .nil))) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ =>
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 4) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496)
  (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 1099511627776) (nat_lit 2) (nat_lit 0) .nil)) (.cons (nat_lit 0) (nat_lit 0)
  (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons
  (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776)
  (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) (fun i _ => (Nat.rec (motive := fun _
  => Vec) (.mk (nat_lit 16) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456)
  (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) .nil) (.cons (nat_lit
  0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _
  => Vec) (.mk (nat_lit 64) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1392) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296)
  (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) .nil) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil))))) (fun _ _ => (.mk (nat_lit 256) (selD (.cons (nat_lit 1) (nat_lit
  17592186044416) (nat_lit 1) (nat_lit 0) .nil) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit
  281474976710656) (nat_lit 1) (nat_lit 0) .nil) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 0) .nil)))) i)) i)) i)) i)

/-- The vector of the letter `1`. -/
def k1 : Vec :=
  (.mk (nat_lit 36) (selD (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0)
  .nil) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 256)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0)
  .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 256)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0)
  .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 1)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit
  0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0) (nat_lit 256)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) .nil))))

/-- The vector of the letter `3`. -/
def k3 : Vec :=
  (.mk (nat_lit 96) (selD (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  256) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0)
  .nil))))

/-- The vector of the letter `5`. -/
def pv : Vec :=
  (.mk (nat_lit 256) (selD (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0)
  .nil) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)
  (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0)
  .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil)))

/-- The momenta of the lines. The line `0` is not used. -/
def lineV (i : Nat) : Vec :=
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 0) (selD .nil .nil .nil .nil .nil)) (fun i _ =>
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 64) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 1392) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) .nil) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil))))) (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 65) (selD
  (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1392) (.cons (nat_lit 0) (nat_lit 4096)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil)))
  (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0)
  .nil)))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit
  0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil)))))) (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 17) (selD
  (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 4096)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) .nil)))
  (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit
  1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit
  1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))))
  (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 1)
  (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656)
  (nat_lit 1) (nat_lit 0) .nil)))) (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 16)
  (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 4096)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) .nil)))
  (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) .nil) (.cons (nat_lit
  0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (fun _ _ => (.mk (nat_lit 4) (selD
  (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 4096)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 1)
  (nat_lit 0) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 2)
  (nat_lit 0) .nil)) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))))) i)) i)) i)) i)) i)

/-- The scalar products of the line `1` with the vectors of the letters. -/
def lineD1 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil)))) (fun i _ => (Nat.rec (motive := fun _ => Dot)
  .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (fun i _ => (Nat.rec
  (motive := fun _ => Dot) .nil (fun _ _ => (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  281474976710656) (nat_lit 1) (nat_lit 0) .nil)))) i)) i)) i)) i)) i)

/-- The scalar products of the line `2` with the vectors of the letters. -/
def lineD2 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1)
  (nat_lit 0) .nil))))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec
  (motive := fun _ => Dot) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit
  1) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit
  1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil (fun _ _ => (.cons
  (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit
  0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) i)) i)) i)) i)) i)

/-- The scalar products of the line `3` with the vectors of the letters. -/
def lineD3 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))) (fun i _ => (Nat.rec (motive := fun _
  => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 1) (nat_lit 1)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive :=
  fun _ => Dot) .nil (fun _ _ => (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit
  0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) i)) i)) i)) i))
  i)

/-- The scalar products of the line `4` with the vectors of the letters. -/
def lineD4 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (fun i _
  => (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (fun i _ => (Nat.rec
  (motive := fun _ => Dot) .nil (fun _ _ => (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit
  1) (nat_lit 0) .nil)) i)) i)) i)) i)) i)

/-- The scalar products of the line `5` with the vectors of the letters. -/
def lineD5 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 232) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (fun i _
  => (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  256) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil (fun _ _
  => (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0)
  .nil)))) i)) i)) i)) i)) i)

/-- The scalar products of the lines with the vectors of the letters. -/
def lineD (i : Nat) : (Nat → Dot) :=
  (Nat.rec (motive := fun _ => (Nat → Dot)) (fun _ => .nil) (fun i _ => (Nat.rec (motive := fun _
  => (Nat → Dot)) lineD1 (fun i _ => (Nat.rec (motive := fun _ => (Nat → Dot)) lineD2 (fun i _ =>
  (Nat.rec (motive := fun _ => (Nat → Dot)) lineD3 (fun i _ => (Nat.rec (motive := fun _ => (Nat →
  Dot)) lineD4 (fun _ _ => lineD5) i)) i)) i)) i)) i)

/-- The keys of the factors of the lines. -/
def kx (i : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) (nat_lit 4096) (fun i _ => (Nat.rec (motive := fun _ => Nat)
  (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 4294967296) (fun i _ =>
  (Nat.rec (motive := fun _ => Nat) (nat_lit 268435456) (fun i _ => (Nat.rec (motive := fun _ =>
  Nat) (nat_lit 0) (fun _ _ => (nat_lit 1099511627776)) i)) i)) i)) i)) i)

/-- The shifts of the factors of the lines. -/
def sx (i : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat)
  (nat_lit 1392) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec
  (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 232)
  (fun _ _ => (nat_lit 0)) i)) i)) i)) i)) i)

/-- The numbers in the reading of a label. -/
def rd : Read :=
  .mk (nat_lit 28824833348826999) (nat_lit 72056562994118655) (nat_lit 6) (nat_lit 8) (nat_lit 232)
  (nat_lit 9) (nat_lit 10) (nat_lit 1392) (nat_lit 84)

/-- The smallest digits of a label. -/
def lo : Nat :=
  (nat_lit 137489285120)

/-- The largest digits of a label. -/
def up : Nat :=
  (nat_lit 28825520677812087)

/-- The steps for an inner photon around an outer photon. -/
def stepsV : Steps :=
  (.line (nat_lit 4) (.site (nat_lit 0) (.line (nat_lit 5) (.site (nat_lit 1) (.flip (.line
  (nat_lit 1) (.photon (.line (nat_lit 2) (.site (nat_lit 2) (.line (nat_lit 3) (.square (nat_lit
  1) .done)))))))))))

/-- The steps for an inner photon around no outer photon. -/
def stepsS : Steps :=
  (.line (nat_lit 1) (.site (nat_lit 2) (.line (nat_lit 4) (.site (nat_lit 0) (.line (nat_lit 5)
  (.site (nat_lit 1) (.flip (.line (nat_lit 1) (.photon (.line (nat_lit 2) (.square (nat_lit 3)
  .done)))))))))))

/-- The comparison of a pass with its lists `t`, for an inner photon around an outer photon. -/
def checkV (start : Col) (n : Nat) (t : Tabs) : Bool :=
  passCheck (nat_lit 12529) (nat_lit 8352) (nat_lit 58) (nat_lit 0) rd basis k1 k3 pv lineV
    lineD kx sx stepsV start n t

/-- The comparison of a pass with its lists `t`, for an inner photon around no outer photon. -/
def checkS (start : Col) (n : Nat) (t : Tabs) : Bool :=
  passCheck (nat_lit 12529) (nat_lit 8352) (nat_lit 58) (nat_lit 0) rd basis k1 k3 pv lineV
    lineD kx sx stepsS start n t

end Run2

/-! ### The loop without inner photon -/

namespace RunOne

/-- The vectors of the generators, for contracted letters. -/
def basis (i : Nat) : Vec :=
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 1) (selD (.cons (nat_lit 0) (nat_lit 4096)
  (nat_lit 2) (nat_lit 0) .nil) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1400) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296)
  (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0)
  .nil)))) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0)
  .nil))) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ =>
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 4) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 1400) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 2)
  (nat_lit 1400) (.cons (nat_lit 1) (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil))
  (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1400) (.cons (nat_lit 1) (nat_lit 16)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 1) (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  2305843009213693952) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) (fun i _ => (Nat.rec (motive := fun _
  => Vec) (.mk (nat_lit 16) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons
  (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0)
  .nil)))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1400) (.cons (nat_lit 1) (nat_lit
  16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 1) (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit
  0) (nat_lit 1099511627776) (nat_lit 2) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1)
  (nat_lit 200) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 2305843009213693952)
  (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) (fun i _ => (Nat.rec (motive := fun _ => Vec)
  (.mk (nat_lit 64) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons (nat_lit
  1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  2305843009213693952) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1)
  (nat_lit 200) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 2305843009213693952)
  (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 2) (nat_lit 200) (.cons
  (nat_lit 1) (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (fun _ _ => (.mk (nat_lit 256) (selD
  (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil) (.cons (nat_lit 0)
  (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0)
  (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit
  0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit
  0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil) (.cons (nat_lit 1) (nat_lit 0)
  (nat_lit 1) (nat_lit 0) .nil)))) i)) i)) i)) i)

/-- The vector of the letter `1`. -/
def k1 : Vec :=
  (.mk (nat_lit 132) (selD (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffff)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  256) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0)
  .nil))))

/-- The vector of the letter `3`. -/
def k3 : Vec :=
  (.mk (nat_lit 144) (selD (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0)
  .nil) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons (nat_lit 0) (nat_lit 1)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit
  0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 1) (nat_lit 0)
  (nat_lit 1) (nat_lit 200) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 1) (nat_lit
  0) (nat_lit 1) (nat_lit 200) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit
  256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit 0)
  .nil))))

/-- The vector of the letter `5`. -/
def pv : Vec :=
  (.mk (nat_lit 256) (selD (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0)
  .nil) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0)
  .nil))) (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)
  (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil)))

/-- The momenta of the lines. The line `0` is not used. -/
def lineV (i : Nat) : Vec :=
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 0) (selD .nil .nil .nil .nil .nil)) (fun i _ =>
  (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 64) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit
  1) (nat_lit 200) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 268435456) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  2305843009213693952) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1)
  (nat_lit 200) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 2305843009213693952)
  (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 2) (nat_lit 200) (.cons
  (nat_lit 1) (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _
  => Vec) (.mk (nat_lit 65) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons
  (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456)
  (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons
  (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil))))) (.cons (nat_lit 1) (nat_lit 256)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit
  0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 1) (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)))))) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 1) (nat_lit
  17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil)))) (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 5) (selD (.cons
  (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1400) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1400) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0) (nat_lit 0)
  (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  4503599627370496) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 2305843009213693952)
  (nat_lit 1) (nat_lit 0) .nil))))))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1400)
  (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4096) (nat_lit
  1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil))))) (.cons (nat_lit 0) (nat_lit 1)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  281474976710656) (nat_lit 1) (nat_lit 0) .nil)))))) (fun i _ => (Nat.rec (motive := fun _ => Vec)
  (.mk (nat_lit 4) (selD (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1400) (.cons (nat_lit
  1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1)
  (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 2) (nat_lit 1400) (.cons (nat_lit 1)
  (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)) (.cons (nat_lit 0) (nat_lit 0)
  (nat_lit 1) (nat_lit 1400) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0) (nat_lit 0) (nat_lit
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  2305843009213693952) (nat_lit 1) (nat_lit 0) .nil))) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) (fun _ _ => (.mk (nat_lit 16) (selD
  (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons (nat_lit 1) (nat_lit 4096)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0)
  (nat_lit 0) (nat_lit 1) (nat_lit 1400) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0) (nat_lit 1099511627776)
  (nat_lit 2) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0)
  .nil)) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons (nat_lit 1) (nat_lit 256)
  (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons
  (nat_lit 1) (nat_lit 2305843009213693952) (nat_lit 1) (nat_lit 0) .nil)))) (.cons (nat_lit 0)
  (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1048576) (nat_lit 1) (nat_lit
  0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))))) i)) i)) i))
  i)) i)

/-- The scalar products of the line `1` with the vectors of the letters. -/
def lineD1 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (fun i _ => (Nat.rec
  (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 1)
  (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec
  (motive := fun _ => Dot) .nil (fun _ _ => (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit
  1) (nat_lit 0) .nil)) i)) i)) i)) i)) i)

/-- The scalar products of the line `2` with the vectors of the letters. -/
def lineD2 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 268435456) (nat_lit
  1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (fun i _
  => (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0)
  (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))) (fun i _ => (Nat.rec (motive := fun _
  => Dot) .nil (fun _ _ => (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))) i)) i)) i)) i)) i)

/-- The scalar products of the line `3` with the vectors of the letters. -/
def lineD3 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 268435456) (nat_lit
  1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4294967296) (nat_lit 1) (nat_lit 0) .nil))) (fun i _
  => (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1)
  (nat_lit 0) .nil))))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil (fun _ _ => (.cons
  (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit
  0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))) i)) i)) i)) i)) i)

/-- The scalar products of the line `4` with the vectors of the letters. -/
def lineD4 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) .nil)) (fun i _ => (Nat.rec
  (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 1)
  (nat_lit 0) (nat_lit 1) (nat_lit 200) (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0)
  (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil)))) (fun i _ => (Nat.rec (motive := fun _ => Dot)
  .nil (fun _ _ => (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1)
  (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil)))) i)) i)) i)) i)) i)

/-- The scalar products of the line `5` with the vectors of the letters. -/
def lineD5 (i : Nat) : Dot :=
  (Nat.rec (motive := fun _ => Dot) .nil (fun i _ => (Nat.rec (motive := fun _ => Dot) (.cons
  (nat_lit 0) (nat_lit 0) (nat_lit
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000)
  (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  256) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil (fun i _
  => (Nat.rec (motive := fun _ => Dot) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 200)
  (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit
  1099511627776) (nat_lit 1) (nat_lit 0) .nil))) (fun i _ => (Nat.rec (motive := fun _ => Dot) .nil
  (fun _ _ => (.cons (nat_lit 0) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit
  1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1)
  (nat_lit 0) .nil)))) i)) i)) i)) i)) i)

/-- The scalar products of the lines with the vectors of the letters. -/
def lineD (i : Nat) : (Nat → Dot) :=
  (Nat.rec (motive := fun _ => (Nat → Dot)) (fun _ => .nil) (fun i _ => (Nat.rec (motive := fun _
  => (Nat → Dot)) lineD1 (fun i _ => (Nat.rec (motive := fun _ => (Nat → Dot)) lineD2 (fun i _ =>
  (Nat.rec (motive := fun _ => (Nat → Dot)) lineD3 (fun i _ => (Nat.rec (motive := fun _ => (Nat →
  Dot)) lineD4 (fun _ _ => lineD5) i)) i)) i)) i)) i)

/-- The keys of the factors of the lines. -/
def kx (i : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) (nat_lit 1099511627776) (fun i _ => (Nat.rec (motive := fun _
  => Nat) (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 268435456) (fun i _ =>
  (Nat.rec (motive := fun _ => Nat) (nat_lit 4294967296) (fun i _ => (Nat.rec (motive := fun _ =>
  Nat) (nat_lit 0) (fun _ _ => (nat_lit 1099511627776)) i)) i)) i)) i)) i)

/-- The shifts of the factors of the lines. -/
def sx (i : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat)
  (nat_lit 200) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec
  (motive := fun _ => Nat) (nat_lit 0) (fun i _ => (Nat.rec (motive := fun _ => Nat) (nat_lit 1400)
  (fun _ _ => (nat_lit 0)) i)) i)) i)) i)) i)

/-- The numbers in the reading of a label. -/
def rd : Read :=
  .mk (nat_lit 17322647393861592951) (nat_lit 17365879132096823295) (nat_lit 6) (nat_lit 8)
  (nat_lit 200) (nat_lit 9) (nat_lit 8) (nat_lit 1400) (nat_lit 79)

/-- The smallest digits of a label. -/
def lo : Nat :=
  (nat_lit 165389795328)

/-- The largest digits of a label. -/
def up : Nat :=
  (nat_lit 17322647943751624567)

/-- The steps for the loop without inner photon. -/
def stepsO : Steps :=
  (.line (nat_lit 1) (.site (nat_lit 0) (.line (nat_lit 4) (.site (nat_lit 1) (.line (nat_lit 5)
  (.site (nat_lit 2) .done))))))

/-- The comparison of the loop without inner photon with the lists `t`. -/
def check (start : Col) (n : Nat) (t : Tabs) : Bool :=
  passCheck (nat_lit 9801) (nat_lit 6534) (nat_lit 50) (nat_lit 1152921504606846976) rd basis k1 k3 pv lineV
    lineD kx sx stepsO start n t

end RunOne

end QED.FourLoop.TraceModel

end

end
