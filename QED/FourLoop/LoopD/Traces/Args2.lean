/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LinePart

/-!
# Traces of group IV(d): the vectors of the family 2

The scalar products of the vectors in the variables of the family, packed for the modulus
`2 ^ 5751 - 1`, the steps, and how the labels are read.

This file was written by a program.
-/

set_option linter.style.longLine false

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel

namespace QED.FourLoop.LoopD.Traces.Args2

/-- The function with the values `a`, `b`, `c`, `d`, `e`. -/
def selD (a b c d e : Dot) (i : Nat) : Dot := (Nat.rec (motive := fun _ => Dot) a
    (fun i _ => (Nat.rec (motive := fun _ => Dot) b
    (fun i _ => (Nat.rec (motive := fun _ => Dot) c
    (fun i _ => (Nat.rec (motive := fun _ => Dot) d
    (fun _ _ => e) i)) i)) i)) i)

/-- The generators. -/
def basis (i : Nat) : Vec := (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 1)
    (selD (.cons (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 0) .nil)
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) .nil)))
      (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) .nil))))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 4)
    (selD (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 2) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 2) (nat_lit 0) .nil))
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))))))))
      (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil)))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 16)
    (selD (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 2) (nat_lit 0) .nil)
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) .nil)))
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil))))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 64)
    (selD (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) .nil)))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))))))))
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) .nil)))
      (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 2) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))
    (fun _ _ => (.mk (nat_lit 256)
    (selD (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil)))) i)) i)) i)) i)

/-- The momenta of the closed loop. The last two are those of the first two places. -/
def lineV (i : Nat) : Vec := (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 66)
    (selD (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) .nil)))
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))))
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 102)
    (selD (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))))
      (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))))
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))))
      (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil))))))))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))))))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 96)
    (selD (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))))
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) .nil)))
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 64)
    (selD (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) .nil)))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))))))))
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) .nil)))
      (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 2) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))
    (fun i _ => (Nat.rec (motive := fun _ => Vec) (.mk (nat_lit 66)
    (selD (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) .nil)))
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))))
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)))))
    (fun _ _ => (.mk (nat_lit 102)
    (selD (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))))
      (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))))))
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))))
      (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil))))))))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))))))) i)) i)) i)) i)) i)

/-- The first momentum of the open line. -/
def k1 : Vec := (.mk (nat_lit 257)
    (selD (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil)))))

/-- The second momentum of the open line. -/
def k3 : Vec := (.mk (nat_lit 260)
    (selD (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 2) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 0) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 16) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 230) (.cons (nat_lit 0) (nat_lit 68719476736) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 1) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil))))))))))))
      (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil))))

/-- The third momentum of the open line. -/
def k5 : Vec := (.mk (nat_lit 272)
    (selD (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4503599627370496) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 1) (nat_lit 256) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 1048576) (nat_lit 1) (nat_lit 0) .nil)))
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 268435456) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 1150) (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil))))
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil)))))

/-- The external momentum. -/
def pv : Vec := (.mk (nat_lit 256)
    (selD (.cons (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 65536) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 17592186044416) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 1) (nat_lit 4096) (nat_lit 1) (nat_lit 0) (.cons (nat_lit 0) (nat_lit 16777216) (nat_lit 1) (nat_lit 0) .nil))
      (.cons (nat_lit 0) (nat_lit 281474976710656) (nat_lit 1) (nat_lit 0) .nil)
      (.cons (nat_lit 1) (nat_lit 0) (nat_lit 1) (nat_lit 0) .nil)))

/-- **The vectors are those of the family.** -/
theorem args_ok : argsOkD (2 ^ 5751 - 1) 2 false basis k1 k3 k5 lineV = true := by
  decide +kernel

/-- **The vectors with the external momentum in the third place.** -/
theorem argsP_ok : argsOkD (2 ^ 5751 - 1) 2 true basis k1 k3 pv lineV = true := by
  decide +kernel

/-- The steps. -/
def steps : Steps :=
  .site (nat_lit 1) <| .prop (nat_lit 2) <| .site (nat_lit 3) <| .prop (nat_lit 3) <| .site (nat_lit 0) <| .prop (nat_lit 0) <| .site (nat_lit 2) <| .prop (nat_lit 1) <| .done

/-- How the labels are read. -/
def rd : Read := .mk (nat_lit 28816483817191287) (nat_lit 72041036939001855) (nat_lit 8) (nat_lit 7) (nat_lit 230) (nat_lit 10) (nat_lit 7) (nat_lit 1150) (nat_lit 83)

end QED.FourLoop.LoopD.Traces.Args2

end

end
