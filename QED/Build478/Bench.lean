/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Records

/-! # Timing separate parts of the residue test on signed rectangles -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open QED.Algebra.RatCert.Replay

noncomputable section

def digits (b z h n : Nat) : DigitBlock :=
  ⟨b, z, Nat.add (Nat.succ (Nat.log2 z)) (Nat.succ (Nat.log2 h)), Nat.succ (Nat.log2 h), n⟩

def num (b z h n : Nat) : Num := .box (digits b z h n) 0 h

def residue (g : Grid) (x : Num) : Nat := (x.read g).x

def raw (c : DigitClass) (mask b z h n : Nat) : Nat :=
  Nat.land mask (Nat.sub
    (Nat.add (Nat.succ mask) (cutDigits c (digits b z h n) 0 h)) (blockBias c b z h))

def test (v : Bool) := v = true

theorem valid : test true := rfl

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
