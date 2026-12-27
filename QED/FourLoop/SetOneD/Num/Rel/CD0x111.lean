/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.CertMoves

/-!
# The derivative of a label: sector and powers 0, 111

`CD0x111`: a polynomial times `2 s` times the derivative is a combination of the
old masters. The steps are the relations which show this.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.Rel

def CD0x111E : List (ℕ × List (ℕ × ℕ × ℤ)) := []

def CD0x111Q : List (ℕ × ℕ × ℤ) := [(0, 0, 2)]

def CD0x111T : T := .lf 27487790967 0 0

def CD0x111S0 : List (Stp prob) := []

theorem CD0x111 : checkD 1 1 CD0x111T sl0 27487790967 CD0x111Q CD0x111E (CD0x111S0) = true :=
  by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Rel
