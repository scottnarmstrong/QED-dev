/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.CertMoves

/-!
# The derivative of a label: sector and powers 2, 1111

`CD2x1111`: a polynomial times `2 s` times the derivative is a combination of the
old masters. The steps are the relations which show this.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.Rel

def CD2x1111E : List (ℕ × List (ℕ × ℕ × ℤ)) := []

def CD2x1111Q : List (ℕ × ℕ × ℤ) := [(0, 0, 2)]

def CD2x1111T : T := .lf 164926748535 0 0

def CD2x1111S0 : List (Stp prob) := []

theorem CD2x1111 : checkD 1 1 CD2x1111T sl2 164926748535 CD2x1111Q CD2x1111E (CD2x1111S0) = true
  := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Rel
