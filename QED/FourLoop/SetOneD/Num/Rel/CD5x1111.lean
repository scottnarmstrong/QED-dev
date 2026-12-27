/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.CertMoves

/-!
# The derivative of a label: sector and powers 5, 1111

`CD5x1111`: a polynomial times `2 s` times the derivative is a combination of the
old masters. The steps are the relations which show this.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.Rel

def CD5x1111E : List (ℕ × List (ℕ × ℕ × ℤ)) := [(27487790967, [(0, 0, 8), (1, 0, -4)]),
  (371085178743, [(0, 0, -8), (0, 1, -8), (1, 1, 2)])]

def CD5x1111Q : List (ℕ × ℕ × ℤ) := [(0, 0, 8), (0, 1, 2)]

def CD5x1111T : T := .nd 371085178728 (ndl 27487790967 (nd2 27487791223 371085178728)) (.nd
  371085178744 (nd2 371085178743 371085178744) (nd2 371085178758 371085178759))

def CD5x1111S0 : List (Stp prob) := [.mov cm0_0 [(27487790967, ⟨4, 1, 1, 4⟩)], .mov cm5_10
  [(371085178743, ⟨3, 1, 2, 38⟩)], .mov cm5_11 [(371085178743, ⟨4, 1, 1, 12⟩)], .sub cr55
  [(371085178728, 27487791223)], .sub cr56 [(371085178758, 27487791223)]]

theorem CD5x1111 : checkD 8 3 CD5x1111T sl5 371085178743 CD5x1111Q CD5x1111E (CD5x1111S0) = true
  := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Rel
