/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.CertMoves

/-!
# The derivative of a label: sector and powers 18, 11111

`CD18x11111`: a polynomial times `2 s` times the derivative is a combination of the
old masters. The steps are the relations which show this.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.Rel

def CD18x11111E : List (ℕ × List (ℕ × ℕ × ℤ)) := [(371085178743, [(0, 0, 16), (1, 0, -8)]),
  (1264438441847, [(0, 0, -16), (0, 1, -16), (1, 1, 4)])]

def CD18x11111Q : List (ℕ × ℕ × ℤ) := [(0, 0, 8), (0, 1, 2)]

def CD18x11111T : T := .nd 1264438441847 (.nd 371085182839 (nd2 371085178743 371085182839) (ndl
  1264438438007 (nd2 1264438441832 1264438441847))) (.nd 1264438441863 (ndl 1264438441848 (nd2
  1264438441862 1264438441863)) (ndl 1264438442103 (nd2 1264438445687 1264438445943)))

def CD18x11111S0 : List (Stp prob) := [.mov cm5_0 [(371085178743, ⟨5, 1, 1, 8⟩)], .mov cm18_5
  [(1264438441847, ⟨3, 1, 2, 38⟩)], .mov cm18_7 [(1264438441847, ⟨4, 1, 1, 12⟩)], .mov cm18_10
  [(1264438441847, ⟨3, 1, 2, 38⟩)], .mov cm18_11 [(1264438441847, ⟨4, 1, 1, 12⟩)], .sub cr189
  [(1264438438007, 371085182839)], .sub cr190 [(1264438445687, 371085182839)], .sub cr191
  [(1264438441832, 371085182839)], .sub cr194 [(1264438441862, 371085182839)]]

theorem CD18x11111 : checkD 9 3 CD18x11111T sl18 1264438441847 CD18x11111Q CD18x11111E
  (CD18x11111S0) = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Rel
