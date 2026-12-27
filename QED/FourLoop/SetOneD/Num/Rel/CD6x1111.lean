/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.CertMoves

/-!
# The derivative of a label: sector and powers 6, 1111

`CD6x1111`: a polynomial times `2 s` times the derivative is a combination of the
old masters. The steps are the relations which show this.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.Rel

def CD6x1111E : List (ℕ × List (ℕ × ℕ × ℤ)) := [(439804655479, [(0, 0, -16), (1, 0, 6)]),
  (439804659575, [(0, 0, 16)])]

def CD6x1111Q : List (ℕ × ℕ × ℤ) := [(0, 0, 2)]

def CD6x1111T : T := .nd 439804655479 (.nd 439536220279 (.nd 27487790983 (nd2 27487790968
  27487790983) (ndl 233646225287 (nd2 435509688439 439536220279))) (.nd 439803607159 (nd2
  439787878519 439803607159) (ndl 439804590199 (nd2 439804651639 439804655479)))) (.nd
  439804655735 (.nd 439804655495 (nd2 439804655480 439804655495) (ndl 439804655719 (nd2
  439804655734 439804655735))) (.nd 1126999488375 (ndl 439804659575 (nd2 1126999422855
  1126999488375)) (ndl 1126999488390 (nd2 1126999553895 1126999553910))))

def CD6x1111S0 : List (Stp prob) := [.mov cm6_0 [(439804655479, ⟨3, 1, 1, 6⟩)], .mov cm6_5
  [(439804655479, ⟨3, 1, 1, 6⟩)], .mov cm6_10 [(439804655479, ⟨3, 1, 1, 6⟩)], .mov cm16_8
  [(1126999488375, ⟨4, 1, 1, 4⟩)], .sym cr62 [(439804659575, 439804655495, ⟨4, 1, 1, 12⟩)], .sym
  cr63 [(439804659575, 439804655480, ⟨4, 1, 1, 12⟩)], .sub cr167 [(1126999422855, 233646225287)],
  .sub cr172 [(1126999553895, 233646225287)], .sub cr173 [(1126999553910, 439804655735),
  (1126999488390, 439804659575)], .sub cr57 [(439804651639, 27487790968)], .sub cr66
  [(439804655719, 27487790983)], .sub cr67 [(439804655734, 27487790983)]]

theorem CD6x1111 : checkD 8 3 CD6x1111T sl6 439804655479 CD6x1111Q CD6x1111E (CD6x1111S0) = true
  := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Rel
