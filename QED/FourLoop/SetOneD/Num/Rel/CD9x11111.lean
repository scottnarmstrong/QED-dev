/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.CertMoves

/-!
# The derivative of a label: sector and powers 9, 11111

`CD9x11111`: a polynomial times `2 s` times the derivative is a combination of the
old masters. The steps are the relations which show this.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.Rel

def CD9x11111E : List (ℕ × List (ℕ × ℕ × ℤ)) := [(645963151223, [(0, 0, 20), (1, 0, -6)]),
  (645963155319, [(0, 0, -4)]), (645963216759, [(0, 0, -8)])]

def CD9x11111Q : List (ℕ × ℕ × ℤ) := [(0, 0, -2)]

def CD9x11111T : T := .nd 645963089783 (.nd 641668188023 (.nd 233646225527 (nd2 233646225287
  233646225527) (nd2 233646229367 641668188023)) (.nd 645946439543 (nd2 645946378103 645946439543)
  (ndl 645962106743 (nd2 645962168183 645963089783)))) (.nd 645963155318 (.nd 645963151479 (nd2
  645963151223 645963151479) (ndl 645963155063 (nd2 645963155303 645963155318))) (.nd 645963216503
  (nd2 645963155319 645963216503) (ndl 645963216743 (nd2 645963216758 645963216759))))

def CD9x11111S0 : List (Stp prob) := [.mov cm9_0 [(645963151223, ⟨3, 1, 1, 2⟩)], .mov cm9_5
  [(645963151223, ⟨3, 1, 1, 2⟩)], .mov cm9_10 [(645963151223, ⟨3, 1, 1, 2⟩)], .sym cr101
  [(645963216759, 645963151479, ⟨4, 1, 1, 4⟩)], .zer cz100 [645963089783], .zer cz104
  [645963216503, 645963155063], .sub cr106 [(645963216743, 233646225287), (645963155303,
  233646229367)], .sub cr109 [(645963216758, 233646229367), (645963155318, 233646225527)]]

theorem CD9x11111 : checkD 8 3 CD9x11111T sl9 645963151223 CD9x11111Q CD9x11111E (CD9x11111S0) =
  true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Rel
