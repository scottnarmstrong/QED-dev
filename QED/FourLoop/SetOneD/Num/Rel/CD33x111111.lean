/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.CertMoves

/-!
# The derivative of a label: sector and powers 33, 111111

`CD33x111111`: a polynomial times `2 s` times the derivative is a combination of the
old masters. The steps are the relations which show this.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.Rel

def CD33x111111E : List (ℕ × List (ℕ × ℕ × ℤ)) := [(1264438441847, [(0, 0, 24), (1, 0, -12)]),
  (2295231641463, [(0, 0, -24), (0, 1, -24), (1, 1, 6)])]

def CD33x111111Q : List (ℕ × ℕ × ℤ) := [(0, 0, 8), (0, 1, 2)]

def CD33x111111T : T := .nd 2295231641464 (.nd 2295230658423 (ndl 1264438441847 (nd2 1264438507383
  2295230658423)) (.nd 2295231641448 (nd2 2295231637623 2295231641448) (nd2 2295231641463
  2295231641464))) (.nd 2295231645303 (.nd 2295231641479 (nd2 2295231641478 2295231641479) (nd2
  2295231641719 2295231645303)) (.nd 2295231706999 (nd2 2295231645559 2295231706999) (nd2
  2295232624503 2295232690039)))

def CD33x111111S0 : List (Stp prob) := [.mov cm18_0 [(1264438441847, ⟨5, 1, 1, 4⟩)], .mov cm33_0
  [(2295231641463, ⟨3, 1, 2, 38⟩)], .mov cm33_3 [(2295231641463, ⟨4, 1, 1, 12⟩)], .mov cm33_5
  [(2295231641463, ⟨3, 1, 2, 38⟩)], .mov cm33_7 [(2295231641463, ⟨4, 1, 1, 12⟩)], .mov cm33_10
  [(2295231641463, ⟨3, 1, 2, 38⟩)], .mov cm33_11 [(2295231641463, ⟨4, 1, 1, 12⟩)], .sub cr371
  [(2295230658423, 1264438507383)], .sub cr373 [(2295232624503, 1264438507383)], .sub cr374
  [(2295231637623, 1264438507383)], .sub cr375 [(2295231645303, 1264438507383)], .sub cr376
  [(2295231641448, 1264438507383)], .sub cr377 [(2295231641478, 1264438507383)]]

theorem CD33x111111 : checkD 9 3 CD33x111111T sl33 2295231641463 CD33x111111Q CD33x111111E
  (CD33x111111S0) = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Rel
