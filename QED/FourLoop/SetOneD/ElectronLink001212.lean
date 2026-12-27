/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronLinkProof
public import QED.FourLoop.SetOneD.ElectronTable001212

/-!
# Term 0 of the table `001212` is the word
-/

@[expose] public section

open QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron.W001212

/-- The word, without its first external vertex. -/
def word : List (Letter 2) := [.leg, .light 0, .light 1, .light 0, .light 1]

/-- The atoms of the covariances, the means, `y` and the rate of the word. -/
def link : LinkData where
  cov := [[(1, 12), (1, 12), (1, 9), (1, 6), (1, 4), (1, 12)],
    [(1, 12), (1, 12), (1, 9), (1, 6), (1, 4), (1, 12)],
    [(1, 9), (1, 9), (0, 0), (1, 11), (1, 10), (1, 9)],
    [(1, 6), (1, 6), (1, 11), (0, 0), (1, 7), (1, 6)],
    [(1, 4), (1, 4), (1, 10), (1, 7), (0, 0), (1, 4)],
    [(1, 12), (1, 12), (1, 9), (1, 6), (1, 4), (1, 12)]]
  mean := [(1, 13), (1, 3), (1, 8), (1, 5), (1, 2), (1, 3)]
  y := 0
  rate := 1

/-- **Term 0 of the table is the word.** -/
theorem linkA : LinkA data word :=
  linkA_of_check (D := link) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end QED.FourLoop.QuenchedLoop.Electron.W001212
end
