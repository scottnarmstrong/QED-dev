/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassLink
public import QED.FourLoop.SetOneD.ElectronMassTable03011

/-!
# Term 0 of the table `03011` is the word
-/

@[expose] public section

open QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron.M03011

/-- The word, without its first external vertex. -/
def word : List (Letter 1) := [.mass, .leg, .light 0, .light 0]

/-- The atoms of the covariances, the means, `y` and the rate of the word. -/
def link : LinkData where
  cov := [[(0, 0), (1, 3), (1, 3), (1, 6), (1, 3)],
    [(1, 3), (0, 0), (1, 3), (1, 6), (1, 3)],
    [(1, 3), (1, 3), (0, 0), (1, 6), (1, 3)],
    [(1, 6), (1, 6), (1, 6), (0, 0), (1, 6)],
    [(1, 3), (1, 3), (1, 3), (1, 6), (0, 0)]]
  mean := [(1, 2), (1, 2), (1, 4), (1, 5), (1, 4)]
  y := 0
  rate := 1

/-- **Term 0 of the table is the word.** -/
theorem linkOne : Copies.LinkOne data word :=
  linkOne_of_linkMass (linkMass_of_check (D := link) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

end QED.FourLoop.QuenchedLoop.Electron.M03011
end
