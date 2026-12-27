/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyTwo
import QED.FourLoop.SetOneD.CopyOne
import QED.FourLoop.SetOneD.ElectronMoves

/-!
# The bound of the loops with two photons from the tables and the inner loops

`rooted_two` and `pieceSum_of` with the symmetry of the words and the bound of the derivative of a
piece inserted. Their hypotheses are the majorants of the 8 tables and `InnerLink φ`.
-/

@[expose] public section

open MeasureTheory QED.FourLoop.Nested
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Copies

/-- **`restTwo φ` is the sum of the 16 pieces**, from the majorants of the tables and
`InnerLink φ`. -/
theorem pieceSum {K : ℝ} {φ : ℝ → ℝ} (hK : TableBound K) (hi : InnerLink φ) : PieceSum φ :=
  pieceSum_of moveStatement hK hi

/-- **The bound of `restTwo φ`**, from the majorants of the tables and `InnerLink φ`. -/
theorem two_bound {K : ℝ} {φ : ℝ → ℝ} (hK : TableBound K) (hi : InnerLink φ) :
    Rooted (volume.restrict quadrant) (restTwo φ) (twoMajor K) :=
  rooted_two pieceSlope moveStatement hK hi

end QED.FourLoop.QuenchedLoop.Copies
end
