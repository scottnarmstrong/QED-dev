/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelPacks
public import QED.FourLoop.LoopB.LabelNumber
public import QED.FourLoop.LoopB.NumB.Trace.Goal
public import QED.FourLoop.LoopB.TargetFinalMoves
meta import QED.FourLoop.LoopB.TargetFinalMaps
import QED.FourLoop.LoopB.Gen.Boxes
meta import QED.FourLoop.LoopB.Gen.Boxes
meta import QED.FourLoop.LoopB.NumB.Target.Args

/-!
# The lists of the labels for the target

For each label the places of its terms, computed from the text of the certificate. The files
`Piece*` test that the terms of each label cancel.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Target

label_box_lists one (families := 3, 4) (changes := Families.targetFinal) (moves := movesText)
  (text := texts) (target := Trace.target) (functions := functionLabels)
  (cut := 200000)

end QED.FourLoop.LoopB.NumB.Target

end
