/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelPacks
public import QED.FourLoop.LoopB.LabelRelationsBox
public import QED.FourLoop.LoopD.Traces.Target
public import QED.FourLoop.LoopD.NumD.Target.Moves
meta import QED.FourLoop.LoopD.NumD.Target.Changes
import QED.FourLoop.LoopB.Gen.Boxes
meta import QED.FourLoop.LoopB.Gen.Boxes
meta import QED.FourLoop.LoopD.NumD.Target.Args

/-!
# The lists of the labels for the target

For each label the places of its terms, some labels in one number.
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Target

label_box_lists one (families := 0, 1, 2) (changes := chOne) (moves := movesText)
  (text := texts) (target := Traces.Target.target) (functions := functionLabels) (orders := 17)
  (cut := 200000)

end QED.FourLoop.LoopD.NumD.Target

end
