/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelNumber
public import QED.FourLoop.LoopB.NumB.Trace.Goal
public import QED.FourLoop.LoopB.TargetFinalMoves
meta import QED.FourLoop.LoopB.TargetFinalMaps
import QED.FourLoop.LoopB.Gen.Boxes
meta import QED.FourLoop.LoopB.Gen.Boxes
meta import QED.FourLoop.LoopB.NumB.Target.Args

/-!
# The multipliers of the certificate of the target

The relations which reduce the target of group IV(b) to 73 functions at the mass `1`. The command
computes the multipliers from the text and defines all tables except the table of the rows and the
lists of the labels. The numbers `one.boxW` and `one.boxH` say how many bits the coefficients of the
multipliers need. The files `RowTable*` define the parts of the table of the rows, `Lists` defines
the lists of the labels, and `Tables` joins them. The other files test the tables.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Target

label_box_solution one (families := 3, 4) (changes := Families.targetFinal) (moves := movesText)
  (text := texts) (target := Trace.target) (functions := functionLabels)

end QED.FourLoop.LoopB.NumB.Target

end
