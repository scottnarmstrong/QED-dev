/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Conv
public import QED.FourLoop.LoopC.NumC.System5.LabelsOk
public import QED.FourLoop.LoopC.NumC.System5.Long3Lab0
public import QED.FourLoop.LoopC.NumC.System5.Long3Lab1
public import QED.FourLoop.LoopC.NumC.System5.Long3Lab2
public import QED.FourLoop.LoopC.NumC.System5.Long3Lab3
public import QED.FourLoop.LoopC.NumC.System5.Long3Lab4
public import QED.FourLoop.LoopC.NumC.System5.Long3Lab5
public import QED.FourLoop.LoopC.NumC.System5.Long3Lab6
public import QED.FourLoop.LoopC.NumC.System5.Long3Lab7
public import QED.FourLoop.LoopC.NumC.System5.Long3Row0
public import QED.FourLoop.LoopC.NumC.System5.Long3Row1
public import QED.FourLoop.LoopC.NumC.System5.Long3Row2
public import QED.FourLoop.LoopC.NumC.System5.Long3Row3

/-!
# The certificate huge.x730 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x730_ok : huge.x730.Ok N label huge conv.has :=
  SysCert.ok_of_parts_short labels_ok huge.x730.cuts (by decide +kernel) (by decide +kernel)
    huge.x730.cuts_ls
    (by decide +kernel)
    ⟨x730_r0, x730_r1, x730_r2, x730_r3, x730_r4, x730_r5, x730_r6, x730_r7, trivial⟩
    ⟨x730_l0, x730_l1, x730_l2, x730_l3, x730_l4, x730_l5, x730_l6, x730_l7, trivial⟩

end QED.FourLoop.LoopC.NumC.System5
