/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Conv
public import QED.FourLoop.LoopC.NumC.System5.LabelsOk
public import QED.FourLoop.LoopC.NumC.System5.Long4Lab0
public import QED.FourLoop.LoopC.NumC.System5.Long4Lab1
public import QED.FourLoop.LoopC.NumC.System5.Long4Lab2
public import QED.FourLoop.LoopC.NumC.System5.Long4Lab3
public import QED.FourLoop.LoopC.NumC.System5.Long4Lab4
public import QED.FourLoop.LoopC.NumC.System5.Long4Lab5
public import QED.FourLoop.LoopC.NumC.System5.Long4Lab6
public import QED.FourLoop.LoopC.NumC.System5.Long4Lab7
public import QED.FourLoop.LoopC.NumC.System5.Long4Row0
public import QED.FourLoop.LoopC.NumC.System5.Long4Row1
public import QED.FourLoop.LoopC.NumC.System5.Long4Row2
public import QED.FourLoop.LoopC.NumC.System5.Long4Row3

/-!
# The certificate huge.x731 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x731_ok : huge.x731.Ok N label huge conv.has :=
  SysCert.ok_of_parts_short labels_ok huge.x731.cuts (by decide +kernel) (by decide +kernel)
    huge.x731.cuts_ls
    (by decide +kernel)
    ⟨x731_r0, x731_r1, x731_r2, x731_r3, x731_r4, x731_r5, x731_r6, x731_r7, trivial⟩
    ⟨x731_l0, x731_l1, x731_l2, x731_l3, x731_l4, x731_l5, x731_l6, x731_l7, trivial⟩

end QED.FourLoop.LoopC.NumC.System5
