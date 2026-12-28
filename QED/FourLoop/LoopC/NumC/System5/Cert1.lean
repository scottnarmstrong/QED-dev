/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Conv
public import QED.FourLoop.LoopC.NumC.System5.LabelsOk
public import QED.FourLoop.LoopC.NumC.System5.Long1Lab0
public import QED.FourLoop.LoopC.NumC.System5.Long1Lab1
public import QED.FourLoop.LoopC.NumC.System5.Long1Lab2
public import QED.FourLoop.LoopC.NumC.System5.Long1Lab3
public import QED.FourLoop.LoopC.NumC.System5.Long1Lab4
public import QED.FourLoop.LoopC.NumC.System5.Long1Row0
public import QED.FourLoop.LoopC.NumC.System5.Long1Row1
public import QED.FourLoop.LoopC.NumC.System5.Long1Row2
public import QED.FourLoop.LoopC.NumC.System5.Long1Row3

/-!
# The certificate huge.x728 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x728_ok : huge.x728.Ok N label huge conv.has :=
  SysCert.ok_of_parts_short labels_ok huge.x728.cuts (by decide +kernel) (by decide +kernel)
    huge.x728.cuts_ls
    (by decide +kernel)
    ⟨x728_r0, x728_r1, x728_r2, x728_r3, x728_r4, x728_r5, x728_r6, x728_r7, trivial⟩
    ⟨x728_l0, x728_l1, x728_l2, x728_l3, x728_l4, trivial⟩

end QED.FourLoop.LoopC.NumC.System5
