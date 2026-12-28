/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Conv
public import QED.FourLoop.LoopC.NumC.System5.LabelsOk
public import QED.FourLoop.LoopC.NumC.System5.Long2Lab0
public import QED.FourLoop.LoopC.NumC.System5.Long2Lab1
public import QED.FourLoop.LoopC.NumC.System5.Long2Lab2
public import QED.FourLoop.LoopC.NumC.System5.Long2Lab3
public import QED.FourLoop.LoopC.NumC.System5.Long2Lab4
public import QED.FourLoop.LoopC.NumC.System5.Long2Lab5
public import QED.FourLoop.LoopC.NumC.System5.Long2Lab6
public import QED.FourLoop.LoopC.NumC.System5.Long2Row0
public import QED.FourLoop.LoopC.NumC.System5.Long2Row1
public import QED.FourLoop.LoopC.NumC.System5.Long2Row2
public import QED.FourLoop.LoopC.NumC.System5.Long2Row3

/-!
# The certificate huge.x729 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x729_ok : huge.x729.Ok N label huge conv.has :=
  SysCert.ok_of_parts_short labels_ok huge.x729.cuts (by decide +kernel) (by decide +kernel)
    huge.x729.cuts_ls
    (by decide +kernel)
    ⟨x729_r0, x729_r1, x729_r2, x729_r3, x729_r4, x729_r5, x729_r6, x729_r7, trivial⟩
    ⟨x729_l0, x729_l1, x729_l2, x729_l3, x729_l4, x729_l5, x729_l6, trivial⟩

end QED.FourLoop.LoopC.NumC.System5
