/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.AddConv
public import QED.FourLoop.LoopB.NumB.System.LabelsOk
public import QED.FourLoop.LoopB.NumB.System.Long42Lab0
public import QED.FourLoop.LoopB.NumB.System.Long42Lab1
public import QED.FourLoop.LoopB.NumB.System.Long42Lab2
public import QED.FourLoop.LoopB.NumB.System.Long42Lab3
public import QED.FourLoop.LoopB.NumB.System.Long42Lab4
public import QED.FourLoop.LoopB.NumB.System.Long42Row0
public import QED.FourLoop.LoopB.NumB.System.Long42Row1
public import QED.FourLoop.LoopB.NumB.System.Long42Row2
public import QED.FourLoop.LoopB.NumB.System.Long42Row3

/-!
# The certificate wide.x249 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem x249_ok : wide.x249.Ok N label wide add_conv.has :=
  SysCert.ok_of_parts_short labels_ok wide.x249.cuts (by decide +kernel) (by decide +kernel)
    wide.x249.cuts_ls
    (by decide +kernel)
    ⟨x249_r0, x249_r1, x249_r2, x249_r3, x249_r4, x249_r5, x249_r6, x249_r7, trivial⟩
    ⟨x249_l0, x249_l1, x249_l2, x249_l3, x249_l4, trivial⟩

end QED.FourLoop.LoopB.NumB.System
