/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System8.Conv
public import QED.FourLoop.LoopC.NumC.System8.LabelsOk
public import QED.FourLoop.LoopC.NumC.System8.Long2Lab0
public import QED.FourLoop.LoopC.NumC.System8.Long2Lab1
public import QED.FourLoop.LoopC.NumC.System8.Long2Lab2
public import QED.FourLoop.LoopC.NumC.System8.Long2Lab3
public import QED.FourLoop.LoopC.NumC.System8.Long2Lab4
public import QED.FourLoop.LoopC.NumC.System8.Long2Lab5
public import QED.FourLoop.LoopC.NumC.System8.Long2Lab6
public import QED.FourLoop.LoopC.NumC.System8.Long2Lab7
public import QED.FourLoop.LoopC.NumC.System8.Long2Row0
public import QED.FourLoop.LoopC.NumC.System8.Long2Row1
public import QED.FourLoop.LoopC.NumC.System8.Long2Row2
public import QED.FourLoop.LoopC.NumC.System8.Long2Row3

/-!
# The certificate wide.d124 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System8

theorem d124_ok : wide.d124.Ok N label wide conv.has :=
  SysCert.ok_of_parts_short labels_ok wide.d124.cuts (by decide +kernel) (by decide +kernel)
    wide.d124.cuts_ls
    (by decide +kernel)
    ⟨d124_r0, d124_r1, d124_r2, d124_r3, d124_r4, d124_r5, d124_r6, d124_r7, trivial⟩
    ⟨d124_l0, d124_l1, d124_l2, d124_l3, d124_l4, d124_l5, d124_l6, d124_l7, trivial⟩

end QED.FourLoop.LoopC.NumC.System8
