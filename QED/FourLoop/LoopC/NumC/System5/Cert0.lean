/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Conv
public import QED.FourLoop.LoopC.NumC.System5.LabelsOk
public import QED.FourLoop.LoopC.NumC.System5.Long0Lab0
public import QED.FourLoop.LoopC.NumC.System5.Long0Lab1
public import QED.FourLoop.LoopC.NumC.System5.Long0Lab2
public import QED.FourLoop.LoopC.NumC.System5.Long0Lab3
public import QED.FourLoop.LoopC.NumC.System5.Long0Lab4
public import QED.FourLoop.LoopC.NumC.System5.Long0Row0
public import QED.FourLoop.LoopC.NumC.System5.Long0Row1
public import QED.FourLoop.LoopC.NumC.System5.Long0Row2
public import QED.FourLoop.LoopC.NumC.System5.Long0Row3

/-!
# The certificate huge.x727 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x727_ok : huge.x727.Ok N label huge conv.has :=
  SysCert.ok_of_parts_short labels_ok huge.x727.cuts (by decide +kernel) (by decide +kernel)
    huge.x727.cuts_ls
    (by decide +kernel)
    ⟨x727_r0, x727_r1, x727_r2, x727_r3, x727_r4, x727_r5, x727_r6, x727_r7, trivial⟩
    ⟨x727_l0, x727_l1, x727_l2, x727_l3, x727_l4, trivial⟩

end QED.FourLoop.LoopC.NumC.System5
