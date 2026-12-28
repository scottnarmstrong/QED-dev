/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System8.Conv
public import QED.FourLoop.LoopC.NumC.System8.LabelsOk
public import QED.FourLoop.LoopC.NumC.System8.Long1Lab0
public import QED.FourLoop.LoopC.NumC.System8.Long1Lab1
public import QED.FourLoop.LoopC.NumC.System8.Long1Lab2
public import QED.FourLoop.LoopC.NumC.System8.Long1Lab3
public import QED.FourLoop.LoopC.NumC.System8.Long1Lab4
public import QED.FourLoop.LoopC.NumC.System8.Long1Lab5
public import QED.FourLoop.LoopC.NumC.System8.Long1Lab6
public import QED.FourLoop.LoopC.NumC.System8.Long1Row0
public import QED.FourLoop.LoopC.NumC.System8.Long1Row1
public import QED.FourLoop.LoopC.NumC.System8.Long1Row2
public import QED.FourLoop.LoopC.NumC.System8.Long1Row3

/-!
# The certificate wide.d93 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System8

theorem d93_ok : wide.d93.Ok N label wide conv.has :=
  SysCert.ok_of_parts_short labels_ok wide.d93.cuts (by decide +kernel) (by decide +kernel)
    wide.d93.cuts_ls
    (by decide +kernel)
    ⟨d93_r0, d93_r1, d93_r2, d93_r3, d93_r4, d93_r5, d93_r6, d93_r7, trivial⟩
    ⟨d93_l0, d93_l1, d93_l2, d93_l3, d93_l4, d93_l5, d93_l6, trivial⟩

end QED.FourLoop.LoopC.NumC.System8
