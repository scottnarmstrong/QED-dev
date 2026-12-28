/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.AddConv
public import QED.FourLoop.LoopB.NumB.System.LabelsOk
public import QED.FourLoop.LoopB.NumB.System.Long45Lab0
public import QED.FourLoop.LoopB.NumB.System.Long45Lab1
public import QED.FourLoop.LoopB.NumB.System.Long45Lab2
public import QED.FourLoop.LoopB.NumB.System.Long45Lab3
public import QED.FourLoop.LoopB.NumB.System.Long45Row0
public import QED.FourLoop.LoopB.NumB.System.Long45Row1

/-!
# The certificate add.r3269 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem r3269_ok : add.r3269.Ok N label add add_conv.has :=
  SysCert.ok_of_parts_short labels_ok add.r3269.cuts (by decide +kernel) (by decide +kernel)
    add.r3269.cuts_ls
    (by decide +kernel)
    ⟨r3269_r0, r3269_r1, r3269_r2, r3269_r3, trivial⟩
    ⟨r3269_l0, r3269_l1, r3269_l2, r3269_l3, trivial⟩

end QED.FourLoop.LoopB.NumB.System
