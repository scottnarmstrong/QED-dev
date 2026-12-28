/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.AddConv
public import QED.FourLoop.LoopB.NumB.System.LabelsOk
public import QED.FourLoop.LoopB.NumB.System.Long57Lab0
public import QED.FourLoop.LoopB.NumB.System.Long57Lab1
public import QED.FourLoop.LoopB.NumB.System.Long57Lab2
public import QED.FourLoop.LoopB.NumB.System.Long57Lab3
public import QED.FourLoop.LoopB.NumB.System.Long57Lab4
public import QED.FourLoop.LoopB.NumB.System.Long57Lab5
public import QED.FourLoop.LoopB.NumB.System.Long57Row0
public import QED.FourLoop.LoopB.NumB.System.Long57Row1
public import QED.FourLoop.LoopB.NumB.System.Long57Row2
public import QED.FourLoop.LoopB.NumB.System.Long57Row3

/-!
# The certificate add.r180 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem r180_ok : add.r180.Ok N label add add_conv.has :=
  SysCert.ok_of_parts_short labels_ok add.r180.cuts (by decide +kernel) (by decide +kernel)
    add.r180.cuts_ls
    (by decide +kernel)
    ⟨r180_r0, r180_r1, r180_r2, r180_r3, r180_r4, r180_r5, r180_r6, r180_r7, trivial⟩
    ⟨r180_l0, r180_l1, r180_l2, r180_l3, r180_l4, r180_l5, trivial⟩

end QED.FourLoop.LoopB.NumB.System
