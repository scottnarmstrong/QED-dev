/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.AddConv
public import QED.FourLoop.LoopB.NumB.System.LabelsOk
public import QED.FourLoop.LoopB.NumB.System.Long62Lab0
public import QED.FourLoop.LoopB.NumB.System.Long62Lab1
public import QED.FourLoop.LoopB.NumB.System.Long62Lab2
public import QED.FourLoop.LoopB.NumB.System.Long62Lab3
public import QED.FourLoop.LoopB.NumB.System.Long62Row0
public import QED.FourLoop.LoopB.NumB.System.Long62Row1

/-!
# The certificate add.x269 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem x269_ok : add.x269.Ok N label add add_conv.has :=
  SysCert.ok_of_parts_short labels_ok add.x269.cuts (by decide +kernel) (by decide +kernel)
    add.x269.cuts_ls
    (by decide +kernel)
    ⟨x269_r0, x269_r1, x269_r2, x269_r3, trivial⟩
    ⟨x269_l0, x269_l1, x269_l2, x269_l3, trivial⟩

end QED.FourLoop.LoopB.NumB.System
