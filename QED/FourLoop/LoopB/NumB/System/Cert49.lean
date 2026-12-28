/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.AddConv
public import QED.FourLoop.LoopB.NumB.System.LabelsOk
public import QED.FourLoop.LoopB.NumB.System.Long49Lab0
public import QED.FourLoop.LoopB.NumB.System.Long49Lab1
public import QED.FourLoop.LoopB.NumB.System.Long49Lab2
public import QED.FourLoop.LoopB.NumB.System.Long49Lab3
public import QED.FourLoop.LoopB.NumB.System.Long49Lab4
public import QED.FourLoop.LoopB.NumB.System.Long49Lab5
public import QED.FourLoop.LoopB.NumB.System.Long49Row0
public import QED.FourLoop.LoopB.NumB.System.Long49Row1
public import QED.FourLoop.LoopB.NumB.System.Long49Row2
public import QED.FourLoop.LoopB.NumB.System.Long49Row3

/-!
# The certificate add.x230 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem x230_ok : add.x230.Ok N label add add_conv.has :=
  SysCert.ok_of_parts_short labels_ok add.x230.cuts (by decide +kernel) (by decide +kernel)
    add.x230.cuts_ls
    (by decide +kernel)
    ⟨x230_r0, x230_r1, x230_r2, x230_r3, x230_r4, x230_r5, x230_r6, x230_r7, trivial⟩
    ⟨x230_l0, x230_l1, x230_l2, x230_l3, x230_l4, x230_l5, trivial⟩

end QED.FourLoop.LoopB.NumB.System
