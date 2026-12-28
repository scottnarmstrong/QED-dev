/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.AddConv
public import QED.FourLoop.LoopB.NumB.System.LabelsOk
public import QED.FourLoop.LoopB.NumB.System.Long47Lab0
public import QED.FourLoop.LoopB.NumB.System.Long47Lab1
public import QED.FourLoop.LoopB.NumB.System.Long47Lab2
public import QED.FourLoop.LoopB.NumB.System.Long47Lab3
public import QED.FourLoop.LoopB.NumB.System.Long47Row0
public import QED.FourLoop.LoopB.NumB.System.Long47Row1

/-!
# The certificate add.r3578 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem r3578_ok : add.r3578.Ok N label add add_conv.has :=
  SysCert.ok_of_parts_short labels_ok add.r3578.cuts (by decide +kernel) (by decide +kernel)
    add.r3578.cuts_ls
    (by decide +kernel)
    ⟨r3578_r0, r3578_r1, r3578_r2, r3578_r3, trivial⟩
    ⟨r3578_l0, r3578_l1, r3578_l2, r3578_l3, trivial⟩

end QED.FourLoop.LoopB.NumB.System
