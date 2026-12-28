/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.AddConv
public import QED.FourLoop.LoopB.NumB.System.LabelsOk
public import QED.FourLoop.LoopB.NumB.System.Long60Lab0
public import QED.FourLoop.LoopB.NumB.System.Long60Lab1
public import QED.FourLoop.LoopB.NumB.System.Long60Lab2
public import QED.FourLoop.LoopB.NumB.System.Long60Lab3
public import QED.FourLoop.LoopB.NumB.System.Long60Row0
public import QED.FourLoop.LoopB.NumB.System.Long60Row1

/-!
# The certificate add.r1418 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem r1418_ok : add.r1418.Ok N label add add_conv.has :=
  SysCert.ok_of_parts_short labels_ok add.r1418.cuts (by decide +kernel) (by decide +kernel)
    add.r1418.cuts_ls
    (by decide +kernel)
    ⟨r1418_r0, r1418_r1, r1418_r2, r1418_r3, trivial⟩
    ⟨r1418_l0, r1418_l1, r1418_l2, r1418_l3, trivial⟩

end QED.FourLoop.LoopB.NumB.System
