/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.AddConv
public import QED.FourLoop.LoopB.NumB.System.LabelsOk
public import QED.FourLoop.LoopB.NumB.System.Long64Lab0
public import QED.FourLoop.LoopB.NumB.System.Long64Lab1
public import QED.FourLoop.LoopB.NumB.System.Long64Lab2
public import QED.FourLoop.LoopB.NumB.System.Long64Lab3
public import QED.FourLoop.LoopB.NumB.System.Long64Lab4
public import QED.FourLoop.LoopB.NumB.System.Long64Lab5
public import QED.FourLoop.LoopB.NumB.System.Long64Row0
public import QED.FourLoop.LoopB.NumB.System.Long64Row1
public import QED.FourLoop.LoopB.NumB.System.Long64Row2
public import QED.FourLoop.LoopB.NumB.System.Long64Row3

/-!
# The certificate add.x293 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem x293_ok : add.x293.Ok N label add add_conv.has :=
  SysCert.ok_of_parts_short labels_ok add.x293.cuts (by decide +kernel) (by decide +kernel)
    add.x293.cuts_ls
    (by decide +kernel)
    ⟨x293_r0, x293_r1, x293_r2, x293_r3, x293_r4, x293_r5, x293_r6, x293_r7, trivial⟩
    ⟨x293_l0, x293_l1, x293_l2, x293_l3, x293_l4, x293_l5, trivial⟩

end QED.FourLoop.LoopB.NumB.System
