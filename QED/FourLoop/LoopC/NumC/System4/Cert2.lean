/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System4.Conv
public import QED.FourLoop.LoopC.NumC.System4.LabelsOk
public import QED.FourLoop.LoopC.NumC.System4.Long2Lab0
public import QED.FourLoop.LoopC.NumC.System4.Long2Lab1
public import QED.FourLoop.LoopC.NumC.System4.Long2Lab2
public import QED.FourLoop.LoopC.NumC.System4.Long2Lab3
public import QED.FourLoop.LoopC.NumC.System4.Long2Row0
public import QED.FourLoop.LoopC.NumC.System4.Long2Row1

/-!
# The certificate big.x721 from the tests of its parts
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System4

theorem x721_ok : big.x721.Ok N label big conv.has :=
  SysCert.ok_of_parts_short labels_ok big.x721.cuts (by decide +kernel) (by decide +kernel)
    big.x721.cuts_ls
    (by decide +kernel)
    ⟨x721_r0, x721_r1, x721_r2, x721_r3, trivial⟩
    ⟨x721_l0, x721_l1, x721_l2, x721_l3, trivial⟩

end QED.FourLoop.LoopC.NumC.System4
