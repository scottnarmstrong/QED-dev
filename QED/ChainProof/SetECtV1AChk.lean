/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtDens
public import QED.ThreeLoopE.SetEF2aBare
public import QED.ThreeLoopE.SetELabelNumFast
public import QED.ChainProof.SetECtV1NumA

/-!
# The numerator of the f2a part of `V₁`: the kernel check

All 206 labels in one check (`nChkT`), in a module of its own because of its memory.
-/

public section

open QED.ThreeLoopE QED.ThreeLoopE.LabelNum QED.ThreeLoopE.SetECert QED.ChainProof.SetEThree

namespace QED.ChainProof.SetECrossMaj

theorem chkV1a : nChkT ctLine2a ctExt2a sgT [1, 1, 0, 3, 3, 3, 0, 0, 0]
    (ctPad2 (f2aV1pTarget ++ ctF2aV1pRem)) F2aBare.blk F2aBare.atm 4 v1aT = true := by
  decide +kernel

end QED.ChainProof.SetECrossMaj
