/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceArgs
public import QED.FourLoop.LoopB.NumB.Trace.Lists.S2_2

/-!
# Traces of group IV(b): arrangement 2, inner photon around no outer photon

Words 2, 10, 13, 15, 17, 22.

The check of the sum of these traces by the kernel. This file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopB.NumB.Trace.S2_2

/-- The labels and the sizes of the coefficients are in their bounds. -/
theorem fits_ok : checkFits Run2.rd Run2.lo Run2.up (nat_lit 3)
    (nat_lit 72057594037927936) lists = true := by
  decide +kernel

/-- **The sum of the traces is the sum of the lists.** -/
theorem check_ok : Run2.checkS start (nat_lit 4) lists = true := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.Trace.S2_2

end

end
