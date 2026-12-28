/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceArgs
public import QED.FourLoop.LoopB.NumB.Trace.Lists.S1_1

/-!
# Traces of group IV(b): arrangement 1, inner photon around no outer photon

Words 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 20, 24, 25, 26.

The check of the sum of these traces by the kernel. This file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopB.NumB.Trace.S1_1

/-- The labels and the sizes of the coefficients are in their bounds. -/
theorem fits_ok : checkFits Run1.rd Run1.lo Run1.up (nat_lit 3)
    (nat_lit 72057594037927936) lists = true := by
  decide +kernel

/-- **The sum of the traces is the sum of the lists.** -/
theorem check_ok : Run1.checkS start (nat_lit 4) lists = true := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.Trace.S1_1

end

end
