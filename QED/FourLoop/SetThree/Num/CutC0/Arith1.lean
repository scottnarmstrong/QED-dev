/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutC0.Data

/-!
# The certificate of `f3c` with the photon `0` massive, modulo `(d - 4) ^ 9`: arithmetic, the target

Generated file. The theorem is proved by evaluation in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.CutC0

noncomputable section

open QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree

theorem arith₁ : arithOkC box.cut codes first anch layers rest₁ 23525 (fun v =>
    sideCut box 9 1 (rows.get fun k => k) v (q.at2 box.W (str1 box.W box.D) (str2 box.W box.D
    box.E))
      q.norm 30 target 0) = true := by
  decide +kernel

end

end QED.FourLoop.SetThree.Num.CutC0
