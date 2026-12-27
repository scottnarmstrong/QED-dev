/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutC0.Data

/-!
# The certificate of `f3c`, photon `0`, modulo `(d - 4) ^ 9`: arithmetic, second part

Generated file. The theorem is proved by evaluation in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.CutC0

noncomputable section

open QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree

theorem arith₂ : arithOkC box.cut codes first anch layers rest₂ 23525 (fun _ => true) = true := by
  decide +kernel

end

end QED.FourLoop.SetThree.Num.CutC0
