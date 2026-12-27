/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutD0.Data

/-!
# The certificate of `f3d` with the photon `0` massive, modulo `(d - 4) ^ 8`: arithmetic, second part

Generated file. The theorem is proved by evaluation in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.CutD0

noncomputable section

open QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree

theorem arith₂ : arithOkC box.cut codes first anch layers rest₂ 20593 (fun v =>
    packOk 9 0 (rows.get fun k => k) v masters target.length) = true := by
  decide +kernel

end

end QED.FourLoop.SetThree.Num.CutD0
