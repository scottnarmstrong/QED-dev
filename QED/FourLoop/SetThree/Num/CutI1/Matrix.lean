/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutI1.Data

/-!
# The certificate of `f3i` with the photon `1` massive, modulo `(d - 4) ^ 7`: the matrix

Generated file. The theorems are proved by evaluation in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.CutI1

noncomputable section

open QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree

theorem small : smallCut box 2 9 rels codes rows q 23 target.length masters.length 15054 = true := by
  decide +kernel

theorem link : (colsOf layers rest).all (linkCol 9 (units 9 ++ rels) zeros (rows.get fun k => k)
    (codes.get fun a => a) 15054) = true := by
  decide +kernel

theorem count_cols : (colsOf layers rest).sum cLen = 133399 := by
  decide +kernel

theorem count_rows : rows.sum (kept 9 (units 9 ++ rels) zeros) = 133399 := by
  decide +kernel

theorem labels_ok : sortedL (labels (colsOf layers rest)) 0 = true := by
  decide +kernel

end

end QED.FourLoop.SetThree.Num.CutI1
