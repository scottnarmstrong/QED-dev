/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.RowsA0.G3.Data

/-!
# Relations for labels of the sector `0` (`f3a` with the photon `0` massive): checks of the matrix

Generated file. The theorems are proved by evaluation in the kernel.
-/

@[expose] public section

open QED.Algebra QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree

namespace QED.FourLoop.SetThree.Num.RowsA0.G3

theorem small : smallCut ⟨64, 48, 2, 1, 1⟩ 1 9 rels codes rows [] 0 10 19 1564 = true := by
  decide +kernel

theorem link : (colsOf layers rest).all (linkCol 9 (units 9 ++ rels) zeros (rows.get fun k => k)
    (codes.get fun a => a) 1564) = true := by
  decide +kernel

theorem count_cols : (colsOf layers rest).sum cLen = 10722 := by
  decide +kernel

theorem count_rows : rows.sum (kept 9 (units 9 ++ rels) zeros) = 10722 := by
  decide +kernel

theorem labels_ok : sortedL (CompactCert.labels (colsOf layers rest)) 0 = true := by
  decide +kernel

end QED.FourLoop.SetThree.Num.RowsA0.G3
