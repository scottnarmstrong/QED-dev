/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutD1.Data
public import QED.FourLoop.SetThree.Num.CutD1.Tree
public import QED.DimReg.GaussCert.CutSide
public import QED.FourLoop.SetThree.Num.Sectors

/-!
# The family `f3d` with the massive photon 1: vanishing labels of the left side

The labels of the bare density which vanish, and a check of the left side of the certificate.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.CutD1

/-- The labels which vanish. -/
noncomputable def scaleless : List (Stp prob) := [
  (.zer ⟨⟨10, 2, [0, 1, 3, 4, 7], [5, 6, 8], [0, 0, 1], 1, [[0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0,
    0], [1, 0, 0, 0, 0, 0]]⟩, by decide +kernel⟩ [714951128949, 714951067509, 715219498854,
    714951128934, 715219564390, 714951067494, 715219502950, 714951133030, 714951124854,
    714951063414, 715219498870, 714682693494, 714951128950, 715219564406, 714951001974,
    714682632054, 714951067510, 715219502966, 714951133046, 715219498839, 714951128919,
    715219494759, 714951124839, 715219433319, 714951063399, 715219498855, 714682693479,
    714951128935, 714951067495, 714951120759, 715219556215, 714951059319, 715219494775,
    714682689399, 714951124855, 714950997879, 715219433335, 714682627959, 714951063415,
    715219498871, 714414258039, 714682693495, 714951128951, 715219371895, 714951001975,
    714682632055, 714951067511, 714414262135]),
  (.zer ⟨⟨10, 2, [1, 5, 7], [0, 3, 4, 6, 8], [1, 0, -1], -1, [[1, 1, -1, 0], [0, -1, 0, 0], [-1,
    0, 0, 0]]⟩, by decide +kernel⟩ [714953090934, 715221526390]),
  (.zer ⟨⟨10, 0, [1, 2, 6, 7], [3, 4, 5, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0,
    0, 1, 0, 0]]⟩, by decide +kernel⟩ [715236206439, 714967770999, 715236206455, 710689580919,
    714984548215]),
  (.zer ⟨⟨10, 0, [2, 4, 5], [1, 3, 6, 7, 8], [-1, 1, 0], -1, [[-1, 0, 0, 0], [1, 0, -1, 0], [0,
    -1, 0, 0]]⟩, by decide +kernel⟩ [714684720999, 714683737959, 714684786535]),
  (.zer ⟨⟨10, 0, [1, 5, 7], [2, 3, 4, 6, 8], [1, 0, -1], 1, [[1, 0, 0, 0], [0, 1, 0, 0], [-1, -1,
    1, 0]]⟩, by decide +kernel⟩ [714953090679, 715221526135])]

/-- The left side of the certificate has labels in range. -/
theorem target_ok : tgOk (prob.sec 10).N (cutSide target) = true :=
  tgOk_cutSide (by decide +kernel)

end QED.FourLoop.SetThree.Num.CutD1
