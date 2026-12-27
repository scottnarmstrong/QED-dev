/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.StartLabels

/-!
# Labels of the sector 25 as products

The labels of the combinations `System.special` are products of a one-loop value and a two-loop
value.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

variable {d t : ℝ}

/-- Label `[0, 1, 1, 3, 0, 1, 0]` of the sector 25: the tadpole of the electron,
and two photons without mass and an electron. -/
theorem value25_one_o (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745475770230 = oneLoop.value d t 137438953481 * twoLoop.value d t 1911 :=
  value_split (r := ⟨46, 18, [(1, 1), (2, 2), (3, 0), (5, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0,
  1, 0], [0, 0, 0,
      1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]],
      [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]])⟩)
    (κ' := 1236950611833) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[0, 0, 0, 3, 2, 2, 1]` of the sector 25: the tadpole of the electron,
and three electrons. -/
theorem value25_one_s (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745493726822 = oneLoop.value d t 137438953481 * twoLoop.value d t 68719478664 :=
  value_split (r := ⟨46, 19, [(3, 0), (4, 1), (5, 2), (6, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0,
  1, 0], [0, 0, 0,
      1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1, 0]],
      [[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1, 0]])⟩)
    (κ' := 1305670088841) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[0, 0, 0, 3, 3, 0, 3]` of the sector 25: the tadpole of the electron,
and two independent electrons. -/
theorem value25_one_u (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745525249638 = oneLoop.value d t 137438953481 * twoLoop.value d t 137438953625
  :=
  value_split (r := ⟨46, 20, [(3, 0), (4, 1), (6, 2)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0],
  [0, 0, 0, 1]], [[1,
      0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0, 1,
  0],
      [0, 0, 1]])⟩)
    (κ' := 1374389537177) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[3, 1, 1, 0, 0, 1, 0]` of the sector 25: the tadpole of the massive photon,
and two photons without mass and an electron. -/
theorem value25_l_o (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745475757945 = oneLoop.value d t 68719476745 * twoLoop.value d t 1911 :=
  value_split (r := ⟨46, 15, [(0, 0), (1, 1), (2, 2), (5, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0,
  1, 0], [0, 0, 0,
      1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]],
      [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]])⟩)
    (κ' := 1030792181625) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[3, 0, 0, 0, 2, 2, 1]` of the sector 25: the tadpole of the massive photon,
and three electrons. -/
theorem value25_l_s (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745493714537 = oneLoop.value d t 68719476745 * twoLoop.value d t 68719478664 :=
  value_split (r := ⟨46, 16, [(0, 0), (4, 1), (5, 2), (6, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0,
  1, 0], [0, 0, 0,
      1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1, 0]],
      [[1, 0, 0, 0], [0, 1, 0, 0], [0, -1, 1, 0]])⟩)
    (κ' := 1099511658633) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[3, 0, 0, 0, 3, 0, 3]` of the sector 25: the tadpole of the massive photon,
and two independent electrons. -/
theorem value25_l_u (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745525237353 = oneLoop.value d t 68719476745 * twoLoop.value d t 137438953625 :=
  value_split (r := ⟨46, 17, [(0, 0), (4, 1), (6, 2)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0],
  [0, 0, 0, 1]], [[1,
      0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0, 1,
  0],
      [0, 0, 1]])⟩)
    (κ' := 1168231106969) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[1, 1, 1, 2, 0, 1, 0]` of the sector 25: the massive photon and the electron,
and two photons without mass and an electron. -/
theorem value25_b_o (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745475766135 = oneLoop.value d t 135 * twoLoop.value d t 1911 :=
  value_split (r := ⟨46, 12, [(0, 0), (1, 2), (2, 3), (3, 1), (5, 4)], [[1, 0, 0, 0], [0, 1, 0,
  0], [0, 0, 1, 0], [0,
      0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0],
  [0, 0,
      1, 0, 0]], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]])⟩)
    (κ' := 824634210183) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[1, 0, 0, 2, 2, 2, 1]` of the sector 25: the massive photon and the electron,
and three electrons. -/
theorem value25_b_s (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745493722727 = oneLoop.value d t 135 * twoLoop.value d t 68719478664 :=
  value_split (r := ⟨46, 13, [(0, 0), (3, 1), (4, 2), (5, 3), (6, 4)], [[1, 0, 0, 0], [0, 1, 0,
  0], [0, 0, 1, 0], [0,
      0, 0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0, 0], [0, 0, 1, 0, 0],
  [0, 0,
      -1, 1, 0]], [[1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, -1, 1, 0]])⟩)
    (κ' := 893353691271) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Label `[1, 0, 0, 2, 3, 0, 3]` of the sector 25: the massive photon and the electron,
and two independent electrons. -/
theorem value25_b_u (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t 1745525245543 = oneLoop.value d t 135 * twoLoop.value d t 137438953625 :=
  value_split (r := ⟨46, 14, [(0, 0), (3, 1), (4, 2), (6, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0,
  1, 0], [0, 0, 0,
      1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
      [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])⟩)
    (κ' := 962072713607) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The integral with three electrons to the powers 2, 2, 1, as a label of the sector 0 of
  `shell`. -/
theorem value_s3 (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    shell.value d t 27506869862 = oneLoop.value d t 137438953481 * twoLoop.value d t 68719478664 :=
  value_split_shell (r := ⟨0, 19, [(3, 1), (4, 0), (5, 2), (6, 3)], [[1, 1, 0, 0], [1, 0, 0, 0],
  [0, 1, 1, 0], [0, 0, 0,
      1]], [[0, 1, 0], [1, -1, 0], [-1, 1, 1]], (1, -1), ([[1, 0, 0, 0], [-1, 1, 0, 0], [0, -1, 1,
      0]], [[0, -1, 0, 0], [-1, 0, 0, 0], [1, 0, -1, 0]])⟩)
    (κ' := 1305670088841) hd h0 ht (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Two independent electrons. -/
theorem value_u3 (hd : Irr d) (ht : 0 < t) : twoLoop.value d t 137438953625 =
    oneLoop.value d t 137438953481 * oneLoop.value d t 137438953481 :=
  Prob.value_prod (by decide +kernel) (oneLoop_fine hd ht (by norm_num)) (oneLoop_fine hd ht (by
  norm_num))
    (by rw [oneLoop_sq, twoLoop_sq]) (by rw [oneLoop_sq, twoLoop_sq])

/-- Two independent electrons. -/
theorem value_u1 (hd : Irr d) (ht : 0 < t) : twoLoop.value d t 137438953591 =
    oneLoop.value d t 137438953479 * oneLoop.value d t 137438953479 :=
  Prob.value_prod (by decide +kernel) (oneLoop_fine hd ht (by norm_num)) (oneLoop_fine hd ht (by
  norm_num))
    (by rw [oneLoop_sq, twoLoop_sq]) (by rw [oneLoop_sq, twoLoop_sq])

end QED.FourLoop.SetThree.Num

end
