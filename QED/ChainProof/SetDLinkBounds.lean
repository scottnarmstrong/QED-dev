/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.ThreeLoopD.SetDMastersLaurent
import QED.Polylog.ConstBounds

/-!
# The set (d) constant and its enclosure

The series in `QED/Frozen/ThreeLoop/A1SixSetD.lean` give the Jegerlehner–Nyffeler
closed form in `QED/ThreeLoopD/SetDMastersLaurent.lean`. The bounds in
`QED/Polylog/ConstBounds.lean` enclose each term of that expression.
-/

public section

namespace QED.ChainProof.SetDLink

open Real QED.Polylog

/-- The two closed forms agree after unfolding the polylogarithm and zeta series. -/
theorem a1SixSetD_eq_JN :
    QED.ThreeLoop.a1SixSetD = QED.ThreeLoopD.a1SixSetDJN := by
  unfold QED.ThreeLoop.a1SixSetD QED.ThreeLoopD.a1SixSetDJN Li zeta3 zeta5
  rfl

/-- The set (d) constant lies between the two adjacent decimal endpoints of (Sd₃). -/
theorem a1SixSetD_bounds_link :
    0.37100529210722 < QED.ThreeLoop.a1SixSetD ∧ QED.ThreeLoop.a1SixSetD < 0.37100529210723 := by
  have hp := pi_sq_bounds
  have hl := log_two_bounds
  have hz : (1.202056903159594284 : ℝ) ≤ zeta3 ∧ zeta3 ≤ 1.202056903159594286 :=
    ⟨zeta3_gt_d18.le, zeta3_lt_d18.le⟩
  have hpl := mul_bounds (by norm_num) (by norm_num) hp hl
  have hpp := mul_bounds (by norm_num) (by norm_num) hp hp
  have hpz := mul_bounds (by norm_num) (by norm_num) hp hz
  have hll := mul_bounds (by norm_num) (by norm_num) hl hl
  have hpll := mul_bounds (by norm_num) (by norm_num) hp hll
  have hllll := mul_bounds (by norm_num) (by norm_num) hll hll
  have hform : QED.ThreeLoop.a1SixSetD =
      5 / 6 * zeta5 - 5 / 18 * (π ^ 2 * zeta3) - 41 / 540 * (π ^ 2 * π ^ 2) -
        2 / 3 * (π ^ 2 * (log 2 * log 2)) + 2 / 3 * ((log 2 * log 2) * (log 2 * log 2)) +
        16 * Li 4 (1 / 2) - 4 / 3 * zeta3 - 24 * (π ^ 2 * log 2) + 931 / 54 * π ^ 2 +
        5 / 9 := by
    rw [a1SixSetD_eq_JN]
    unfold QED.ThreeLoopD.a1SixSetDJN
    ring
  rw [hform]
  norm_num at hp hpl hpp hpz hpll hllll ⊢
  constructor
  · linarith only [zeta5_gt_d17, hpz.2, hpp.2, hpll.2, hllll.1, Li_four_one_half_gt,
      hz.2, hpl.2, hp.1]
  · linarith only [zeta5_lt_d17, hpz.1, hpp.1, hpll.1, hllll.2, Li_four_one_half_lt,
      hz.1, hpl.1, hp.2]

end QED.ChainProof.SetDLink

end
