/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.@@NS@@.RowBelow.Row
public import QED.FourLoop.GroupV.@@NS@@.WeightsAtZero

/-!
# The weights at `t = 0` of a row with the stored end

`abs_rowWeight_sub_le` is the comparison of the weights with the coefficients of the final
integrals, for each value of `RowFromZero` that has the stored row and the stored numbers at
`t = 0`.
-/

open Finset
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@.RowBelow

/-- The blocks at `t = 0` with their numbers. -/
private theorem zip_atZero : (functions.D.leg 0).zip [@@ends@@] =
    [@@pairs@@] := rfl

/-- **The weights of the first row** are close to the coefficients of the final integrals. The
hypotheses say that `a` has the stored numbers at `t = 0`. -/
theorem abs_rowWeight_sub_le {e : Fin @@NF@@ → ℝ → ℝ} {m : Fin @@NF@@ → Fin @@NF@@ → ℝ → ℝ}
    {bad : Finset ℝ} {G : ℝ → Fin @@NF@@ → ℝ} (a : RowFromZero e m bad G functions)
    (hE : a.Es = [@@ends@@]) (hR : a.R = @@R@@) (hQ : a.Q = @@Q@@) (hM : a.M = @@M@@) (hd : a.d = @@d@@)
    (hX : a.Xs = further.used) (hσ : a.σ = fun j => .bd (functionExponents.get j) 16)
    (hc : a.con = limits.get) (i : Fin @@NF@@) :
    |a.weight i - ∑ k ∈ range @@final@@ with finalPathIndex k = i, finalLeadingCoefficient k| ≤
      weightTolerance weightError i := by
  have h := abs_weight_sub_le_weightTolerance i
  rw [← zip_atZero] at h
  rw [RowFromZero.weight, hE, hR, hQ, hM, hd, hX, hσ, hc]
  exact h

end QED.FourLoop.GroupV.@@NS@@.RowBelow
