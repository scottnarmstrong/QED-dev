/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointInfinity

/-!
# Upper part of the row from the shared real-limit tests

There is just one enclosure for the sum with the collected end
weights. It may come from intervals for nonzero terms, possibly
with rounding on the weights themselves, or from a direct bound.
-/

open Finset QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

variable {n : ℕ} {G : ℝ → Fin n → ℝ} {r : RowFunctions (n := n)}

variable (r G) in
/-- The standard upper-leg tests with one scalar enclosure added. -/
structure IntervalTests (e : Fin n → ℝ → ℝ) (m : Fin n → Fin n → ℝ → ℝ) (bad : Finset ℝ)
    (Z : SizesAtInfinity G) (β : ℕ → Fin n → ℚ) (g : Fin n → ℕ) (β' : Fin n → ℚ)
    extends RowToRealLimitTests G r e m bad Z β g β' where
  u : ℚ
  radius : ℚ
  limit : |∑ i, (toRowToRealLimitTests.weight i : ℝ) * Z.v i - u| ≤ radius

namespace IntervalTests

variable {e : Fin n → ℝ → ℝ} {m : Fin n → Fin n → ℝ → ℝ} {bad : Finset ℝ}
  {Z : SizesAtInfinity G} {β : ℕ → Fin n → ℚ} {g : Fin n → ℕ} {β' : Fin n → ℚ}

/-- Exact weights. Only the nonzero ones need value enclosures. -/
noncomputable def ofWeights (a : RowToRealLimitTests G r e m bad Z β g β')
    {w q ρ : Fin n → ℚ} (hw : ∀ i, a.weight i = w i)
    (hv : ∀ i, w i ≠ 0 → |Z.v i - q i| ≤ ρ i) : IntervalTests G r e m bad Z β g β' where
  toRowToRealLimitTests := a
  u := ∑ i, w i * q i
  radius := ∑ i, |w i| * ρ i
  limit := by simp only [hw]; exact weighted_error hv

/-- Rounded weights. Both sources of error, including their product, are charged. -/
noncomputable def ofRounded (a : RowToRealLimitTests G r e m bad Z β g β')
    {w η q ρ : Fin n → ℚ} (hw : ∀ i, |a.weight i - w i| ≤ η i)
    (hv : ∀ i, w i ≠ 0 ∨ η i ≠ 0 → |Z.v i - q i| ≤ ρ i)
    {u κ : ℚ} (h : ∑ i, (|w i| * ρ i + η i * (|q i| + ρ i)) + |∑ i, w i * q i - u| ≤ κ) :
    IntervalTests G r e m bad Z β g β' where
  toRowToRealLimitTests := a
  u := u
  radius := κ
  limit := abs_sum_mul_sub_le (fun i _ => hw i) (fun i _ => hv i) h

/-- Supply the estimates on the functions to the shared proof, then apply the enclosure. -/
noncomputable def row (a : IntervalTests G r e m bad Z β g β') (hG : Solution e m G)
    (hc : Coeffs e m bad)
    (near : ∀ k < r.D.K, BoundedOnLeg G (fun _ => 0) (β k) (r.D.x k) (r.D.x (k + 1)))
    (far : BoundedFrom G g β' (r.D.x r.D.K)) : IntervalRow e m bad G r where
  toRowToRealLimit := a.toRowToRealLimitTests.row hG hc near far
  u := a.u
  radius := a.radius
  value := by rw [a.toRowToRealLimitTests.limit_row]; exact a.limit

end IntervalTests

end QED.FourLoop.GroupV.OtherFive
