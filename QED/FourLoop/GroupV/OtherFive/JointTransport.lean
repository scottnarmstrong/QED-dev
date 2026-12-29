/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointInfinity
public import QED.FourLoop.Passage.PathRowsJoint

/-!
# Error of one transported row with an interval at infinity

The two pieces of the row may use different changes of basis.
The same sum of shell weights is transported through their joint at one.
-/

open Finset QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The total charge is the discrepancy at zero, the two transports,
their joint, the endpoint enclosures and the final rounding. -/
theorem row_near {n : ℕ} {e : Fin n → ℝ → ℝ} {m : Fin n → Fin n → ℝ → ℝ}
    {G : ℝ → Fin n → ℝ} {bad : Finset ℝ} (hG : Solution e m G) (hc : Coeffs e m bad)
    (I : Finset ℕ) (loc : ℕ → Fin n) (c : ℕ → ℚ) {r r' : RowFunctions (n := n)}
    (a : RowFromZero e m bad G r) (b : IntervalRow e m bad G r') {δ : ℚ}
    (hJ : JointAtOne r r' a.l G δ) {η β : Fin n → ℚ}
    (hw : ∀ i, |a.weight i - ∑ k ∈ I with loc k = i, c k| ≤ η i)
    (hβ : ∀ i, η i ≠ 0 → |G 0 i| ≤ β i) {v ε : ℚ}
    (hε : ∑ i, η i * β i + a.ε + δ + (b.ε + b.radius) + |b.u - v| ≤ ε) :
    |∑ k ∈ I, (c k : ℝ) * G 0 (loc k) - v| ≤ ε := by
  exact abs_total_sub_le_of_rows hG hc a b.toRowToRealLimit hJ hw hβ b.value
    (by rwa [add_assoc (_ + δ) b.ε b.radius])

end QED.FourLoop.GroupV.OtherFive
