/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.IsOrderNineLimitIa
public import QED.Frozen.FourLoop.IsOrderNineLimitIb
public import QED.Frozen.FourLoop.IsOrderNineShareLimitIIa
public import QED.Frozen.FourLoop.IsOrderNineShareLimitIIc
public import QED.Frozen.FourLoop.A1EightSetIaBounds
public import QED.Frozen.FourLoop.A1EightSetIbBounds
public import QED.Frozen.FourLoop.A1EightSetIIaBounds
public import QED.Frozen.FourLoop.A1EightSetIIcBounds
public import QED.FourLoop.Results.GroupLimits
public import QED.FourLoop.Results.CoefficientValues
import Mathlib.Tactic.Linarith

/-!
# The four-loop groups I(a), I(b), II(a), II(c)

The contributions of four gauge-invariant groups of the 891 four-loop diagrams to the coefficient of
`(α/π)⁴` in the electron's anomalous magnetic moment. The groups have `1 + 6 + 36 + 12 = 55`
diagrams. The names are those of Aoyama, Hayakawa, Kinoshita, Nio, arXiv:1205.5368, Table I.

* `isOrderNineLimit_Ia`, `isOrderNineLimit_Ib`: groups I(a) and I(b);
* `isOrderNineShareLimit_IIa`, `isOrderNineShareLimit_IIc`: groups II(a) and II(c), with the five
  graphs that have one level-`2` electron counterterm, at the on-shell share of the group;
* `coefficient_Ia_iff` and the three analogous theorems: the coefficient is the only number for
  which the statement holds;
* `coefficient_intervals`: rational bounds for the four coefficients and for their sum.

The four limit theorems and the four coefficients are frozen, in `QED/Frozen/FourLoop/`. In the
counts of graphs with counterterms, the two ways to pair the photon fields of a `photonCt` vertex
count as two graphs.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.Marked.Coil.Panel.Ports

namespace QED.FourLoop

/-! ### The coefficients are determined by the statements -/

/-- The coefficient of group I(a) is the only number for which the statement holds. -/
theorem coefficient_Ia_iff {A : ℝ} :
    IsOrderNineLimit (fun C _ => VPChain.IsVPChain 3 C) A ↔ A = a1EightSetIa :=
  ⟨fun h => h.unique isOrderNineLimit_Ia, fun h => h ▸ isOrderNineLimit_Ia⟩

/-- The coefficient of group I(b) is the only number for which the statement holds. -/
theorem coefficient_Ib_iff {A : ℝ} :
    IsOrderNineLimit (fun C g => IsSetIb C g) A ↔ A = a1EightSetIb :=
  ⟨fun h => h.unique isOrderNineLimit_Ib, fun h => h ▸ isOrderNineLimit_Ib⟩

/-- The coefficient of group II(a) is the only number for which the statement holds. -/
theorem coefficient_IIa_iff {A : ℝ} :
    IsOrderNineShareLimit (fun C g => IsSetIIa C g ∨ IsLevelTwoInsertion C g)
      (fun P D s => Shares.IsTwoLoopVPShareOnShell P (electronFlavors P) D s) A ↔
        A = a1EightSetIIa :=
  ⟨fun h => h.unique isOrderNineShareLimit_IIa, fun h => h ▸ isOrderNineShareLimit_IIa⟩

/-- The coefficient of group II(c) is the only number for which the statement holds. -/
theorem coefficient_IIc_iff {A : ℝ} :
    IsOrderNineShareLimit (fun C g => IsSetIIc C g ∨ IsLevelTwoInsertion C g)
      (fun P D s => Shares.IsVPChainTwoShareOnShell P (electronFlavors P) D s) A ↔
        A = a1EightSetIIc :=
  ⟨fun h => h.unique isOrderNineShareLimit_IIc, fun h => h ▸ isOrderNineShareLimit_IIc⟩

/-- **Rational bounds** for the coefficients of I(a), I(b), II(a), II(c) and for their sum. That the
sum is the contribution of the 55 diagrams together is the theorem
`QED.OrderNine.FiftyFive.fifty_five`, with `amplitude_shapes` for the description by shapes. -/
theorem coefficient_intervals :
    (0.0008768658588899899 < a1EightSetIa ∧ a1EightSetIa < 0.0008768658588899911) ∧
    (0.01532528290201293 < a1EightSetIb ∧ a1EightSetIb < 0.01532528290201343) ∧
    (-0.420482262508962276527470333839 < a1EightSetIIa ∧
      a1EightSetIIa < -0.420482262508962276527470333838) ∧
    (-0.07345215351888869 < a1EightSetIIc ∧ a1EightSetIIc < -0.07345215351888816) ∧
    -0.477732267266949 < a1EightSetIa + a1EightSetIb + a1EightSetIIa + a1EightSetIIc ∧
    a1EightSetIa + a1EightSetIb + a1EightSetIIa + a1EightSetIIc < -0.477732267266946 := by
  refine ⟨a1EightSetIa_bounds, a1EightSetIb_bounds, a1EightSetIIa_bounds, a1EightSetIIc_bounds, ?_⟩
  rw [a1EightSetIa_eq_moment, a1EightSetIb_eq_mixed, a1EightSetIIa_eq_result,
    a1EightSetIIc_eq_value]
  have h := FiftyFive.interval
  unfold FiftyFive.coefficient Nineteen.coefficient knownValue at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

end QED.FourLoop

end
