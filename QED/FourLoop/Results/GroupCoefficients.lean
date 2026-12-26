/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.ShareBridge
public import QED.FourLoop.Results.GroupLimits
public import QED.FourLoop.Results.CoefficientValues
public import QED.FourLoop.Shares.Routed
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

The coefficients are defined in `QED.FourLoop.Groups.Coefficients`. In the counts of graphs with
counterterms, the two ways to pair the photon fields of a `photonCt` vertex count as two graphs.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.Marked.Coil.Panel.Ports

namespace QED.FourLoop

/-! ### The groups without a level-`2` electron counterterm -/

/-- **Group I(a): three second-order vacuum polarizations on the photon of the one-loop vertex.**
The graphs are one diagram with nine `gauge` vertices and those in which some of the three bubbles
are replaced by a level-`0` `photonCt`, `3³ = 27` in all (each of the three is the bubble or one of
the two field pairings of the `photonCt`; `Seven.counts` counts the rows of the table). -/
theorem isOrderNineLimit_Ia :
    IsOrderNineLimit (fun C _ => VPChain.IsVPChain 3 C) a1EightSetIa := by
  rw [a1EightSetIa_eq_moment]
  exact isOrderNineLimit_iff.mpr fun _ he hm => (lower_iff he hm).mp (triple_lower he hm)

/-- **Group I(b): one second-order and one fourth-order vacuum polarization on the photon of the
one-loop vertex.** The graphs are 6 diagrams with nine `gauge` vertices and their
vacuum-polarization counterterm graphs, 54 in all (`card_Ib`). The fourth-order element includes
graphs with a level-`0` electron counterterm on its closed loop. -/
theorem isOrderNineLimit_Ib :
    IsOrderNineLimit (fun C g => IsSetIb C g) a1EightSetIb := by
  rw [a1EightSetIb_eq_mixed]
  exact isOrderNineLimit_iff.mpr fun _ he hm => by
    have h := ChainPilot.Mixed.mixed_value he hm
    rwa [mixed_selected] at h

/-! ### The groups with an electron counterterm share -/

/-- **Group II(a): one fourth-order vacuum polarization on one photon of the two-loop vertex.** The
graphs are 36 diagrams with nine `gauge` vertices, 153 with the counterterm graphs of lower level
(`card_IIa`), and the five graphs with one level-`2` electron counterterm
(`card_levelTwoInsertion`). The level-`2` electron counterterms are the triple `s` that puts the
electron on shell when only the fourth-order vacuum polarization on the one-loop photon is taken
into account (`Shares.IsTwoLoopVPShareOnShell`); this triple exists and is unique. -/
theorem isOrderNineShareLimit_IIa :
    IsOrderNineShareLimit (fun C g => IsSetIIa C g ∨ IsLevelTwoInsertion C g)
      (fun P D s => Shares.IsTwoLoopVPShareOnShell P (electronFlavors P) D s)
      a1EightSetIIa := by
  rw [a1EightSetIIa_eq_result]
  refine isOrderNineShareLimit_of_value (Y := Single.contribution Single.scheme)
    (f := fun P => Shares.triple (Single.portion P)) (fun P D hp hd s => ?_)
    (fun P D p' p ε hε => ?_) fun _ he hm =>
      (lower_iff he hm).mp (FiftyFive.lower_at Single.sends.1 he hm)
  · exact ⟨Shares.eq_portionA hp hd, fun h => h ▸ Shares.portion_isTwoLoopVPShareOnShell hp hd⟩
  · rw [Single.contribution, two_loop_insertion, raw_IIa, raw_V]
    exact family_isSetIIa_or_levelTwo P D (Shares.triple (Single.portion P)) p' p hε

/-- **Group II(c): two second-order vacuum polarizations on the same photon of the two-loop
vertex.** The graphs are 12 diagrams with nine `gauge` vertices, 153 with the counterterm graphs of
lower level (`card_IIc`), and the five graphs with one level-`2` electron counterterm
(`card_levelTwoInsertion`). The level-`2` electron counterterms are the triple `s` that puts the
electron on shell when only the chain of two second-order vacuum polarizations on the one-loop
photon is taken into account (`Shares.IsVPChainTwoShareOnShell`); this triple exists and is
unique. -/
theorem isOrderNineShareLimit_IIc :
    IsOrderNineShareLimit (fun C g => IsSetIIc C g ∨ IsLevelTwoInsertion C g)
      (fun P D s => Shares.IsVPChainTwoShareOnShell P (electronFlavors P) D s)
      a1EightSetIIc := by
  rw [a1EightSetIIc_eq_value]
  refine isOrderNineShareLimit_of_value (Y := Balance.contribution Single.scheme)
    (f := fun P => Shares.triple (Balance.portion P)) (fun P D hp hd s => ?_)
    (fun P D p' p ε hε => ?_) fun _ he hm =>
      (lower_iff he hm).mp (Nineteen.lower_bound Single.sends.2.2 he hm)
  · exact ⟨Shares.eq_portionC hp hd, fun h => h ▸ Shares.portion_isVPChainTwoShareOnShell hp hd⟩
  · rw [Balance.contribution, same_line, raw_IIc, raw_V]
    exact family_isSetIIc_or_levelTwo P D (Shares.triple (Balance.portion P)) (Single.portion P)
      p' p hε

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
  rw [a1EightSetIa_eq_moment, a1EightSetIb_eq_mixed, a1EightSetIIa_eq_result,
    a1EightSetIIc_eq_value]
  have h := FiftyFive.interval
  unfold FiftyFive.coefficient Nineteen.coefficient knownValue at h
  exact ⟨ChainPilot.eight_bounds, ChainPilot.KS.enclosure, QFT.Corner.enclosure,
    ChainPilot.Same.enclosure, by linarith only [h.1], by linarith only [h.2]⟩

end QED.FourLoop

end
