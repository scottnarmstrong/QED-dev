/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WholeSumCoefficient
import QED.FourLoop.GroupV.GroupExists
import QED.FourLoop.SetOneC.Decimals
import QED.FourLoop.SetOneD.Decimals
import QED.FourLoop.SetTwoB.TwinDecimals
import QED.FourLoop.SetThree.Decimals
import QED.FourLoop.LoopA.NumA.Decimals
import QED.FourLoop.LoopB.NumB.Decimals
import QED.FourLoop.LoopC.NumC.Decimals
import QED.FourLoop.LoopD.NumD.Decimals

/-!
# The four-loop Pauli coefficient from the group V enclosure
-/

public section

namespace QED.FourLoop.GroupV

/-- Assuming the group V enclosure, the order-nine Pauli coefficient in electron-only QED
exists, is unique among all order-nine coefficients, and lies in the stated interval. The sum
accounts for the 891 surviving bare diagrams and their counterterm contributions. Existence of a
group V coefficient and the other group coefficients and their bounds are already proved. -/
theorem existsUnique_orderNine_of_groupV
    (hV : ∀ a, IsGroupVCoefficient a →
      |a - (-2.176866027739540077443259355895893938670255434563835178860934744602)| ≤
      1 / 10 ^ 50) :
    (∃! A, IsOrderNineCoefficient A) ∧
    ∀ A, IsOrderNineCoefficient A →
      |A - (-1.9122457649264455741526471674398300088200)| ≤ 987060001 / 10 ^ 40 := by
  let v : OtherValues := ⟨DressedLoop.coefficientIc, QuenchedLoop.coefficientId, a1EightSetIIa,
    ChainPilot.Twin.result, a1EightSetIIc, SetThree.coefficientIII, TotalProof.Lbl.a1EightSetIVa,
    LoopB.a1EightSetIVb, OpenPhoton.a1EightSetIVc, InnerLight.a1EightSetIVd⟩
  have hv : v.Holds := ⟨DressedLoop.isOrderNinePhotonShareLimit_Ic,
    IsOrderNinePartsLimit.iff_photonShareLimit.mp QuenchedLoop.isOrderNinePartsLimit_Id,
    isOrderNineShareLimit_IIa, isOrderNineShareLimit_IIb, isOrderNineShareLimit_IIc,
    SetThree.isOrderNinePartsLimit_III, Link.isOrderNineLimit_IVa, LoopB.isOrderNineLimit_IVb,
    OpenPhoton.isOrderNineLimit_IVc, InnerLight.isOrderNineLimit_IVd⟩
  exact existsUnique_orderNine_sum_of hv DressedLoop.coefficientIc_near
    QuenchedLoop.coefficientId_decimals
    (ChainPilot.Twin.Space.coefficient_IIb_near isOrderNineShareLimit_IIb)
    SetThree.coefficientIII_decimals LoopA.NumA.coefficientIVa_decimals
    LoopB.NumB.coefficientIVb_decimals LoopC.NumC.coefficientIVc_decimals
    LoopD.NumD.coefficientIVd_decimals exists_isGroupVCoefficient hV

end QED.FourLoop.GroupV

end
