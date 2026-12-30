/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.GroupSum
public import QED.FourLoop.Results.GroupCoefficients

/-!
# The complete four-loop Pauli coefficient in electron-only QED

The group values in `OtherValues`, groups I(a,b), and group V give the unique order-nine
Pauli coefficient when their coefficients exist. The decimal enclosures of the groups,
including the II(a) quadrature certificate and the assumed group V enclosure, bound it.
-/

@[expose] public section

open QED.OrderNine

namespace QED.FourLoop.GroupV

open QFT.Corner in
/-- A sharper bound for II(a), from the existing quadrature's certified cost and scaled sum. -/
private theorem wholeSum_iia_bound :
    |a1EightSetIIa - (-0.42048226250896227652747033383866795)| ≤ 98706 / 10 ^ 36 := by
  rw [a1EightSetIIa_eq_result]
  let x := (mix AX BX 159 : ℝ)
  let d := (scale 159 : ℝ)
  have num := numeric
  rw [Table.total_eq] at num
  obtain ⟨h₀, h₁⟩ := scaled_cert num
  have hd : 0 < d := scale_pos _
  have hb : -0.4204822625089622765274703338386680 < x / d :=
    (lt_div_iff₀ hd).mpr (by linarith only [h₀])
  have ht : x / d < -0.4204822625089622765274703338386679 :=
    (div_lt_iff₀ hd).mpr (by linarith only [h₁])
  have he : |result - x / d| ≤ totalCost := within
  have hc : totalCost ≤ (98656 / 10 ^ 36 : ℝ) := by
    norm_num [totalCost, regCost, smoothCost, triCost, fee]
  rw [abs_le]
  exact ⟨by linarith only [hb, (abs_le.mp he).1, hc],
    by linarith only [ht, (abs_le.mp he).2, hc]⟩

/-- For the other group coefficients and a real number `a` with the stated decimal bounds,
their sum lies within this rational interval. -/
theorem wholeSum_bound_of {v : OtherValues} (hv : v.Holds) {a : ℝ}
    (hic : |v.ic - 0.0111309139875173888309565009205701481234460640064101| ≤ 1 / 10 ^ 51)
    (hid : |v.id - 0.049513202559526235110472234651204851710453970905483753987023| ≤
      2 / 10 ^ 60)
    (hiib : |v.iib - (-0.027675227696748088219826119099300416292261147)| ≤ 1 / 10 ^ 44)
    (hiii : |v.iii - 1.4176872207118167212896498494741339359777867083841036| ≤ 1 / 10 ^ 50)
    (hiva : |v.iva - 0.5988420720314218204646495132017477278361449958473783923| ≤ 1 / 10 ^ 50)
    (hivb : |v.ivb - 0.8222844858110343467198940487995984226061548580473461053| ≤ 1 / 10 ^ 50)
    (hivc : |v.ivc - (-1.1388228764599745055631544311811117074240321807173871074)| ≤
      1 / 10 ^ 50)
    (hivd : |v.ivd - (-0.9906072608645523150411824758677619502137030203763828220)| ≤
      1 / 10 ^ 50)
    (hV : |a - (-2.176866027739540077443259355895893938670255434563835178860934744602)| ≤
      1 / 10 ^ 50) :
    |v.sum + a - (-1.9122457649264455741526471674398300088200)| ≤ 987060001 / 10 ^ 40 := by
  have hiia : |v.iia - (-0.42048226250896227652747033383866795)| ≤ 98706 / 10 ^ 36 :=
    coefficient_IIa_iff.1 hv.2.2.1 ▸ wholeSum_iia_bound
  have hiic := Precision.double_bounds
  rw [ChainPilot.Same.unit_eq, ← a1EightSetIIc_eq_value,
    ← coefficient_IIc_iff.1 hv.2.2.2.2.1] at hiic
  have hknown := Precision.pair_bounds
  rw [abs_le] at hic hid hiia hiib hiii hiva hivb hivc hivd hV ⊢
  unfold OtherValues.sum
  constructor
  · linarith only [hknown.1, hic.1, hid.1, hiia.1, hiib.1, hiic.1, hiii.1, hiva.1, hivb.1,
      hivc.1, hivd.1, hV.1]
  · linarith only [hknown.2, hic.2, hid.2, hiia.2, hiib.2, hiic.2, hiii.2, hiva.2, hivb.2,
      hivc.2, hivd.2, hV.2]

/-- Given the separate group coefficients, existence of a group V coefficient and the stated
decimal bounds, the order-nine Pauli coefficient exists, is unique among all order-nine
coefficients, and lies in the interval. The groups account for the 891 surviving bare diagrams
and their counterterm contributions in electron-only QED. -/
theorem existsUnique_orderNine_sum_of {v : OtherValues} (hv : v.Holds)
    (hic : |v.ic - 0.0111309139875173888309565009205701481234460640064101| ≤ 1 / 10 ^ 51)
    (hid : |v.id - 0.049513202559526235110472234651204851710453970905483753987023| ≤
      2 / 10 ^ 60)
    (hiib : |v.iib - (-0.027675227696748088219826119099300416292261147)| ≤ 1 / 10 ^ 44)
    (hiii : |v.iii - 1.4176872207118167212896498494741339359777867083841036| ≤ 1 / 10 ^ 50)
    (hiva : |v.iva - 0.5988420720314218204646495132017477278361449958473783923| ≤ 1 / 10 ^ 50)
    (hivb : |v.ivb - 0.8222844858110343467198940487995984226061548580473461053| ≤ 1 / 10 ^ 50)
    (hivc : |v.ivc - (-1.1388228764599745055631544311811117074240321807173871074)| ≤
      1 / 10 ^ 50)
    (hivd : |v.ivd - (-0.9906072608645523150411824758677619502137030203763828220)| ≤
      1 / 10 ^ 50)
    (hVex : ∃ a, IsGroupVCoefficient a)
    (hV : ∀ a, IsGroupVCoefficient a →
      |a - (-2.176866027739540077443259355895893938670255434563835178860934744602)| ≤
      1 / 10 ^ 50) :
    (∃! A, IsOrderNineCoefficient A) ∧
    ∀ A, IsOrderNineCoefficient A →
      |A - (-1.9122457649264455741526471674398300088200)| ≤ 987060001 / 10 ^ 40 := by
  obtain ⟨a, ha⟩ := hVex
  have hA := isOrderNineCoefficient_add hv ha
  have hu (A : ℝ) (h : IsOrderNineCoefficient A) : A = v.sum + a :=
    OrderNine.unique (isOrderNineCoefficient_iff_target.1 h)
      (isOrderNineCoefficient_iff_target.1 hA)
  refine ⟨⟨_, hA, hu⟩, fun A h => ?_⟩
  rw [hu A h]
  exact wholeSum_bound_of hv hic hid hiib hiii hiva hivb hivc hivd (hV a ha)

end QED.FourLoop.GroupV

end
