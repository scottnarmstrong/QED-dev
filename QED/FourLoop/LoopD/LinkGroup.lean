/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.FourLimit
public import QED.FourLoop.LoopD.ValueLink
public import QED.FourLoop.LoopD.WardLink
public import QED.FourLoop.SetFour.InnerGroup

/-!
# Group IV(d): the coefficient as a limit of values in dimensional regularization

`bareAt d` is a finite combination of values of integrals in the dimension `d`, with the momentum
of the electron on its mass shell and the mass of the electron in the closed loop. The limit
`toFour` is the limit `d → 4` through the irrational dimensions `d > 4`.

* `tendsto_subAt_coefficient`: the combination `subAt d` of the convergent products tends to the
  coefficient;
* `coefficient_IVd_iff_limit_of`: if `subAt d` and `bareU d` have the same value for `d` near `4`,
  then the coefficient of the group is the limit of `bareAt d`. Here `bareU d` is the sum of the
  same eighteen diagrams as `bareAt d`, written with a larger set of lines: for each order of the
  photons the eleven lines of the diagrams together with the three lines `k_j ^ 2 + 1`, which occur
  in `subAt d`;
* `coefficient_IVd_iff_limit`: the coefficient of the group is the limit of `bareAt d`. The equality
  of the values is the theorem `subAt_eq`, so nothing is assumed.

Only the limit of the whole sum is claimed. The single integrals in `bareAt d` may diverge for
`d → 4`. The theorems give no decimals of the coefficient.
-/

public section

open Filter Topology
open QED.FourLoop.SetThree.Num (toFour toFour_dims irr_of_dims)
open QED.OrderNine QED.OrderNine.Campaign
open QED.FourLoop.InnerLight (a1EightSetIVd coefficient_IVd_iff)

namespace QED.FourLoop.LoopD

/-- **The combination of the convergent products tends to the coefficient.** -/
theorem tendsto_subAt_coefficient : Tendsto subAt toFour (𝓝 (a1EightSetIVd : ℂ)) :=
  four_value ▸ tendsto_subAt

/-- **The coefficient of the group** is the limit of the combination of values, if the convergent
products and the eighteen diagrams have the same value near four dimensions. -/
theorem coefficient_IVd_iff_limit_of (h : ∀ᶠ d in toFour, subAt d = bareU d) {A : ℝ} :
    IsOrderNineLimit (fun C g => IsSetIVd C g) A ↔ Tendsto bareAt toFour (𝓝 (A : ℂ)) := by
  have h1 : Tendsto bareAt toFour (𝓝 (a1EightSetIVd : ℂ)) := by
    refine tendsto_subAt_coefficient.congr' ?_
    filter_upwards [h, toFour_dims] with d h2 h3
    rw [h2, bareU_eq_bareAt (irr_of_dims h3) (by linarith [h3.1])]
  rw [coefficient_IVd_iff]
  exact ⟨fun h2 => h2 ▸ h1, fun h2 => Complex.ofReal_injective (tendsto_nhds_unique h2 h1)⟩

/-- **The coefficient of the group is the limit of the combination of values.** A real number is the
coefficient of group IV(d) if and only if `bareAt d` tends to it for `d → 4` through the irrational
dimensions `d > 4`. Only the limit of the whole sum is claimed: single terms of `bareAt d` may
diverge for `d → 4`. The theorem gives no decimals of the coefficient. -/
theorem coefficient_IVd_iff_limit {A : ℝ} :
    IsOrderNineLimit (fun C g => IsSetIVd C g) A ↔ Tendsto bareAt toFour (𝓝 (A : ℂ)) := by
  refine coefficient_IVd_iff_limit_of ?_
  filter_upwards [toFour_dims] with d h
  exact subAt_eq (irr_of_dims h) (by linarith [h.1])

end QED.FourLoop.LoopD

end
