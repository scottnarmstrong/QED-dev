/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkCoefficient
public import QED.FourLoop.LoopB.LinkFinal

/-!
# Group IV(b): the coefficient as a limit of values in dimensional regularization

`bareAt d M` is a finite combination of values of integrals in the dimension `d`, with the momentum
of the electron on its mass shell, for the mass `M` of the closed loop in units of the mass of the
electron. The limit `toFour` is the limit `d → 4` through the irrational dimensions `d > 4`.

* `tendsto_bareAt`: for `M > 1 / 2` it tends to `loopValue M`, jointly in the dimension and in the
  mass;
* `coefficient_IVb_iff_limit`: **the coefficient of the group is the limit of `bareAt d 1`**.
-/

@[expose] public section

open Filter Topology QED.DimReg
open QED.FourLoop.SetThree.Num (toFour)
open QED.OrderNine QED.OrderNine.Campaign

namespace QED.FourLoop.LoopB.Link

/-- **The combination of values tends to the function of the loop mass.** -/
theorem tendsto_bareAt {M : ℝ} (hM : 1 / 2 < M) :
    Tendsto (fun z : ℝ × ℝ => bareAt z.1 z.2) (toFour ×ˢ 𝓝 M) (𝓝 (loopValue M : ℂ)) :=
  loopValue_eq hM ▸ tendsto_bareAt_integral hM

/-- **The coefficient of the group** is the limit of the combination of values at the loop mass
`1`. -/
theorem coefficient_IVb_iff_limit {A : ℝ} :
    IsOrderNineLimit (fun C g => IsSetIVb C g) A ↔
      Tendsto (fun d : ℝ => bareAt d 1) toFour (𝓝 (A : ℂ)) := by
  have h : Tendsto (fun d : ℝ => bareAt d 1) toFour (𝓝 (a1EightSetIVb : ℂ)) := by
    have h1 := tendsto_one (tendsto_bareAt (M := 1) (by norm_num))
    rwa [loopValue_one] at h1
  rw [coefficient_IVb_iff]
  exact ⟨fun h1 => h1 ▸ h, fun h1 => Complex.ofReal_injective (tendsto_nhds_unique h1 h)⟩

end QED.FourLoop.LoopB.Link

end
