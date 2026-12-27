/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkLimit
public import QED.FourLoop.LoopC.LinkValue
public import QED.FourLoop.LoopC.MeanMajorant
public import QED.FourLoop.LoopC.PathConv
public import QED.FourLoop.SetFour.OpenGroup
public import QED.FourLoop.SetFour.OpenLineFacts

/-!
# Group IV(c): the coefficient as a limit of values in dimensional regularization

`bareAt d M` is a finite combination of values of integrals in the dimension `d`, with the momentum
of the electron on its mass shell, for the mass `M` of the closed loop in units of the mass of the
electron. The limit `toFour` is the limit `d → 4` through the irrational dimensions `d > 4`.

* `tendsto_bareAt`: for `M > 1 / 2` it tends to `OpenPhoton.massValue M`, jointly in the dimension
  and in the mass;
* `coefficient_IVc_iff_limit`: **the coefficient of the group is the limit of `bareAt d 1`**;
* `exists_abs_massValue_le`: the function of the mass is small for a heavy loop.
-/

@[expose] public section

open Filter Topology QED.DimReg
open QED.FourLoop.SetThree.Num (toFour)
open QED.OrderNine QED.OrderNine.Campaign

namespace QED.FourLoop.LoopC

variable {M : ℝ}

/-- **The combination of values tends to the function of the loop mass.** -/
theorem tendsto_bareAt (hM : 1 / 2 < M) :
    Tendsto (fun z : ℝ × ℝ => bareAt z.1 z.2) (toFour ×ˢ 𝓝 M) (𝓝 (OpenPhoton.massValue M : ℂ)) :=
  massValue_eq hM (fun _ h => (meanBound hM h).integrable_four) ▸
    tendsto_bareAt_of hM (fun _ => meanBound hM) fun _ => pathConv hM

/-- **The coefficient of the group** is the limit of the combination of values at the loop mass
`1`. -/
theorem coefficient_IVc_iff_limit {A : ℝ} :
    IsOrderNineLimit (fun C g => IsSetIVc C g) A ↔
      Tendsto (fun d : ℝ => bareAt d 1) toFour (𝓝 (A : ℂ)) := by
  have h : Tendsto (fun d : ℝ => bareAt d 1) toFour (𝓝 (OpenPhoton.a1EightSetIVc : ℂ)) := by
    have h1 := tendsto_one (tendsto_bareAt (M := 1) (by norm_num))
    rwa [OpenPhoton.massValue_one] at h1
  rw [OpenPhoton.coefficient_IVc_iff]
  exact ⟨fun h1 => h1 ▸ h, fun h1 => Complex.ofReal_injective (tendsto_nhds_unique h1 h)⟩

/-- For a heavy loop the function of the mass is small. -/
theorem exists_abs_massValue_le : ∃ K : ℝ, ∀ M : ℝ, 1 ≤ M →
    |OpenPhoton.massValue M| ≤ K * M ^ (3 / 4 - 1 : ℝ) :=
  OpenPhoton.exists_massValue_le OpenPhoton.lineFacts OpenPhoton.loopFacts (by norm_num)
    (by norm_num) (by norm_num)

end QED.FourLoop.LoopC

end
