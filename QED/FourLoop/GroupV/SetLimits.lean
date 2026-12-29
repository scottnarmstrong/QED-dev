/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.ValueTable
public import QED.FourLoop.GroupV.Words
import QED.FourLoop.GroupV.Agreement
import QED.FourLoop.GroupV.FaceBound
import QED.FourLoop.GroupV.HardLimit.HardLimit
import QED.FourLoop.GroupV.SoftLimit.Stages

/-!
# The coefficient of each set of group V as a limit in the dimension

The renormalized moments of the photon words vanish when photons become hard or soft at the same
rate. So the density of each of the six sets has an integrable bound that is the same in all
dimensions near four (`isDominated_wickWords`), and photon mass and cutoff can be removed. The
result is `ValueTable.Agrees.setCoefficient`: with a table of dimensionally regularized integrals
that agrees with the words of the set, the coefficient of the set exists, and it is the limit of
the table for `d → 4`.
-/

public section

open Complex Filter Topology
open QED.DimReg (irrNearNeg)
open QED.FourLoop.SetThree.Num (toFour toFour_dims)

namespace QED.FourLoop.GroupV

open Word

/-- **The density of each of the six sets has an integrable bound** that is the same in all
dimensions of the band. There is no premise about hard or soft photons. -/
theorem isDominated_wickWords (s : SetIndex) : IsDominated wickWords s :=
  isDominated_of_vanishesAtFaces fun c _ _ hd hard => match hard with
    | true => vanishesAtFaces_hard c hd
    | false => SoftLimit.vanishesAtFaces_soft c hd.1

/-- The variable `ε = (4 - d) / 2` tends to zero through the values with irrational dimension. -/
private theorem tendsto_half_sub :
    Tendsto (fun d : ℝ => (((4 - d) / 2 : ℝ) : ℂ)) toFour irrNearNeg := by
  refine tendsto_map.comp (tendsto_nhdsWithin_iff.2 ⟨?_, toFour_dims.mono fun d h =>
    ⟨by linarith [h.1], by rw [show 4 - 2 * ((4 - d) / 2) = d by ring]; exact h.2.2⟩⟩)
  exact (Continuous.tendsto' (by fun_prop) 4 0 (by norm_num)).mono_left nhdsWithin_le_nhds

/-- **The coefficient of each of the six sets as a limit in the dimension.** Let `P` be a finite
table of dimensionally regularized integrals that agrees with the photon words of the set `s`. Then
the coefficient of `s`, which is defined in four dimensions with a photon mass and a cutoff, exists,
and it is `A` exactly if the value of the table converges to `A` for `d → 4`. -/
theorem ValueTable.Agrees.setCoefficient {s : SetIndex} {P : ValueTable}
    (hP : P.Agrees wickWords s) :
    (∃ A : ℝ, IsGroupVSetCoefficient s A) ∧
      ∀ A : ℝ, IsGroupVSetCoefficient s A ↔ Tendsto P.sum toFour (𝓝 (A : ℂ)) := by
  have hdom := isDominated_wickWords s
  have hiff := hP.isGroupVSetCoefficient_iff hdom
    (reference_agrees_wickWords.density_and_regulatedValue s).1 EventuallyEq.rfl
  refine ⟨⟨(limitValue wickWords s).re, (hiff _).mpr ?_⟩, hiff⟩
  have hreal : ((limitValue wickWords s).re : ℂ) = limitValue wickWords s :=
    Complex.ext rfl (im_integral_density wickWords_isReal s).symm
  rw [hreal]
  refine ((hP.tendsto_sum hdom).comp tendsto_half_sub).congr fun d => ?_
  rw [Function.comp_apply]
  congr 1
  simp [sub_re, mul_re]
  ring

end QED.FourLoop.GroupV
