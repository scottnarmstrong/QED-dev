/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Statement
public import QED.FourLoop.SetThree.Num.PoleSquare
public import QED.FourLoop.SetThree.Num.SectorSlope

/-!
# The proposition `Poles` from bounds for the values

`HasPole κ p` says that the value of the label `κ` is `O((d - 4)⁻ᵖ)` for `d → 4` through the
dimensions `Dims`, locally uniformly for `T > 0`. A list of labels with this property has the
property `Poles` of the statement (`poles_of_hasPole`).
-/

@[expose] public section

open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-- **The order of the pole of a label** is at most `p`, locally uniformly for `T > 0`. -/
def HasPole (κ p : ℕ) : Prop :=
  ∀ T₀ : ℝ, 0 < T₀ → (fun x : ℝ × ℝ => prob.value x.1 x.2 κ) =O[toFour ×ˢ 𝓝 T₀]
    fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p

theorem toFour_irr : ∀ᶠ d : ℝ in toFour, Irr d := toFour_dims.mono fun _ h => irr_of_dims h

theorem toFour_le : toFour ≤ 𝓝 4 := nhdsWithin_le_nhds

/-- A label of the sectors 25 and 26 without numerators, from the sectors with squares. -/
theorem hasPole_of_square {κ p : ℕ} (h : squareFits κ = true)
    (h' : ∀ T₀ : ℝ, 0 < T₀ → (fun x : ℝ × ℝ => square.value x.1 x.2 (κ + 6 * 16 ^ 9))
      =O[toFour ×ˢ 𝓝 T₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p) :
    HasPole κ p := fun T₀ hT₀ => by
  refine (h' T₀ hT₀).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [toFour_dims.prod_mk (lt_mem_nhds hT₀)] with x hx
  exact (value_square (irr_of_dims hx.1) (by linarith [hx.1.1]) hx.2 h).symm

/-- **The proposition `Poles`** for a list of labels with their orders. -/
theorem poles_of_hasPole {O : List (ℕ × ℕ)} (h : ∀ u ∈ O, HasPole u.1 u.2) : Poles prob O := by
  intro u hu T₀ hT₀ _
  obtain ⟨C, hC⟩ := (h u hu T₀ hT₀).bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, toFour_pos T₀] with x h1 h2
  have h3 : ‖(((x.1 : ℂ) - 4)⁻¹) ^ u.2‖ = (x.1 - 4) ^ (-(u.2 : ℤ)) := by
    rw [norm_pow, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h2, zpow_neg, zpow_natCast, inv_pow]
  rw [h3] at h1
  exact (Complex.abs_re_le_norm _).trans h1

end QED.FourLoop.SetThree.Num

end
