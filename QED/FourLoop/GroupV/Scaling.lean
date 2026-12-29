/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetCoefficient

/-!
# Hard and soft photons at a common scale

The photons of a set `S` become hard or soft at the same rate `τ`: their parameters are multiplied
by `τ ^ 2` or divided by it (`rescaledTimes`). A series of the photon parameters is taken at this
scale and multiplied by the power of the scale that is removed in dimension `d` (`rescaledSeries`).
-/

@[expose] public section

open QED.WickModel
open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-- **The photon parameters at a scale `τ`**: those of the photons of `S` are multiplied by `τ ^ 2`
for hard photons and divided by `τ ^ 2` for soft photons. -/
def rescaledTimes (hard : Bool) (S : Finset Photon) (τ : ℝ) (t : Times) : Times :=
  fun i => if i ∈ S then if hard then t i * τ ^ 2 else t i / τ ^ 2 else t i

/-- The power of the scale that is removed: `τ ^ (d - 4)` for each hard photon of `S` in `T`, and
`τ ^ (4 - d)` for each soft photon. -/
def scaleWeight (hard : Bool) (d τ : ℝ) (S T : Finset Photon) : ℝ :=
  τ ^ (((S ∩ T).card : ℝ) * (if hard then d - 4 else 4 - d))

/-- **A series with the photons of `S` at the scale `τ`**, times the power of the scale. -/
def rescaledSeries (hard : Bool) (d : ℝ) (t : Times) (S : Finset Photon) (f : Times → Series)
    (τ : ℝ) : Series := fun T =>
  (scaleWeight hard d τ S T : ℂ) * f (rescaledTimes hard S τ t) T

/-- The part of a series without the photons of `S`. -/
def Series.awayFrom (S : Finset Photon) (a : Series) : Series :=
  fun T => if Disjoint T S then a T else 0

end

end QED.FourLoop.GroupV

end
