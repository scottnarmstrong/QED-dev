/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussForm
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Four loop momenta and one external momentum in `d > 4` dimensions

The scalar products of four loop momenta in `d` dimensions with each other and with an external
momentum `p`, `p² = -1`, have the same distribution as those of four momenta with four components,
if one of them, with the number `j`, has one more component `t > 0`, and the measure has the
density `density d j`. For `d → 4` the density in `t` becomes a point mass at `t = 0`.

* `Point`, `density`, `norming`, `dimMeasure`: the points and the measure. The factor is fixed by
  the Gaussian function;
* `gramAt`: the scalar products. The energies may be moved to complex values by a function `σ` of
  the spatial parts;
* `pathShiftOn`: the shift for which lines on the mass shell have positive real parts;
* `GaussForm.lineAt`: the value of a variable of a `GaussForm` at given scalar products.

These are definitions only.
-/

@[expose] public section

open MeasureTheory Matrix Set

namespace QED.DimReg

/-- Four momenta with four components, and one more component. -/
abbrev Point := (Fin 4 → Fin 4 → ℝ) × ℝ

/-- The spatial parts of the momenta. -/
def spatial (k : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 3 → ℝ := fun i b => k i b.succ

/-- The density without its factor: the power `d - 4` of the determinant of the spatial parts of
the momenta other than `j`, and a power of the component `t`. -/
noncomputable def density (d : ℝ) (j : Fin 4) (x : Point) : ℝ :=
  |(of fun a : Fin 3 => spatial x.1 (j.succAbove a)).det| ^ (d - 4) * x.2 ^ (d - 5)

/-- The measure on the points with `t > 0`. -/
noncomputable def halfSpace : Measure Point := volume.prod (volume.restrict (Ioi 0))

/-- The factor: with it the integral of `exp (-(k₀² + k₁² + k₂² + k₃²))` is `1`. -/
noncomputable def norming (d : ℝ) (j : Fin 4) : ℝ :=
  (∫ x, density d j x * Real.exp (-(∑ i, ∑ μ, x.1 i μ ^ 2 + x.2 ^ 2)) ∂halfSpace)⁻¹

/-- **The measure of four loop momenta in `d` dimensions**, divided by `π ^ (2 d)`. -/
noncomputable def dimMeasure (d : ℝ) (j : Fin 4) : Measure Point :=
  halfSpace.withDensity fun x => ENNReal.ofReal (norming d j * density d j x)

/-- The five momenta; the last one is the external momentum `(-i, 0, 0, 0)`. The energy of the
momentum `i` is moved by `-i σ`. -/
noncomputable def momAt (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (j : Fin 4) (x : Point) :
    Fin 5 → Fin 5 → ℂ :=
  Fin.snoc (α := fun _ => Fin 5 → ℂ)
    (fun i => Fin.snoc (α := fun _ => ℂ)
      (Fin.cons (α := fun _ => ℂ) ((x.1 i 0 : ℂ) - Complex.I * σ (spatial x.1) i)
        fun b => (x.1 i b.succ : ℂ)) (if i = j then (x.2 : ℂ) else 0))
    ![-Complex.I, 0, 0, 0, 0]

/-- **The scalar products** of the five momenta. -/
noncomputable def gramAt (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (j : Fin 4) (x : Point)
    (a b : Fin 5) : ℂ := ∑ μ, momAt σ j x a μ * momAt σ j x b μ

/-- A shift of the energies of the momenta in `S`, by at most `1 / 2` and at most half the length of
the spatial part. -/
noncomputable def pathShiftOn (S : Finset (Fin 4)) (q : Fin 4 → Fin 3 → ℝ) (i : Fin 4) : ℝ :=
  let r := √(∑ b, q i b ^ 2)
  if i ∈ S then -(r / (2 * (1 + r))) else 0

/-- The value of the variable `h` at the scalar products `G`. -/
noncomputable def GaussForm.lineAt {K : ℕ} (E : GaussForm 4 K) (G : Fin 5 → Fin 5 → ℂ)
    (h : Fin K) : ℂ := ∑ a, ∑ b, (E.B h a b : ℂ) * G a b + E.m h

end QED.DimReg

end
