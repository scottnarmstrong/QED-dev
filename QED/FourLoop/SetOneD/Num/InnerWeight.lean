/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Statement
public import QED.FourLoop.SetOneD.Num.TableWords
public import QED.FourLoop.SetOneD.InnerTerms

/-!
# The weights of the inner loops in the dimension `d`

A subtraction term of a table is a weight, which depends on the parameters of the photons and of
the electron lines of an inner loop, times a loop in the remaining lines. This file has the weights
in the dimension `d`; at `d = 4` they are those of `InnerForm`, `InnerTerms` and `InnerRatio`. Each
is a power `-d / 2` of the determinant of the inner loop times a rational function.

* `vertexWeight`, `waveWeight`, `markWeight`: inner loops with one photon.
* `crossedMark`, `nestedMark`, `subMark` and their parts: self-energies with two photons, in front
  of the loop with one mass insertion.
* `endVertex`, `midVertex`, `outerVertex`, `innerVertex`, `selfVertex`: vertices with two photons.
* `rhoInt`: the function `ρ` of `Subtraction` as an integral of these weights; `rho`: the same
  function in closed form, as a statement `RhoClosed`.
* `ShiftTwoValue`: the value of the integral of the second mass counterterm, as a statement.
* `TermsIntegrable`: the single terms of the tables are integrable below `d = 4`, as a statement.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.ChainProof.SetEThree (posT)
open QED.FourLoop.Nested (quadrant)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (crossedDet nestedDet classTable only)

noncomputable section

variable (d : ℝ)

/-! ### Inner loops with one photon -/

/-- The weight of a vertex: `t` is the photon parameter, `x` the sum of the two inner lines. -/
def vertexWeight (t x : ℝ) : ℝ := (t + x) ^ (-d / 2) * ((d - 2) ^ 2 / 2 / (t + x))

/-- The part of the weight of a self-energy with the inner line `x` that is a derivative of the
remaining loop. -/
def waveWeight (t x : ℝ) : ℝ := (t + x) ^ (-d / 2) * ((d - 2) * t / (t + x))

/-- The weight of a self-energy with the inner line `x` in front of the mass insertion. -/
def markWeight (t x : ℝ) : ℝ := -d * (t + x) ^ (-d / 2) + waveWeight d t x

/-- The weight of an inner loop around a mass insertion: `x` is the sum of the two inner lines. -/
def insideWeight (t x : ℝ) : ℝ := (t + x) ^ (-d / 2) * (d ^ 2 / 2 / (t + x))

/-! ### Inner loops with two photons -/

/-- The part of the weight of a self-energy with crossed photons that is a derivative of the
remaining loop. -/
def crossedWave (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  crossedDet a b x ^ (-d / 2) * (-((d - 2) / 2) * ((d - 2) ^ 2 * (a ^ 2 * (x 1 + x 2) +
    b ^ 2 * (x 0 + x 1) + (a + b) * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
    a * b * (a + b + x 0 + x 2)) + (d ^ 2 - 10 * d + 8) * (a * b * x 1) +
    d * (d + 2) * (x 0 * x 1 * x 2)) / crossedDet a b x ^ 2)

/-- The weight of a self-energy with crossed photons in front of the mass insertion. -/
def crossedMark (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  crossedDet a b x ^ (-d / 2) * (d / 2 * ((d - 2) ^ 2 * (a + b + x 0 + x 2) +
    (d ^ 2 - 6 * d + 4) * x 1) / crossedDet a b x) + crossedWave d a b x

/-- The part of the weight of a self-energy with nested photons that is a derivative of the
remaining loop. -/
def nestedWave (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  nestedDet a b x ^ (-d / 2) *
    ((d - 2) ^ 2 * (d + 2) / 2 * (a * b * (b + x 1)) / nestedDet a b x ^ 2)

/-- The weight of a self-energy with nested photons in front of the mass insertion. -/
def nestedMark (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  nestedDet a b x ^ (-d / 2) * (d ^ 2 / 2 * ((4 - d) * b + d * x 1) / nestedDet a b x) +
    nestedWave d a b x

/-- The part of the weight of a self-energy with the photon `a` around a self-energy with the photon
`b`, from the subtraction of the latter, that is a derivative of the remaining loop: `w` is the sum
of the outer lines, `y` the inner line. -/
def subWave (a b w y : ℝ) : ℝ := ((a + w) * (b + y)) ^ (-d / 2) *
  (-((d - 2) ^ 2 * (d + 2) / 2) * (a * b) / ((a + w) ^ 2 * (b + y)))

/-- The weight of the same self-energy in front of the mass insertion. -/
def subMark (a b w y : ℝ) : ℝ := ((a + w) * (b + y)) ^ (-d / 2) *
  (-(d ^ 2 / 2) * ((4 - d) * b + d * y) / ((a + w) * (b + y))) + subWave d a b w y

/-- The weight of a vertex on an end line of a self-energy with crossed photons. The line with the
vertex is `x 0`, the sum of its two parts. -/
def endVertex (a b : ℝ) (x : Fin 3 → ℝ) : ℝ := crossedDet a b x ^ (-d / 2) *
  (-((d - 2) / 4) * ((d - 2) ^ 3 * (a * b + a * (x 1 + x 2) + b * x 0 + x 0 * x 1 + x 0 * x 2) -
    2 * (d ^ 2 - 10 * d + 8) * (x 1 * (b + x 2))) / crossedDet a b x ^ 2)

/-- The weight of a vertex on the middle line of a self-energy with crossed photons. -/
def midVertex (a b : ℝ) (x : Fin 3 → ℝ) : ℝ := crossedDet a b x ^ (-d / 2) *
  (-((d - 2) / 4) * ((d ^ 3 - 12 * d ^ 2 + 28 * d - 16) * (x 1 * (a + b + x 0 + x 2)) -
    (6 * d ^ 2 - 36 * d + 32) * ((a + x 0) * (b + x 2))) / crossedDet a b x ^ 2)

/-- The determinant of nested photons by the sum `w` of the outer lines and the inner line `y`. -/
def ringDet (a b w y : ℝ) : ℝ := (a + w + y) * (b + y) - y ^ 2

/-- The weight of a vertex on an outer line of a self-energy with nested photons: `w` is the sum of
the outer lines, `y` the inner line. -/
def outerVertex (a b w y : ℝ) : ℝ := ringDet a b w y ^ (-d / 2) *
  ((d - 2) ^ 3 * (d + 2) / 4 * (b * (b + y)) / ringDet a b w y ^ 2)

/-- The weight of a vertex on the inner line of a self-energy with nested photons. -/
def innerVertex (a b w y : ℝ) : ℝ := ringDet a b w y ^ (-d / 2) *
  (-((d - 2) ^ 2 / 4) * ((d - 2) ^ 2 * (a * b + (a + b) * y + b * w + w * y) +
    d * (d + 2) * b ^ 2) / ringDet a b w y ^ 2)

/-- The weight of a vertex on an outer line of a self-energy with nested photons, from the
subtraction of the inner self-energy. -/
def selfVertex (a b w y : ℝ) : ℝ := ((a + w) * (b + y)) ^ (-d / 2) *
  (-((d - 2) ^ 3 * (d + 2) / 4) * b / ((a + w) ^ 2 * (b + y)))

/-! ### The function `ρ` -/

/-- The integral over the lines of the weights of the self-energies with both photons in front of
the mass insertion, with the subtraction of the inner self-energy. -/
def markTotal (a b : ℝ) : ℝ := ∫ x in posT 3,
  (crossedMark d a b x + nestedMark d a b x + subMark d a b (x 0 + x 2) (x 1))

/-- **The function `ρ` as an integral**: the first summand comes from the inner loops with both
photons, the second from the products of two inner loops with one photon. -/
def rhoInt : ℝ :=
  -(1 / 16) * (∫ t in quadrant, Real.exp (-(t.1 + t.2)) * markTotal d t.1 t.2) / loopGamma d ^ 2 -
    shiftAt d * ((d - 2) / (d * (4 - d)))

/-- The quotient of factors `Γ` in the closed form of `ρ`. -/
def gammaRatio : ℝ := Real.Gamma (d / 2) * Real.Gamma (5 - d) / Real.Gamma (3 - d / 2)

/-- **The function `ρ` in closed form.** -/
def rho : ℝ := 4 * (2 * d ^ 2 - 11 * d + 13) / (d * (4 - d) ^ 2 * (d - 3) * (d - 2) ^ 2) -
  gammaRatio d * ((d - 5) * (d ^ 2 - d + 2) / (2 * d * (4 - d) ^ 2 * (d - 3) * (d - 2)))

/-- The closed form of `ρ`, as a statement. -/
def RhoClosed : Prop := ∀ d ∈ Dims, rhoInt d = rho d

/-- **The integral of the second mass counterterm without its singular parts**, as a statement. -/
def ShiftTwoValue : Prop := shiftTwoInt = 13 / 32 - 37 * Real.pi ^ 2 / 96 +
  Real.pi ^ 2 * Real.log 2 / 2 - 3 * (riemannZeta 3).re / 4

/-- **The single terms of the tables are integrable below `d = 4`**, as a statement. -/
def TermsIntegrable (M : List (Letter 1) → Data) : Prop := ∀ d ∈ Dims, ∀ s, 0 < s →
  (∀ i k, IntegrableOn (pieceAt (only (classTable i) k) d s) (posT 8)) ∧
    ∀ l ∈ loopWords 1 1, ∀ k, IntegrableOn (pieceAt (only (M l) k) d s) (posT 6)

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
