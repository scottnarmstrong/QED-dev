/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronForm

/-!
# The loops at zero external momentum and their subtraction

The integrands in the electron parameters are polynomials of degree at most three in the squared
external momentum `z`, times the exponential of a multiple of `z`. This file defines their
coefficients, the derivative at `z = 0`, and the rest of second order. It defines the following
statements.

* `VanishStatement`: the loops vanish at zero external momentum (`vanishStatement`,
  ElectronVanish.lean);
* `ExpansionStatement`: an integral of such integrands has the expected second derivative in the
  external momentum at zero, and the rest is the integral of the rests (`expansionStatement`,
  ElectronExpand.lean);
* `TwoPhotonExpansion`: the loops with two photons satisfy the hypotheses of the second statement
  (`twoPhotonExpansion`, ElectronSubtract.lean);
* `SubtractedStatement`: the loops with two photons minus their term of second order are one
  absolutely convergent integral over the parameters of the six electron lines
  (`subtractedStatement`, ElectronSubtract.lean).
-/

@[expose] public section

open MeasureTheory QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Zero external momentum -/

/-- **The loops vanish at zero external momentum**, as a statement. It is proved as
`vanishStatement` in ElectronVanish.lean. -/
def VanishStatement : Prop :=
  ∀ X : Params, Regulated X → ∀ n r : ℕ, (n, r) ∈ [(2, 0), (1, 1), (0, 1), (0, 2)] →
    ∀ t : Fin n → ℝ, (∀ i, 0 < t i) → loopTensor X n r t 0 = 0

/-! ### Exponentials times polynomials -/

/-- The polynomial with the coefficients `q` times `exp (-z r)`. -/
def expCurve (r : ℝ) (q : Fin 4 → ℝ) (z : ℝ) : ℝ := Real.exp (-(z * r)) * ∑ k, q k * z ^ (k : ℕ)

/-- The derivative of `expCurve` at `z = 0`. -/
def expSlope (r : ℝ) (q : Fin 4 → ℝ) : ℝ := q 1 - r * q 0

/-- `expCurve` without its value and its term of first order at `z = 0`. Every term is of second
order in `z`. -/
def expRest (r : ℝ) (q : Fin 4 → ℝ) (z : ℝ) : ℝ :=
  (Real.exp (-(z * r)) - 1 + z * r) * q 0 + z * (Real.exp (-(z * r)) - 1) * q 1 +
    Real.exp (-(z * r)) * (z ^ 2 * q 2 + z ^ 3 * q 3)

section General

variable {ι A : Type} [Fintype ι] [MeasurableSpace A]

/-- The function `T` of the external momentum `κ` is a finite sum of integrals of `expCurve` at
`z = κ ^ 2`, for `κ ≠ 0`, and it is continuous at zero. The coefficients, and their products with
the rates `r`, are integrable, and the rates are not negative. -/
structure Expansion (μ : Measure A) (T : ℝ → ℝ) (r : ι → A → ℝ) (q : ι → Fin 4 → A → ℝ) :
    Prop where
  meas : ∀ i, AEStronglyMeasurable (r i) μ
  nonneg : ∀ i, ∀ᵐ α ∂μ, 0 ≤ r i α
  coeff : ∀ i k, Integrable (q i k) μ
  slope : ∀ i k, Integrable (fun α => r i α * q i k α) μ
  value : ∀ κ, κ ≠ 0 → T κ = ∑ i, ∫ α, expCurve (r i α) (fun k => q i k α) (κ ^ 2) ∂μ
  cont : ContinuousAt T 0

end General

/-- **The second derivative at zero external momentum and the rest**, as a statement. Half the
second derivative in `κ` is the derivative in `z = κ ^ 2` at zero, taken from the right, and this
derivative may be taken under the integral. It is proved as `expansionStatement` in
ElectronExpand.lean. -/
def ExpansionStatement : Prop :=
  ∀ (ι A : Type) [Fintype ι] [MeasurableSpace A] (μ : Measure A) (T : ℝ → ℝ) (r : ι → A → ℝ)
    (q : ι → Fin 4 → A → ℝ), Expansion μ T r q →
    let slope := ∑ i, ∫ α, expSlope (r i α) (fun k => q i k α) ∂μ
    T 0 = ∑ i, ∫ α, q i 0 α ∂μ ∧
    HasDerivWithinAt (fun z => ∑ i, ∫ α, expCurve (r i α) (fun k => q i k α) z ∂μ) slope
      (Set.Ici 0) 0 ∧
    iteratedDeriv 2 T 0 / 2 = slope ∧
    ∀ κ, (∀ i, Integrable (fun α => expRest (r i α) (fun k => q i k α) (κ ^ 2)) μ) ∧
      T κ - T 0 - κ ^ 2 * (iteratedDeriv 2 T 0 / 2) =
        ∑ i, ∫ α, expRest (r i α) (fun k => q i k α) (κ ^ 2) ∂μ

/-! ### The coefficients of the Gaussian means -/

section Means

variable (c : Fin 9 → Fin 9 → ℝ) (m : Fin 9 → ℝ)

/-- The part of `linkTwo` without `z`. -/
def linkFree (p q : Fin 9 × Fin 9) : ℝ := 4 * (c p.1 q.1 * c p.2 q.2 + c p.1 q.2 * c p.2 q.1)

/-- The coefficient of `z` in `linkTwo`. -/
def linkMean (p q : Fin 9 × Fin 9) : ℝ :=
  c p.1 q.1 * (m p.2 * m q.2) + c p.1 q.2 * (m p.2 * m q.1) +
    c p.2 q.1 * (m p.1 * m q.2) + c p.2 q.2 * (m p.1 * m q.1)

/-- The coefficients of `pairMean` as a polynomial in the squared external momentum. -/
def pairCoeff : List (Fin 9 × Fin 9) → Fin 4 → ℝ
  | [] => ![1, 0, 0, 0]
  | [p] => ![4 * c p.1 p.2, m p.1 * m p.2, 0, 0]
  | [p, q] =>
      let a := 4 * c p.1 p.2
      let b := 4 * c q.1 q.2
      let a' := m p.1 * m p.2
      let b' := m q.1 * m q.2
      ![a * b + linkFree c p q, a * b' + a' * b + linkMean c m p q, a' * b', 0]
  | [p, q, s] =>
      let a := 4 * c p.1 p.2
      let b := 4 * c q.1 q.2
      let d := 4 * c s.1 s.2
      let a' := m p.1 * m p.2
      let b' := m q.1 * m q.2
      let d' := m s.1 * m s.2
      ![a * b * d + linkFree c p q * d + linkFree c p s * b + linkFree c q s * a +
          4 * circle c p q s,
        a * b * d' + a * b' * d + a' * b * d + (linkFree c p q * d' + linkMean c m p q * d) +
          (linkFree c p s * b' + linkMean c m p s * b) +
          (linkFree c q s * a' + linkMean c m q s * a) +
          (chain c m p q s + chain c m q p s + chain c m p s q),
        a * b' * d' + a' * b * d' + a' * b' * d + linkMean c m p q * d' + linkMean c m p s * b' +
          linkMean c m q s * a',
        a' * b' * d']
  | _ => 0

end Means

/-! ### The loops with two photons -/

/-- The coefficient of `rad` for the word `l`: the rate in the squared external momentum. -/
def wordRate (l : List (Letter 2)) (t : Fin 2 → ℝ) (α : Fin 6 → ℝ) : ℝ :=
  rad (lineRow l) (lineExt l) (lineParam t α)

/-- The coefficients of `wordDensity` in the squared external momentum, without the exponential of
the external momentum. -/
def wordCoeff (l : List (Letter 2)) (t : Fin 2 → ℝ) (α : Fin 6 → ℝ) (k : Fin 4) : ℝ :=
  let β := lineParam t α
  (gU (lineRow l) β)⁻¹ ^ 2 * Real.exp (-∑ i, α i) *
    tableSum l fun P => pairCoeff (cov (lineRow l) β) (mean (lineRow l) (lineExt l) β) P k

/-- The derivative of the density of the word `l` in the squared external momentum at zero, at
electron mass one. -/
def wordSlope (l : List (Letter 2)) (t : Fin 2 → ℝ) (α : Fin 6 → ℝ) : ℝ :=
  expSlope (wordRate l t α) (wordCoeff l t α)

/-- The density of the word `l` at the squared external momentum `z` without its terms of order zero
and one in `z`, at electron mass one. -/
def wordRest (l : List (Letter 2)) (t : Fin 2 → ℝ) (z : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  expRest (wordRate l t α) (wordCoeff l t α) z

/-- The flavours and the words with two photons. -/
abbrev TwoIndex : Type := Fields × {l // l ∈ loopWords 2 0}

/-- The rates of the loops with two photons. -/
def twoRate (X : Params) (t : Fin 2 → ℝ) (i : TwoIndex) (α : Fin 6 → ℝ) : ℝ :=
  wordRate i.2 (fun j => relMass X i.1 ^ 2 * t j) α / relMass X i.1 ^ 2

/-- The coefficients of the loops with two photons. -/
def twoCoeff (X : Params) (t : Fin 2 → ℝ) (i : TwoIndex) (k : Fin 4) (α : Fin 6 → ℝ) : ℝ :=
  (flavors X).coeff i.1 * relMass X i.1 ^ 6 / 96 *
    (wordCoeff i.2 (fun j => relMass X i.1 ^ 2 * t j) α k / (relMass X i.1 ^ 2) ^ (k : ℕ))

/-- **The loops with two photons have an expansion**, as a statement. It is proved as
`twoPhotonExpansion` in ElectronSubtract.lean. -/
def TwoPhotonExpansion : Prop :=
  ∀ X : Params, Regulated X → ∀ t : Fin 2 → ℝ, (∀ i, 0 < t i) →
    Expansion (volume.restrict (posT 6)) (loopTensor X 2 0 t) (twoRate X t) (twoCoeff X t)

/-- The integrand of half the second derivative of the loops with two photons at zero external
momentum. -/
def twoSlope (X : Params) (t : Fin 2 → ℝ) (α : Fin 6 → ℝ) : ℝ :=
  ∑ f, (flavors X).coeff f * relMass X f ^ 4 *
    (1 / 96 * ∑ l ∈ loopWords 2 0, wordSlope l (fun j => relMass X f ^ 2 * t j) α)

/-- The integrand of the loops with two photons without their term of second order in the external
momentum `κ`. -/
def twoRest (X : Params) (t : Fin 2 → ℝ) (κ : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  ∑ f, (flavors X).coeff f * relMass X f ^ 6 * (1 / 96 * ∑ l ∈ loopWords 2 0,
    wordRest l (fun j => relMass X f ^ 2 * t j) ((κ / relMass X f) ^ 2) α)

/-- **The subtracted loops with two photons as one integral over the parameters of the electron
lines**, as a statement. It is proved as `subtractedStatement` in ElectronSubtract.lean. -/
def SubtractedStatement : Prop :=
  ∀ X : Params, Regulated X → ∀ t : Fin 2 → ℝ, (∀ i, 0 < t i) →
    IntegrableOn (twoSlope X t) (posT 6) ∧
    iteratedDeriv 2 (loopTensor X 2 0 t) 0 / 2 = ∫ α in posT 6, twoSlope X t α ∧
    ∀ κ, IntegrableOn (twoRest X t κ) (posT 6) ∧
      loopTensor X 2 0 t κ - κ ^ 2 * (iteratedDeriv 2 (loopTensor X 2 0 t) 0 / 2) =
        ∫ α in posT 6, twoRest X t κ α

end

end QED.FourLoop.QuenchedLoop.Electron
end
