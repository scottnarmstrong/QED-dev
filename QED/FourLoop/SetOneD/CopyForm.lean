/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronPieceBound
public import QED.FourLoop.SetOneD.TraceMassOne

/-!
# The electron and its Pauli-Villars copies: definitions and statements

The density of the polarization with a single closed loop is a sum over the electron and its two
Pauli-Villars copies. A copy has the mass counterterms of the electron, so with parameters in units
of the mass of the copy its density `copyDensity x` still depends on the squared mass `x`, through
the counterterms. At `x = 1` it is the density of the electron.

* `SplitFlavours`: the density is the sum over the flavours of `copyDensity`;
* `Remainders`: the bounds that are needed, all at electron mass one. The parts of the loops that
  are singular at small photon parameters are written with `singular` and with a function `φ` of the
  ratio of the two photon parameters;
* `CopyIntegral`: then the integral of `copyDensity x` over the photon parameters is a polynomial
  of degree two in `log x`;
* `ParameterGoal`, `FlavourGoal`: then `ParameterStatement` and `FlavourStatement` hold.

These are statements. `SplitFlavours` is proved in CopySplit.lean, `CopyIntegral` in
CopyIntegral.lean, and `ParameterGoal` and `FlavourGoal` in CopyTheorem.lean. `Remainders` is
derived in CopyRemainders.lean from statements on the tables. Bounds for each choice of the
regulators, as in `Electron.Dominated`, give `ParameterStatement`. For the limit without fermion
regulators they are not enough: there the masses of the copies tend to infinity with weights that
need not be bounded, and the bounds have to be uniform in the masses and to include a derivative.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT)
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Copies

noncomputable section

/-! ### The loops of one flavour of mass one -/

/-- The loops with two photons, without their terms of order zero and one in the squared external
momentum `s`, divided by `s`, for one flavour of mass one. -/
def twoPart (t : ℝ × ℝ) (s : ℝ) : ℝ :=
  (∫ α in posT 6, 1 / 96 * ∑ l ∈ loopWords 2 0, wordRest l ![t.1, t.2] s α) / s

/-- The loops with one photon and one mass insertion, subtracted in the same way. -/
def onePart (a s : ℝ) : ℝ :=
  (∫ α in posT 5, 1 / 12 * ∑ l ∈ loopWords 1 1,
    expRest (massRate l ![a] α) (massCoeff l ![a] α) s) / s

/-- The loops with `r` mass insertions and no photon, subtracted in the same way. -/
def nonePart (r : ℕ) (s : ℝ) : ℝ :=
  (∫ α in posT (r + 2), (-1) ^ r / 3 * ∑ l ∈ loopWords 0 r,
    expRest (massRate l ![] α) (massCoeff l ![] α) s) / s

/-! ### The density of a copy -/

/-- The first mass counterterm of the electron in the parameters of a copy of squared mass `x`. -/
def shift (x a : ℝ) : ℝ := massOne (a / x) / x

/-- The second mass counterterm of the electron, symmetric in the two photons, in the parameters of
a copy of squared mass `x`. -/
def shiftTwo (x : ℝ) (t : ℝ × ℝ) : ℝ :=
  (massTwo (t.1 / x) (t.2 / x) + massTwo (t.2 / x) (t.1 / x)) / 2 / x ^ 2

/-- **The density of a copy of squared mass `x`** in its own units, with the mass counterterms of
the electron. -/
def copyDensity (x : ℝ) (t : ℝ × ℝ) (s : ℝ) : ℝ :=
  twoPart t s + (shift x t.1 * onePart t.2 s + shift x t.2 * onePart t.1 s) / 2 +
    shiftTwo x t * nonePart 1 s + shift x t.1 * shift x t.2 * nonePart 2 s

/-- **The density as a sum over the flavours**, as a statement. It is proved as `splitFlavours` in
CopySplit.lean. -/
def SplitFlavours : Prop :=
  ∀ X : Params, Regulated X → ∀ t ∈ quadrant, ∀ s, 0 < s → loopDensity X t s =
    ∑ f, (flavors X).coeff f * ((relMass X f ^ 2) ^ 2 *
      copyDensity (relMass X f ^ 2) (relMass X f ^ 2 * t.1, relMass X f ^ 2 * t.2)
        (s / relMass X f ^ 2))

/-! ### The singular parts and the remainders -/

/-- The singular part of the first mass counterterm, with the opposite sign. -/
def singular (a : ℝ) : ℝ := 3 / 4 * (Real.exp (-a) / a)

/-- The first mass counterterm without its singular part, with the opposite sign. -/
def restShift (a : ℝ) : ℝ := -massOne a - singular a

variable (φ : ℝ → ℝ)

/-- The singular part of the second mass counterterm, with a function `φ` of the ratio. -/
def singularTwo (t : ℝ × ℝ) : ℝ :=
  φ (t.1 / t.2) * (Real.exp (-(t.1 + t.2)) / (t.1 * t.2))

/-- The second mass counterterm without its singular parts. -/
def restShiftTwo (t : ℝ × ℝ) : ℝ :=
  (massTwo t.1 t.2 + massTwo t.2 t.1) / 2 - singularTwo φ t -
    (restShift t.1 * singular t.2 + restShift t.2 * singular t.1) / 2

/-- The loops with one photon and one mass insertion without their singular part. -/
def restOne (a s : ℝ) : ℝ := onePart a s - singular a * (2 * nonePart 2 s + nonePart 1 s)

/-- The loops with two photons without their singular parts. -/
def restTwo (t : ℝ × ℝ) (s : ℝ) : ℝ :=
  twoPart t s - (singular t.1 * onePart t.2 s + singular t.2 * onePart t.1 s) / 2 +
    singular t.1 * singular t.2 * nonePart 2 s + singularTwo φ t * nonePart 1 s

/-- **Growth like the square root of `s`, also for the derivative**: `U t s` and `s ∂U/∂s` are at
most `√s h t`, for one integrable function `h`. -/
structure Rooted {T : Type} [MeasurableSpace T] (μ : Measure T) (U : T → ℝ → ℝ) (h : T → ℝ) :
    Prop where
  meas : ∀ s, 0 < s → AEStronglyMeasurable (fun t => U t s) μ
  major : Integrable h μ
  bound : ∀ᵐ t ∂μ, ∀ s, 0 < s → DifferentiableAt ℝ (U t) s ∧ |U t s| ≤ √s * h t ∧
    |s * deriv (U t) s| ≤ √s * h t

/-- **The bounds at electron mass one** that the group theorem needs. -/
structure Remainders (G : ℝ × ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  two : Rooted (volume.restrict quadrant) (restTwo φ) G
  one : Rooted (volume.restrict (Ioi 0)) restOne g
  first : IntegrableOn restShift (Ioi 0)
  second : IntegrableOn (restShiftTwo φ) quadrant
  edge : IntegrableOn (fun r => (φ r - 9 / 32) / r) (Ioi 0)

/-! ### What follows -/

/-- The loops without photons grow at most like `√s`, as a statement. It is proved as
`noneStatement` in CopyNone.lean. -/
def NoneStatement : Prop :=
  ∀ r : ℕ, r = 1 ∨ r = 2 → ∃ C, ∀ s, 0 < s → DifferentiableAt ℝ (nonePart r) s ∧
    |nonePart r s| ≤ C * √s ∧ |s * deriv (nonePart r) s| ≤ C * √s

/-- The electron and the two functions with which `log x` and `(log x) ^ 2` occur. -/
def parts : Fin 3 → ℝ → ℝ :=
  let Γ := ∫ a in Ioi (0 : ℝ), restShift a
  let Ψ := ∫ r in Ioi (0 : ℝ), (φ r - 9 / 32) / r
  let Q := fun s => ∫ a in Ioi (0 : ℝ), restOne a s
  ![fun s => ∫ t in quadrant, copyDensity 1 t s,
    fun s => -(3 / 4) * Q s + 3 / 2 * Γ * nonePart 2 s + (Ψ + 3 / 4 * Γ) * nonePart 1 s,
    fun s => 9 / 16 * nonePart 2 s + 9 / 32 * nonePart 1 s]

/-- **The integral over the photon parameters of a copy**, as a statement: under the bounds
`Remainders` it converges absolutely and is a polynomial of degree two in `log x`. It is proved as
`copyIntegral` in CopyIntegral.lean. -/
def CopyIntegral : Prop :=
  ∀ φ G g, Remainders φ G g → ∀ x, 0 < x → ∀ s, 0 < s →
    IntegrableOn (fun t => copyDensity x t s) quadrant ∧
    ∫ t in quadrant, copyDensity x t s =
      parts φ 0 s + Real.log x * parts φ 1 s + Real.log x ^ 2 * parts φ 2 s

/-- **The photon-parameter form from the bounds**, as a statement. It is proved as `parameterGoal`
in CopyTheorem.lean. -/
def ParameterGoal : Prop := ∀ φ G g, Remainders φ G g → ParameterStatement

/-- **The flavours from the bounds**, as a statement. It is proved as `flavourGoal` in
CopyTheorem.lean. -/
def FlavourGoal : Prop := ∀ φ G g, Remainders φ G g →
  FlavourForm decoupledPol (parts φ) ∧ PowerBound (parts φ)

/-- **The derivative of a piece of a table**, as a statement: the majorant of the table that
`Electron.PieceStatement` uses also bounds the derivative in `s`. It is proved as `pieceSlope` in
CopyOne.lean. -/
def PieceSlope : Prop :=
  ∀ (S : ThreeLoopE.ThmR.Data) (K : ℝ), 0 ≤ K →
    (∀ α : Fin 9 → ℝ, (∀ i, 0 < α i) → ‖S.dens 4 α‖ ≤ K * ThreeLoopE.SetEPC.pMaj (1 / 34) α) →
    ∀ p ∈ allParams 6, ∀ s, 0 < s → DifferentiableAt ℝ (fun s => piece S s p) s ∧
      |piece S s p| ≤ √s * (K * rayMajor 6 (1 / 34) p) ∧
      |s * deriv (fun s => piece S s p) s| ≤ √s * (K * rayMajor 6 (1 / 34) p)

end

end QED.FourLoop.QuenchedLoop.Copies
end
