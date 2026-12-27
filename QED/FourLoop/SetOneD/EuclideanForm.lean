/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Assembly
public import QED.FourLoop.SetOneD.ValueTurn
public import QED.ThreeLoopE.SetECtDens

/-!
# The photon-parameter density of the polarization with a single closed loop

This file defines an explicit density `loopDensity X t s` in the parameters `t = (t₁, t₂)` of the
two inner photons, and states `EuclideanForm`: the regulated polarization is the integral of this
density against the two photon weights. It is proved as `Euclid.euclideanForm` in ShiftValue.lean.

All momenta are Euclidean and measured in units of the electron mass. The closed loop starts at the
vertex where the external momentum enters. The other vertices are given by a word: the vertex where
the momentum leaves, two ends of every inner photon, and insertions of the mass counterterm. An
inner photon of momentum `q` has the factor `exp (-t |q|²)`. The density contains the words with

* two photons,
* one photon and one insertion,
* no photon and one insertion of second order, or two insertions of first order.

The insertions are proportional to the mass of the flavour on the loop, with the relative mass
counterterm of the electron for all three flavours. The vertex and field counterterms are equal and
cancel around the loop, so they do not appear. The sum over the flavours is inside the integral: the
words without photons are integrable only after this sum.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.OrderNine
open QED.ChainProof.RepsIntBB (epC denC numC)
open QED.PowerCounting QED.PowerCounting.Plane
open QED.FourLoop.Nested QED.FourLoop.Turn
open QED.ThreeLoopE
open scoped Real

namespace QED.FourLoop.QuenchedLoop

noncomputable section

/-! ### Words -/

/-- The vertices of the closed loop after the first one, for `n` inner photons: the vertex where
the external momentum leaves, an end of a photon, or a mass insertion. -/
inductive Letter (n : ℕ)
  | leg
  | light (i : Fin n)
  | mass
  deriving DecidableEq

/-- The letters of a loop with `n` photons and `r` mass insertions. -/
def letters (n r : ℕ) : List (Letter n) :=
  Letter.leg :: (List.finRange n).flatMap (fun i => [Letter.light i, Letter.light i]) ++
    List.replicate r Letter.mass

/-- All words with `n` photons and `r` mass insertions. -/
def loopWords (n r : ℕ) : Finset (List (Letter n)) := (letters n r).permutations'.toFinset

/-- With two labelled photons there are 30 words, two for each of the 15 graphs. -/
theorem card_loopWords : (loopWords 2 0).card = 30 ∧ (loopWords 1 1).card = 12 ∧
    (loopWords 0 1).card = 2 ∧ (loopWords 0 2).card = 3 := by
  decide +kernel

/-- The matrix of a vertex, for the polarization indices `ν` of the photons. -/
def letterMatrix {n : ℕ} (ν : Fin n → Fin 4) : Letter n → Matrix (Fin 4) (Fin 4) ℂ
  | .leg => Dirac.gamma 2
  | .light i => Dirac.gamma (ν i)
  | .mass => 1

/-- The momentum on the line after the vertices `l`. A photon adds its momentum between its two
ends, the external momentum `k` flows until the vertex `leg`. -/
def lineAfter {n : ℕ} (x k : Vec) (q : Fin n → Vec) (l : List (Letter n)) : Vec :=
  x + (if Letter.leg ∈ l then 0 else k) + ∑ i, if l.count (.light i) = 1 then q i else 0

/-- The electron propagator of mass `M` at the Euclidean momentum `v`. -/
def euclidLine (M : ℝ) (v : Vec) : Matrix (Fin 4) (Fin 4) ℂ :=
  epC M 0 (point (turnPlane Complex.I) 0 v)

/-- The product of the vertices of a word and of the lines after them; `done` are the vertices
before. -/
def wordProduct {n : ℕ} (M : ℝ) (x k : Vec) (q : Fin n → Vec) (ν : Fin n → Fin 4) :
    List (Letter n) → List (Letter n) → Matrix (Fin 4) (Fin 4) ℂ
  | _, [] => 1
  | done, a :: l => letterMatrix ν a * euclidLine M (lineAfter x k q (done ++ [a])) *
      wordProduct M x k q ν (done ++ [a]) l

/-- The trace of the closed loop, summed over the polarizations of the photons. -/
def wordTrace {n : ℕ} (M : ℝ) (x k : Vec) (q : Fin n → Vec) (l : List (Letter n)) : ℂ :=
  ∑ ν : Fin n → Fin 4, (∏ i, (Minkowski.metric (ν i) (ν i) : ℂ)) *
    (Dirac.gamma 2 * euclidLine M (lineAfter x k q []) * wordProduct M x k q ν [] l).trace

/-! ### The loops with photon parameters -/

/-- The mass of a flavour in units of the electron mass. -/
def relMass (X : Params) (f : Fields) : ℝ := (flavors X).mass f / X.m

/-- The integrand of the loops with `n` photons of parameters `t` and `r` mass insertions, summed
over the flavours and all words. -/
def loopIntegrand (X : Params) (n r : ℕ) (t : Fin n → ℝ) (κ : ℝ) (z : Vec × (Fin n → Vec)) : ℂ :=
  (Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℂ) *
    ∑ f, ((flavors X).coeff f : ℂ) * (-(relMass X f : ℂ)) ^ r *
      ∑ l ∈ loopWords n r, wordTrace (relMass X f) z.1 ![0, κ, 0, 0] z.2 l

/-- The transverse component of the loops with `n` photons and `r` mass insertions at the external
momentum `(0, κ, 0, 0)`, in units of `(α/π) ^ (n + 1)`. -/
def loopTensor (X : Params) (n r : ℕ) (t : Fin n → ℝ) (κ : ℝ) : ℝ :=
  -((n.factorial : ℝ) * (4 * π ^ 2) ^ (n + 1))⁻¹ * (∫ z, loopIntegrand X n r t κ z).re

/-! ### The mass counterterm -/

/-- The relative mass counterterm of the electron at first order, as a density in the photon
parameter, in units of `α/π`. -/
def massOne (a : ℝ) : ℝ := -(ctS₁ 4 a).re / 4

/-- The relative mass counterterm of the electron at second order without closed loops, as a
density in the two photon parameters, in units of `(α/π)²`. -/
def massTwo (a b : ℝ) : ℝ := (-(ctS₂ 4 a b).re + (ctS₁ 4 a).re * (ctS₁' 4 b).re) / 16

/-! ### The density -/

/-- The transverse component with all mass counterterms, symmetric in the two photons. -/
def tensorDensity (X : Params) (t : ℝ × ℝ) (κ : ℝ) : ℝ :=
  loopTensor X 2 0 ![t.1, t.2] κ +
    (massOne t.1 * loopTensor X 1 1 ![t.2] κ + massOne t.2 * loopTensor X 1 1 ![t.1] κ) / 2 +
    (massTwo t.1 t.2 + massTwo t.2 t.1) / 2 * loopTensor X 0 1 ![] κ +
    massOne t.1 * massOne t.2 * loopTensor X 0 2 ![] κ

/-- **The photon-parameter density** of the polarization with a single closed loop: the scalar
function at the momentum squared `s`, minus its value at `s = 0`. This value is written as half the
second derivative of the transverse component at `κ = 0`. -/
def loopDensity (X : Params) (t : ℝ × ℝ) (s : ℝ) : ℝ :=
  tensorDensity X t √s / s - iteratedDeriv 2 (tensorDensity X t) 0 / 2

/-- The density does not depend on the regulators of the photon. -/
theorem loopDensity_withPhoton (X : Params) (a b : ℝ) :
    loopDensity (withPhoton X a b) = loopDensity X := rfl

/-- **The Euclidean form of the regulated polarization**, as a statement: the regulated polarization
is the integral of `loopDensity` against the weights of the two inner photons. It is proved as
`Euclid.euclideanForm` in ShiftValue.lean. -/
def EuclideanForm : Prop :=
  ∀ X : Params, Regulated X → ∀ a b : ℝ, 0 < a → a < X.m → X.m < b → ∀ s : ℝ, 0 < s →
    IntegrableOn (fun t => photonWeight (withPhoton X a b) t.1 *
      photonWeight (withPhoton X a b) t.2 * loopDensity X t s) quadrant ∧
    regulatedPol (withPhoton X a b) s =
      ∫ t in quadrant, photonWeight (withPhoton X a b) t.1 * photonWeight (withPhoton X a b) t.2 *
        loopDensity X t s

end

end QED.FourLoop.QuenchedLoop
end
