/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Scaling
public import QED.FourLoop.GroupV.WordMatrices
public import QED.FourLoop.GroupV.SoftLimit.GammaRep
public import Mathlib.Algebra.FreeMonoid.Count
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# The soft limit of group V: definitions

The photons of a nonempty set `S` become soft: each has the scale `τ`, and `τ` tends to zero. The
renormalized moment then tends to zero, in every even dimension from 4 on (`Stages`). This file has
only definitions.

* **Momenta.** A photon with the scale `u` has the momentum `scaledMomentum u x`, a real vector with
  a small positive imaginary part of the energy. `height` is this imaginary part, and `aspect`
  compares the size of a momentum with it. Heights add along a word, so no line meets its pole.
* **Matrices.** `LineAlgebra` has the matrices and the lines, as functions of the momentum. It is
  used for the matrices themselves (`GammaRep.lines`) and for dual numbers over them
  (`GammaRep.dualLines`), where the second component is the derivative in the momentum transfer.
* **Words on one side of the external vertex.** `LineAlgebra.halfSeries` is the sum of all half
  words with given crossing photons, with the masses subtracted; `LineAlgebra.dressedLine` is a line
  with all its self-energies. `FormalWords` has the same sums before the integration.
* **Skeletons.** `LineAlgebra.skeletonIntegral` is a word with a given function for each line.
* **Estimates.** `LineAlgebra.HasSelfEnergyBounds`, `LineAlgebra.HasDressedLineBounds` and
  `LineAlgebra.HasHalfBounds` have constants that depend on the times and not on the scales.
* **Readings.** `GammaRep.readingIntegrand` is the integrand of a vertex series over the momenta of
  the crossing photons.
* **Limits.** `HasSoftLimits` is the limit of the masses and of the vertex series.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

/-! ### Momenta -/

/-- A complex vector with `D` components. -/
abbrev Momentum (D : ℕ) := Fin D → ℂ

/-- A photon with its scale and its time. -/
structure ScaledPhoton where
  /-- The scale. -/
  scale : ℝ
  /-- The time. -/
  time : ℝ

/-- The scale is in `(0, 1]` and the time is positive. -/
def ScaledPhoton.IsAdmissible (a : ScaledPhoton) : Prop := 0 < a.scale ∧ a.scale ≤ 1 ∧ 0 < a.time

/-- The scales of the photons that occur: each is in `(0, 1]`. -/
def unitScales : Set Times := {u | ∀ i, 0 ≤ u i ∧ u i ≤ 1} ∩ orth Photon

section Momenta

variable {D : ℕ} [NeZero D]

/-- The momentum `u (x + i e₀ / 16)` of a photon with scale `u`, for a real vector `x`. -/
def scaledMomentum (u : ℝ) (x : Fin D → ℝ) : Momentum D :=
  fun μ => (u : ℂ) * (x μ + if μ = 0 then Complex.I / 16 else 0)

/-- The weight of a photon in the real variable `x`; it contains the factor `u ^ 2`. -/
def photonDensity (a : ScaledPhoton) (x : Fin D → ℝ) : ℂ :=
  ((a.scale ^ 2 * (a.time / Real.pi ^ ((D : ℝ) / 2)) : ℝ) : ℂ) *
    Complex.exp (-(a.time : ℂ) * GammaRep.sqNorm (scaledMomentum 1 x))

/-- The imaginary part of the energy. Heights add along a word. -/
def height (K : Momentum D) : ℝ := (K 0).im

/-- One plus the ratio of the size of a momentum to its height. -/
def aspect (K : Momentum D) : ℝ := 1 + ‖K‖ / height K

/-- Real spatial components and a height in `(0, h]`. -/
def IsInStrip (h : ℝ) (K : Momentum D) : Prop :=
  0 < height K ∧ height K ≤ h ∧ ∀ μ ≠ 0, (K μ).im = 0

/-- A momentum of the strip, or zero. -/
def IsInStripOrZero (h : ℝ) (K : Momentum D) : Prop := K = 0 ∨ IsInStrip h K

end Momenta

/-! ### Matrices and lines -/

/-- The gamma matrices, the external momentum and the lines, in the algebra of the matrices or in
the dual numbers over it. -/
structure LineAlgebra (D : ℕ) (𝔅 : Type) where
  /-- The gamma matrices. -/
  gamma : Fin D → 𝔅
  /-- The slashed external momentum. -/
  external : 𝔅
  /-- The matrix of a line that has the open photon momentum `K`. -/
  line : Momentum D → 𝔅

namespace LineAlgebra

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅] (T : LineAlgebra D 𝔅)

/-- The slashed vector. -/
def slash (K : Momentum D) : 𝔅 := ∑ μ, K μ • T.gamma μ

/-- Twice the projector on the mass shell. -/
def shellProj : 𝔅 := 1 - T.external

/-- The external momentum is on the shell, and a line is the inverse of the expected matrix and has
one pole in the height. -/
def IsRegular : Prop := T.external * T.external = 1 ∧ T.shellProj ≠ 0 ∧
  (∀ K, IsInStrip 1 K → T.line K * (1 + T.external - T.slash K) = -1 ∧
    (1 + T.external - T.slash K) * T.line K = -1) ∧
  ∃ C : ℝ, ∀ K, IsInStrip 1 K → ‖T.line K‖ * height K ≤ C * aspect K

end LineAlgebra

/-- Dual numbers; the second component is the derivative in the transfer. -/
abbrev Dual (𝔄 : Type) := TrivSqZeroExt 𝔄 𝔄

namespace GammaRep

variable {D : ℕ} {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] (R : GammaRep D 𝔄)

/-- The same matrices with the opposite product: the side behind the external vertex is read from
its outer end. -/
def opposite : GammaRep D 𝔄ᵐᵒᵖ where
  gamma μ := .op (R.gamma μ)
  gamma_mul_add_mul μ ν := by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_add, add_comm,
      R.gamma_mul_add_mul]
    split <;> simp
  trace := R.trace ∘ₗ (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap
  trace_mul_comm a b := by simpa using R.trace_mul_comm b.unop a.unop
  trace_one := by simpa using R.trace_one

variable [NeZero D]

/-- The external momentum `i e₀`. -/
def external : Momentum D := fun μ => if μ = 0 then Complex.I else 0

/-- The line algebra of the matrices. -/
def lines : LineAlgebra D 𝔄 :=
  ⟨R.gamma, Complex.I • R.gamma 0, fun K => R.propagator (external - K)⟩

/-- The line algebra over the dual numbers: the second component is the derivative in the transfer
in the direction `j`. -/
def dualLines (j : Fin D) : LineAlgebra D (Dual 𝔄) :=
  ⟨fun μ => .inl (R.gamma μ), .inl (Complex.I • R.gamma 0) + .inr (R.gamma j),
    fun K => .inl (R.lines.line K) + .inr (R.lines.line K * R.gamma j * R.lines.line K)⟩

/-- The value of a self-energy on the mass shell. -/
def shellValue (M : 𝔄) : ℂ := R.trace (M * R.lines.shellProj) / 4

/-- The outer factor of the projection on the magnetic moment without transfer. -/
def restFactor (μ : Fin D) : 𝔄 := let h := R.lines.shellProj
  (((D : ℂ) - 1) ^ 2) • (h * R.gamma μ * h) + (1 / 2 : ℂ) • ∑ a with a ≠ 0,
    (h * R.gamma μ * R.gamma a * R.gamma a - h * R.gamma a * R.gamma μ * R.gamma a -
      R.gamma a * R.gamma μ * R.gamma a * h + R.gamma a * R.gamma a * R.gamma μ * h)

/-- The outer factor of the first order in the transfer. -/
def transferFactor (a μ : Fin D) : 𝔄 := let h := R.lines.shellProj
  h * R.gamma a * R.gamma μ * h - h * R.gamma μ * R.gamma a * h

/-- The projection on the magnetic moment of a vertex between the sides `Y` and `X` with their
derivatives in the transfer. The transfer is `-1 / 2` before the external vertex and `1 / 2` behind
it. -/
def momentTrace (Y X : 𝔄) (dY dX : Fin D → 𝔄) : ℂ :=
  ∑ μ, (R.trace (R.restFactor μ * Y * R.gamma μ * X) +
    1 / 2 * ∑ a with a ≠ 0,
      R.trace (R.transferFactor a μ * (dY a * R.gamma μ * X - Y * R.gamma μ * dX a)))

/-- The vertex `(p · κ) γ_μ - p_μ slash κ` for the external momentum `p`, to first order in the
transfer. -/
def transverseVertex (j μ : Fin D) (κ : Momentum D) : Dual 𝔄 :=
  .inl ((Complex.I * κ 0) • R.gamma μ - (if μ = 0 then Complex.I else 0) • R.slash κ) +
  .inr (κ j • R.gamma μ - (if μ = j then R.slash κ else 0))

/-- An infinitesimal rotation in the plane of the energy and the direction `j`, as a conjugation in
dual numbers. -/
def infinitesimalRotation (j : Fin D) (M : 𝔄) : Dual 𝔄 :=
  .inl M + .inr ((Complex.I / 2) • (M * (R.gamma 0 * R.gamma j) - R.gamma 0 * R.gamma j * M))

end GammaRep

/-! ### Scales of the photons -/

/-- The dimensions `4, 6, 8, …`. -/
def evenDim (n : ℕ) : ℝ := 4 + 2 * (n : ℝ)

/-- The scale `τ` for the photons of `S` and `1` for the others. -/
def softScales (S : Finset Photon) (τ : ℝ) : Times := fun i => if i ∈ S then τ else 1

/-- A series at the times `t / u ^ 2`, times `u ^ (4 - d)` for each photon of the support. -/
def scaledSeries (d : ℝ) (t u : Times) (f : Times → Series) : Series := fun T =>
  ((∏ i ∈ T, u i ^ (4 - d) : ℝ) : ℂ) * f (fun i => t i / (u i) ^ 2) T

/-- The mass series of one side at the scales `u`. -/
def sideMass (D : ℕ) (t u : Times) : Series :=
  scaledSeries D t u fun w => massShift wickWords D w (fun _ => Side.before) Side.before

/-- The times `t / u ^ 2` of photons with the times `t` and the scales `u`. -/
def scaledTimes (P : Photon → ScaledPhoton) : Times := fun i => (P i).time / (P i).scale ^ 2

/-- The factor `u ^ (4 - D)` for each photon of `T`. -/
def scaleFactor (P : Photon → ScaledPhoton) (D : ℕ) (T : Finset Photon) : ℂ :=
  ((∏ i ∈ T, (P i).scale ^ (4 - (D : ℝ)) : ℝ) : ℂ)

/-! ### Words -/

/-- The photons of a word. -/
def wordPhotons (v : List (Point 4)) : Finset Photon :=
  Finset.univ.filter fun i => Point.photon i ∈ v

/-- The words from the outer end to the external vertex: each crossing photon once, each side photon
twice, with an open photon in every gap. -/
def halfWords (Z U : Finset Photon) : Finset (Fin (Z.card + 2 * U.card) → Photon) :=
  Finset.univ.filter fun f =>
    let w := List.ofFn f
    w.toFinset = Z ∪ U ∧ (∀ i ∈ Z, w.count i = 1) ∧ (∀ i ∈ U, w.count i = 2) ∧
    ∀ n, 0 < n → n ≤ w.length → ∃ i ∈ Z ∪ U, (w.take n).count i = 1

/-- No proper part of the word without the external vertex is a self-energy. -/
def IsSkeleton (v : List (Point 4)) : Prop :=
  ∀ a b w : List (Point 4), v = a ++ w ++ b → w ≠ [] → w ≠ v → Point.external ∉ w →
    ∃ i, w.count (.photon i) = 1

/-- The gaps with photons of `S` only. -/
def softGaps (v : List (Point 4)) (S : Finset Photon) : Finset ℕ :=
  (Finset.range (lineCount v)).filter fun e => photonsOver v e ⊆ S

/-- The largest scale over a gap. -/
def topScale (u : Times) (v : List (Point 4)) (e : ℕ) : ℝ := (photonsOver v e).fold max 0 u

/-- The photons of a word that are not integrated. -/
def outerPhotons (v : List (Point 4)) (U : Finset Photon) : Finset Photon :=
  (Finset.univ.filter fun i => Point.photon i ∈ v) \ U

/-- A closed word on `U` with at most one external vertex. -/
def IsClosedWord (U : Finset Photon) (v : List (Point 4)) : Prop :=
  (∀ i, v.count (.photon i) = if i ∈ U then 2 else 0) ∧ v.count .external ≤ 1 ∧
  Point.transfer ∉ v ∧ v ≠ [] ∧ ∀ e < lineCount v, (photonsOver v e).Nonempty

/-- A half word from its outer end to the external vertex: each crossing photon once, each other
photon twice or not at all. -/
def IsHalfWordOn (Z : Finset Photon) (w : List (Point 4)) : Prop :=
  (∀ i ∈ Z, w.count (.photon i) = 1) ∧
  (∀ i ∉ Z, w.count (.photon i) = 0 ∨ w.count (.photon i) = 2) ∧
  Point.external ∉ w ∧ Point.transfer ∉ w ∧ ∀ p < w.length, (photonsOver w p).Nonempty

/-- The photons with both ends in a half word. -/
def sidePhotons (Z : Finset Photon) (w : List (Point 4)) : Finset Photon := wordPhotons w \ Z

/-- The ways to distribute the photons `X` over `n` gaps. -/
def gapFillings (n : ℕ) (X : Finset Photon) : Finset (Fin n → Finset Photon) :=
  Finset.univ.filter fun A =>
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ Finset.univ.biUnion A = X

/-! ### Formal sums of words -/

/-- Formal sums of words. -/
abbrev FormalWords := MonoidAlgebra ℂ (FreeMonoid (Point 4))

namespace FormalWords

/-- One word. -/
def single (v : List (Point 4)) : FormalWords := MonoidAlgebra.single (FreeMonoid.ofList v) 1

/-- The proper words on parts of `B`, the rest of `B` in mass insertions. -/
def proper (m : Series) (B : Finset Photon) : FormalWords :=
  ∑ U ∈ B.powerset, ∑ f ∈ irreducibleWords U, ∑ j ∈ Finset.range 5, Series.pow m j (B \ U) •
    ∑ a ∈ Reference.massOrders (markedWord (List.ofFn f) none)
        (markedWord (List.ofFn f) none).length j 0,
      single (insertUnits (markedWord (List.ofFn f) none) a)

/-- Strings of proper words and mass insertions on `B`. The recursion takes one nonempty support
after the other. -/
def string (m : Series) : ℕ → Finset Photon → FormalWords
  | 0, B => if B = ∅ then 1 else 0
  | n + 1, B => if B = ∅ then 1 else
      ∑ U ∈ B.powerset with U.Nonempty,
        string m n (B \ U) * (proper m U + m U • single [.unit])

/-- The half words with side photons in `B` and mass insertions. -/
def half (m : Series) (Z B : Finset Photon) : FormalWords :=
  ∑ U ∈ B.powerset, ∑ f ∈ halfWords Z U, ∑ a : Fin (Z.card + 2 * U.card) → Fin 5,
    if (∑ e, (a e).val) ≤ (B \ U).card then Series.pow m (∑ e, (a e).val) (B \ U) •
      single (List.ofFn fun e =>
        Point.photon (f e) :: List.replicate (a e).val .unit).flatten else 0

/-- A word with strings in its first `n` gaps. -/
def filled (m : Series) (w : List Photon) (n : ℕ) (A : Fin n → Finset Photon) : FormalWords :=
  (List.ofFn fun e : Fin w.length => single [.photon (w.get e)] *
    if h : e.val < n then string m (A ⟨e, h⟩).card (A ⟨e, h⟩) else 1).prod

end FormalWords

/-! ### Integrated words -/

/-- One real vector for every photon. -/
abbrev MomentumSample (D : ℕ) := Photon → Fin D → ℝ

section Integrals

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The momenta: integrated for the photons of `U`, given for the others. -/
def photonFlow (u : Times) (x : MomentumSample D) (U : Finset Photon) (y : U → Fin D → ℝ)
    (i : Photon) : Momentum D :=
  scaledMomentum (u i) (if h : i ∈ U then y ⟨i, h⟩ else x i)

/-- A power of the product of the aspects of the crossing photons. -/
def aspectWeight (Z : Finset Photon) (x : MomentumSample D) (N : ℕ) : ℝ :=
  (∏ i ∈ Z, aspect (scaledMomentum 1 (x i))) ^ N

namespace LineAlgebra

variable (T : LineAlgebra D 𝔄)

/-- A half word with mass insertions, integrated over its side photons. Behind each photon stands a
line, also between the last photon and the external vertex. -/
def halfWordIntegral (t u : Times) (x : MomentumSample D) (v : Photon → 𝔄)
    (U : Finset Photon) (w : List Photon) (a : Fin w.length → Fin 5) : 𝔄 :=
  ∫ y : U → Fin D → ℝ,
    (∏ l : U, photonDensity ⟨u l, t l⟩ (y l)) •
      ∑ r : U → Fin D,
        let ξ := fun i => scaledMomentum (u i) (if h : i ∈ U then y ⟨i, h⟩ else x i)
        (List.ofFn fun e : Fin w.length =>
          let K := ∑ i : Photon, if (w.take (e.val + 1)).count i = 1 then ξ i else 0
          let G := if h : w.get e ∈ U then T.gamma (r ⟨_, h⟩) else v (w.get e)
          T.line K ^ ((a e).val + 1) * G).reverse.prod

/-- The sum of all half words with crossing photons `Z` and side photons `B`, with the masses
subtracted. Without crossing photons it is `1`, and then there is no side photon. -/
def halfSeries (t u : Times) (x : MomentumSample D) (Z B : Finset Photon) (v : Photon → 𝔄) : 𝔄 :=
  if Z = ∅ then (if B = ∅ then 1 else 0) else
  let m := scaledSeries D t u
    (fun w => massShift wickWords D w (fun _ => Side.before) Side.before)
  ∑ U ∈ B.powerset, ∑ f ∈ halfWords Z U,
    let w := List.ofFn f
    ∑ a : Fin w.length → Fin 5,
      let j := ∑ e, (a e).val
      if j ≤ (B \ U).card then
        Series.pow m j (B \ U) • halfWordIntegral T t u x v U w a else 0

/-- A closed word, integrated over all its photons, with the matrix `V` at the external vertex. -/
def closedWordIntegral (t u : Times) (U : Finset Photon) (K : Momentum D) (v : List (Point 4))
    (V : 𝔄) : 𝔄 :=
  ∫ y : U → Fin D → ℝ,
    (∏ i : U, photonDensity ⟨u i, t i⟩ (y i)) •
    ∑ r : U → Fin D,
      let ξ := fun i : Photon => if h : i ∈ U then scaledMomentum (u i) (y ⟨i, h⟩) else 0
      let L := fun e => T.line (K + ∑ i ∈ photonsOver v e, ξ i)
      wordMatrix v L (fun p => match p with
        | .photon i => if h : i ∈ U then T.gamma (r ⟨i, h⟩) else 0
        | .external => V
        | _ => 1)

/-- The sum of the proper self-energies on parts of `B`, the rest of `B` in mass insertions. -/
def properSelfEnergy (t u : Times) (B : Finset Photon) (K : Momentum D) : 𝔄 :=
  ∑ U ∈ B.powerset, ∑ f ∈ irreducibleWords U,
    let v := markedWord (List.ofFn f) none
    ∑ j ∈ Finset.range 5, Series.pow (sideMass D t u) j (B \ U) •
      ∑ a ∈ Reference.massOrders v v.length j 0,
        closedWordIntegral T t u U K (insertUnits v a) 0

/-- The proper self-energy with the mass subtracted. -/
def subtractedSelfEnergy (t u : Times) (B : Finset Photon) (K : Momentum D) : 𝔄 :=
  properSelfEnergy T t u B K + sideMass D t u B • (1 : 𝔄)

/-- A line with at most `n` subtracted self-energies on `B`. -/
def dressedLineAux (t u : Times) (K : Momentum D) : ℕ → Finset Photon → 𝔄
  | 0, B => if B = ∅ then T.line K else 0
  | n + 1, B => if B = ∅ then T.line K else
    ∑ U ∈ B.powerset with U.Nonempty,
      T.line K * subtractedSelfEnergy T t u U K * dressedLineAux t u K n (B \ U)

/-- A line with all strings of subtracted self-energies on `B`. -/
def dressedLine (t u : Times) (B : Finset Photon) (K : Momentum D) : 𝔄 :=
  dressedLineAux T t u K B.card B

/-- The integrand of a word with a line function for each gap. `V` are the matrices of the photons
outside `U`. -/
def skeletonIntegrand (t u : Times) (x : MomentumSample D) (U : Finset Photon) (K : Momentum D)
    (v : List (Point 4)) (L : ℕ → Momentum D → 𝔄) (V : Photon → 𝔄) (y : U → Fin D → ℝ) : 𝔄 :=
  (∏ i : U, photonDensity ⟨u i, t i⟩ (y i)) • ∑ r : U → Fin D,
    wordMatrix v (fun e => L e (K + ∑ i ∈ photonsOver v e, photonFlow u x U y i))
      fun p => match p with
        | .photon i => if h : i ∈ U then T.gamma (r ⟨i, h⟩) else V i
        | _ => 1

/-- A word with a line function for each gap, integrated over the photons of `U`. -/
def skeletonIntegral (t u : Times) (x : MomentumSample D) (U : Finset Photon) (K : Momentum D)
    (v : List (Point 4)) (L : ℕ → Momentum D → 𝔄) (V : Photon → 𝔄) : 𝔄 :=
  ∫ y, skeletonIntegrand T t u x U K v L V y

/-- The dressed lines in the gaps. -/
def gapLines (t u : Times) (n : ℕ) (X : Fin n → Finset Photon) (e : ℕ) : Momentum D → 𝔄 :=
  if h : e < n then dressedLine T t u (X ⟨e, h⟩) else 0

/-- A half word with a line behind each point, integrated over its side photons. -/
def sideIntegral (t u : Times) (x : MomentumSample D) (Z : Finset Photon) (w : List (Point 4))
    (v : Photon → 𝔄) : 𝔄 :=
  skeletonIntegral T t u x (sidePhotons Z w) 0 (w ++ [.external]) (fun _ => T.line) v

/-! ### Bounds -/

/-- The subtracted self-energies at rest vanish next to the projector, on both sides. -/
def IsOnShell : Prop := ∀ t ∈ orth Photon, ∀ u ∈ unitScales, ∀ B,
  T.shellProj * subtractedSelfEnergy T t u B 0 = 0 ∧
    subtractedSelfEnergy T t u B 0 * T.shellProj = 0

end LineAlgebra

/-- The height of the strip in which a self-energy on `B` is used. It leaves room for the photons
that are not in `B`. -/
def stripHeight (B : Finset Photon) : ℝ := (4 - (B.card : ℝ)) / 16

/-- Continuous in the strip and of the size of a line, for heights from `low` on. -/
def IsLineBounded (L : Momentum D → 𝔄) (h low c : ℝ) (N : ℕ) : Prop :=
  ContinuousOn L {K | IsInStrip h K} ∧
    ∀ K, IsInStrip h K → low ≤ height K → ‖L K‖ * height K ≤ c * aspect K ^ N

/-- Differences as for a line. -/
def IsLineLipschitz (L : Momentum D → 𝔄) (h c : ℝ) (N : ℕ) : Prop :=
  ∀ K K', IsInStrip h K → IsInStrip h K' →
    ‖L K - L K'‖ * (height K * height K') ≤ c * (aspect K * aspect K') ^ N * ‖K - K'‖

namespace LineAlgebra

variable (T : LineAlgebra D 𝔄)

/-- Size, continuity and differences of the self-energies on `B`, with a gain for each photon. -/
def HasSelfEnergyBounds (B : Finset Photon) : Prop :=
  ∀ t ∈ orth Photon, ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ u ∈ unitScales,
    (∀ i ∈ B, ‖sideMass D t u B‖ ≤ C * u i) ∧
    ContinuousOn (properSelfEnergy T t u B) {K | IsInStripOrZero (stripHeight B) K} ∧
    ∀ K, IsInStripOrZero (stripHeight B) K →
      (∀ i ∈ B, ‖properSelfEnergy T t u B K‖ ≤ C * aspect K ^ N * u i) ∧
      ∀ K', IsInStripOrZero (stripHeight B) K' →
        ‖properSelfEnergy T t u B K - properSelfEnergy T t u B K'‖ ≤
          C * (aspect K * aspect K') ^ N * ‖K - K'‖

/-- A dressed line on `B` is not worse than a line and gains each scale. -/
def HasDressedLineBounds (B : Finset Photon) : Prop :=
  ∀ t ∈ orth Photon, ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ u ∈ unitScales,
    let G := dressedLine T t u B
    IsLineBounded G (stripHeight B) 0 C N ∧ IsLineLipschitz G (stripHeight B) C N ∧
    ∀ K, IsInStrip (stripHeight B) K →
      (∀ i ∈ B, ‖G K‖ * height K ^ 2 ≤ C * aspect K ^ N * u i) ∧
      ‖(1 + T.external) * G K‖ ≤ C * aspect K ^ N ∧ ‖G K * (1 + T.external)‖ ≤ C * aspect K ^ N

/-- The bound of the halves, with a gain for a small side photon. -/
def HasHalfBounds : Prop := ∀ t ∈ orth Photon, ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ u ∈ unitScales,
  ∀ (x : MomentumSample D) (Z B : Finset Photon), Disjoint Z B → ∀ v,
    let Y := ‖halfSeries T t u x Z B v‖ * ∏ i ∈ Z, u i
    let c := C * aspectWeight Z x N * ∏ i ∈ Z, ‖v i‖
    Y ≤ c ∧ ∀ i ∈ B, ∀ r > 0, (∀ l ∈ Z, r ≤ u l) → Y * r ≤ c * u i

end LineAlgebra

namespace GammaRep

open LineAlgebra

variable (R : GammaRep D 𝔄)

/-- The equations of the mass shell in dual numbers, also for the transverse vertex. -/
def IsOnShellAt (j : Fin D) : Prop := ∀ t ∈ orth Photon, ∀ u ∈ unitScales,
  let T := R.dualLines j
  (∀ B, T.shellProj * subtractedSelfEnergy T t u B 0 = 0 ∧
    subtractedSelfEnergy T t u B 0 * T.shellProj = 0) ∧
  ∀ μ κ, let V := transverseVertex R j μ κ
    T.shellProj * V * T.shellProj = 0 ∧
    ∀ U v, IsClosedWord U v → Point.external ∈ v →
      T.shellProj * closedWordIntegral T t u U 0 v V * T.shellProj = 0

/-- A half with the transverse vertex at a soft crossing photon is smaller by its scale. -/
def HasTransverseBound (j : Fin D) : Prop := ∀ t ∈ orth Photon, ∃ (C : ℝ) (N : ℕ), 0 < C ∧
  ∀ S : Finset Photon, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (x : MomentumSample D) (Z B : Finset Photon),
    Disjoint Z B → ∀ i ∈ Z ∩ S, ∀ (μ : Fin D) (v : Photon → Dual 𝔄),
    let T := R.dualLines j
    let u := softScales S τ
    ‖halfSeries T t u x Z B
        (Function.update v i (transverseVertex R j μ (scaledMomentum 1 (x i)))) * T.shellProj‖ *
      (∏ l ∈ Z, u l) ≤ τ * C * aspectWeight Z x N * ∏ l ∈ Z.erase i, ‖v l‖

/-- The Ward identity for the halves: the contraction of a crossing photon with its momentum removes
the photon, next to the projector. -/
def HasWardIdentity (j : Fin D) : Prop := ∀ t ∈ orth Photon, ∀ u ∈ unitScales,
  ∀ (x : MomentumSample D) (Z B : Finset Photon), Disjoint Z B →
  ∀ i ∈ Z, ∀ v : Photon → Dual 𝔄, let T := R.dualLines j
    halfSeries T t u x Z B (Function.update v i (T.slash (scaledMomentum (u i) (x i)))) *
        T.shellProj =
      halfSeries T t u x (Z.erase i) B v * T.shellProj

/-- A half with one soft crossing photon is the half without it, up to the scale. The photon `i` has
the momentum `τ κ`, and `pκ` and `pμ` are `p · κ` and `p_μ` to first order in the transfer. -/
def HasSoftPhotonBound (j : Fin D) : Prop := ∀ t ∈ orth Photon, ∃ (C : ℝ) (N : ℕ), 0 < C ∧
  ∀ S : Finset Photon, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (x : MomentumSample D) (Z B : Finset Photon),
    Disjoint Z B → ∀ i ∈ Z ∩ S, ∀ (μ : Fin D) (v : Photon → Dual 𝔄),
    let T := R.dualLines j
    let u := softScales S τ
    let κ := scaledMomentum 1 (x i)
    let pκ : Dual 𝔄 := .inl ((Complex.I * κ 0) • 1) + .inr (κ j • 1)
    let pμ : Dual 𝔄 := .inl ((if μ = 0 then Complex.I else 0) • 1) +
      .inr ((if μ = j then (1 : ℂ) else 0) • 1)
    ‖pκ * (halfSeries T t u x Z B (Function.update v i (.inl (R.gamma μ))) * T.shellProj) -
        ((τ : ℂ)⁻¹) • (pμ * (halfSeries T t u x (Z.erase i) B v * T.shellProj))‖ *
      (∏ l ∈ Z, u l) ≤ τ * C * aspectWeight Z x N * ∏ l ∈ Z.erase i, ‖v l‖

end GammaRep

/-! ### The readings -/

/-- The photons of `T` with the kind `a`. -/
def photonsOfKind (c : Sides) (T : Finset Photon) (a : Side) : Finset Photon :=
  T.filter fun i => c i = a

namespace GammaRep

open LineAlgebra

variable (R : GammaRep D 𝔄)

/-- The half before the external vertex, to first order in the transfer. -/
def halfBefore (t u : Times) (c : Sides) (T : Finset Photon) (x : MomentumSample D)
    (ν : Photon → Fin D) (j : Fin D) : Dual 𝔄 :=
  halfSeries (R.dualLines j) t u x (photonsOfKind c T Side.crossing) (photonsOfKind c T Side.before)
    fun i => .inl (R.gamma (ν i))

/-- The half behind the external vertex, to first order in the transfer, in the opposite algebra. -/
def halfBehind (t u : Times) (c : Sides) (T : Finset Photon) (x : MomentumSample D)
    (ν : Photon → Fin D) (j : Fin D) : Dual 𝔄ᵐᵒᵖ :=
  halfSeries (R.opposite.dualLines j) t u x (photonsOfKind c T Side.crossing)
    (photonsOfKind c T Side.after) fun i => .inl (R.opposite.gamma (ν i))

/-- The magnetic projection or the charge projection. -/
def projection (mag : Bool) (y x : 𝔄) (dy dx : Fin D → 𝔄) : ℂ :=
  if mag then 1 / (8 * ((D : ℂ) - 1) * (D - 2)) * R.momentTrace y x dy dx
  else -1 / 4 * R.trace (R.lines.shellProj * y * (Complex.I • R.gamma 0) * x)

/-- The projection of the two halves. -/
def projectedHalves (mag : Bool) (t u : Times) (c : Sides) (T : Finset Photon)
    (x : MomentumSample D) (ν : Photon → Fin D) : ℂ :=
  projection R mag
    (halfSeries R.opposite.lines t u x (photonsOfKind c T Side.crossing)
      (photonsOfKind c T Side.after) fun i => R.opposite.gamma (ν i)).unop
    (halfSeries R.lines t u x (photonsOfKind c T Side.crossing) (photonsOfKind c T Side.before)
      fun i => R.gamma (ν i))
    (fun j => (halfBehind R t u c T x ν j).snd.unop) (fun j => (halfBefore R t u c T x ν j).snd)

/-- The integrand of the reading over the crossing photons. -/
def readingIntegrand (mag : Bool) (t u : Times) (c : Sides) (T : Finset Photon)
    (x : photonsOfKind c T Side.crossing → Fin D → ℝ) : ℂ :=
  (∏ i : photonsOfKind c T Side.crossing, photonDensity ⟨u i, t i⟩ (x i)) *
    ∑ ν : photonsOfKind c T Side.crossing → Fin D,
      projectedHalves R mag t u c T
        (fun i => if h : i ∈ photonsOfKind c T Side.crossing then x ⟨i, h⟩ else 0)
        (fun i => if h : i ∈ photonsOfKind c T Side.crossing then ν ⟨i, h⟩ else 0)

/-- The integrand of a pair of half words over the crossing photons: `h` before the external vertex
and `g` behind it, both read from the outer end. -/
def pairIntegrand (mag : Bool) (t u : Times) (Z : Finset Photon) (h g : List (Point 4))
    (x : Z → Fin D → ℝ) : ℂ :=
  (∏ i : Z, photonDensity ⟨u i, t i⟩ (x i)) * ∑ ν : Z → Fin D,
    let ξ : MomentumSample D := fun i => if hi : i ∈ Z then x ⟨i, hi⟩ else 0
    let μ : Photon → Fin D := fun i => if hi : i ∈ Z then ν ⟨i, hi⟩ else 0
    projection R mag
      (sideIntegral R.opposite.lines t u ξ Z g fun i => R.opposite.gamma (μ i)).unop
      (sideIntegral R.lines t u ξ Z h fun i => R.gamma (μ i))
      (fun j => (sideIntegral (R.opposite.dualLines j) t u ξ Z g
        fun i => .inl (R.opposite.gamma (μ i))).snd.unop)
      (fun j => (sideIntegral (R.dualLines j) t u ξ Z h fun i => .inl (R.gamma (μ i))).snd)

end GammaRep

/-- Back from the opposite algebra; the transfer changes its sign. -/
def GammaRep.reverseTransfer (M : Dual 𝔄ᵐᵒᵖ) : Dual 𝔄 := .inl M.fst.unop - .inr M.snd.unop

namespace GammaRep

variable (R : GammaRep D 𝔄)

/-- One soft crossing photon can be deleted under the integral, up to its scale. -/
def HasPhotonDeletion : Prop := ∀ t ∈ orth Photon, ∃ (C : ℝ) (N : ℕ), 0 < C ∧
  ∀ S : Finset Photon, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ c T mag,
  ∀ (x : MomentumSample D) (ν : Photon → Fin D), ∀ i ∈ photonsOfKind c T Side.crossing ∩ S,
    let u := softScales S τ
    ‖(τ : ℂ) ^ 2 * ∑ μ, projectedHalves R mag t u c T x (Function.update ν i μ) -
        (scaledMomentum 1 (x i) 0 ^ 2)⁻¹ * projectedHalves R mag t u c (T.erase i) x ν‖ *
      ∏ l ∈ (photonsOfKind c T Side.crossing).erase i, u l ^ 2 ≤
        τ * C * aspectWeight (photonsOfKind c T Side.crossing) x N

/-- The size of the integrand, with a gain for a small side photon. -/
def HasIntegrandBound : Prop := ∀ t ∈ orth Photon, ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ u ∈ unitScales,
  ∀ c T mag (x : MomentumSample D) (ν : Photon → Fin D),
  let Y := ‖projectedHalves R mag t u c T x ν‖ * ∏ i ∈ photonsOfKind c T Side.crossing, u i ^ 2
  let q := C * aspectWeight (photonsOfKind c T Side.crossing) x N
  Y ≤ q ∧ ∀ i ∈ T, ∀ r > 0, (∀ l ∈ photonsOfKind c T Side.crossing, r ≤ u l) → Y * r ≤ q * u i

end GammaRep

end Integrals

/-! ### Limits -/

/-- The kind of a photon with both ends on one side of the external vertex. -/
def IsOneSided (a : Side) : Prop := a = Side.before ∨ a = Side.after

/-- The series `f τ` is `a + O(τ)`, for each support. -/
def TendsToFirstOrder (f : ℝ → Series) (a : Series) : Prop :=
  ∀ T, Asymptotics.IsBigO (𝓝[>] 0) (fun τ => f τ T - a T) (fun τ : ℝ => τ)

/-- The factor of one soft crossing photon. -/
def softWeight (d : ℝ) (t : Times) (i : Photon) : ℂ := ((-2 * t i ^ (2 - d / 2) : ℝ) : ℂ)

/-- The product of the factors of the soft crossing photons. -/
def softFactor (d : ℝ) (t : Times) (S : Finset Photon) (c : Sides) : Series := fun T =>
  if T ⊆ S ∧ ∀ i ∈ T, c i = Side.crossing then ∏ i ∈ T, softWeight d t i else 0

/-- The reading at the scales `softScales S τ`. -/
def scaledReading (W : WordValues) (mag : Bool) (c : Sides) (t : Times) (S : Finset Photon)
    (d τ : ℝ) : Series :=
  rescaledSeries false d t S (fun u => vertexSeries W mag d u c) τ

/-- The scaled mass minus the mass of the photons that are not soft. -/
def scaledMassDefect (W : WordValues) (c : Sides) (a : Side) (t : Times) (S : Finset Photon)
    (d τ : ℝ) : Series :=
  rescaledSeries false d t S (fun u => massShift W d u c a) τ -
    Series.awayFrom S (massShift W d t c a)

/-- The scaled reading minus its soft limit. -/
def scaledReadingDefect (W : WordValues) (mag : Bool) (c : Sides) (t : Times) (S : Finset Photon)
    (d τ : ℝ) : Series :=
  scaledReading W mag c t S d τ -
    Series.mul (softFactor d t S c) (Series.awayFrom S (vertexSeries W mag d t c))

/-- The soft limits in one dimension: only the photons that are not soft give a mass, and each soft
crossing photon gives a factor in the vertex series. -/
def HasSoftLimits (W : WordValues) (d : ℝ) : Prop :=
  ∀ t ∈ orth Photon, ∀ S : Finset Photon, S.Nonempty → ∀ c,
    (∀ a, IsOneSided a → TendsToFirstOrder (scaledMassDefect W c a t S d) 0) ∧
    ∀ mag, TendsToFirstOrder (scaledReadingDefect W mag c t S d) 0

end

end QED.FourLoop.GroupV.SoftLimit
