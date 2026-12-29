/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Catalogue

/-!
# The words of the graphs, with mass insertions and counterterms

Definitions, and the statements that are proved in the other files of this folder.
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.ChainPilot.KS (Physical)
open QED.DimReg.DilVal (orth)
open QED.ThreeLoopE.SetEShp (setERegulator)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.OpenCatalogue.Routing (Soft)
open MeasureTheory Filter Topology Set
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

section

/-- The three projections: mass condition, charge, magnetic moment. -/
inductive Projection
  | self
  | charge
  | pauli
  deriving DecidableEq

/-- The projection needs an external vertex. -/
def isVertex (q : Projection) : Bool := q != .self

/-- A word with the place of the external vertex; `none` for a self-energy. -/
structure PlacedWord where
  w : List Photon
  p : Option ℕ
  deriving DecidableEq

/-- The photons of the word. -/
def PlacedWord.photons (u : PlacedWord) := u.w.toFinset

/-- The number of photons. -/
def PlacedWord.photonCount (u : PlacedWord) := u.photons.card

/-- The vertices along the electron line from the incoming end, `none` for the external one. -/
def PlacedWord.sites (u : PlacedWord) := markedWord u.w u.p

/-- The index of the external vertex; the number of vertices for a self-energy. -/
def PlacedWord.cut (u : PlacedWord) := u.p.getD u.sites.length

/-- A number of mass insertions for each line, indexed by the vertex before it. -/
abbrev PlacedWord.Insertions (u : PlacedWord) := Fin u.sites.length → Fin 5

/-- The number of all mass insertions. -/
def PlacedWord.insertionCount (u : PlacedWord) (a : u.Insertions) : ℕ := ∑ i, (a i).val

/-- No insertion after the last vertex, and at most four photons and insertions together. -/
def PlacedWord.IsAllowed (u : PlacedWord) (a : u.Insertions) : Prop :=
  (∀ i, i.val + 1 = u.sites.length → a i = 0) ∧ u.photonCount + u.insertionCount a ≤ 4

/-- The ways to put `j` insertions before the external vertex and `k` after it. -/
def PlacedWord.massOrders (u : PlacedWord) (j k : ℕ) := Reference.massOrders u.sites u.cut j k

/-- The word is irreducible, the external vertex lies inside it, and there is one exactly if the
projection needs it. -/
def PlacedWord.IsFor (u : PlacedWord) (q : Projection) : Prop :=
  IsIrreducibleWord u.photons u.w ∧ IsPosition u.w u.p ∧ u.p.isSome = isVertex q

/-- The places of the external vertex in a word. -/
def places (v : Bool) (w : List Photon) : Finset (Option ℕ) :=
  if v then (Finset.Ico 1 w.length).image some else {none}

/-- All placed words with the photons `T`. -/
def placedWords (v : Bool) (T : Finset Photon) : Finset PlacedWord :=
  (irreducibleWords T).biUnion fun w => (places v (List.ofFn w)).image fun p => ⟨List.ofFn w, p⟩

/-- The first `n` photons. -/
def firstPhotons (n : ℕ) : Finset Photon := Finset.univ.filter fun i => i.val < n

/-- One placed word for each class under renaming of the photons: the photons are numbered in the
order in which they begin. The two directions of the line stay different. -/
def representatives (v : Bool) (n : ℕ) : Finset PlacedWord :=
  (placedWords v (firstPhotons n)).filter fun u => u.photonCount = n ∧ u.w.eraseDups =
      (firstPhotons n).sort (· ≤ ·)

/-- The shift of the photon energies in units of the electron mass: `1/16`, or half the photon mass
if this is smaller. -/
def contourShift (P : Params) : ℝ := min (1/16) (P.mγ / (2 * P.m))

/-- The energy `z` is near the mass shell, and on it for a vertex. -/
def IsNearShell (P : Params) (q : Projection) (z : ℝ) : Prop :=
  |z - 1| < contourShift P / 2 ∧ (q ≠ .self → z = 1)

/-- The momentum of a photon on the contour with shift `b`: the energy is `b + i v₀`. -/
def shiftedBy (b : ℝ) (v : Momentum) : Reference.ComplexMomentum := fun μ =>
  if μ = 0 then (b : ℂ) + Complex.I * v μ else v μ

/-- The momentum of the electron line after the vertex `i`: the energy `z` minus the open photons.
-/
def lineMomentum (u : PlacedWord) (z : ℝ) (ξ : Photon → Reference.ComplexMomentum) (i : ℕ) :
    Reference.ComplexMomentum :=
  (Pi.single (0 : Fin 4) (z : ℂ) : Reference.ComplexMomentum) -
    ∑ l : ↥u.photons, if (u.sites.take (i+1)).count (some l.val) = 1 then ξ l else 0

/-- The share of the momentum transfer in a line: `-1/2` before the external vertex, `1/2` after
it. -/
def transferCoeff (u : PlacedWord) (i : ℕ) : ℂ :=
  if u.p.isNone then 0 else if i < u.cut then -1/2 else 1/2

/-- The shifted momenta of the photons of a word. -/
def shiftedMomenta (w : List Photon) (b : ℝ) (x : Reference.PhotonMomenta w) (i : Photon) :
    Reference.ComplexMomentum :=
  if h : i ∈ w.toFinset then shiftedBy b (x ⟨i,h⟩) else 0

/-- The factor of a line, as a function of its index, momentum, transfer share and direction, with
its derivative in the transfer. -/
abbrev LineFactor := ℕ → Reference.ComplexMomentum → ℂ → Fin 3 → SeCtDual

/-- The ordered product of the vertices `V` and the lines `Y`, with the photon indices contracted.
-/
def lineMatrix (u : PlacedWord) (z : ℝ) (ξ : Photon → Reference.ComplexMomentum) (V : ℕ → ℂ) (Y :
    LineFactor)
    (b : Fin 3) (μ : Fin 4) : SeCtDual :=
  ∑ r : ↥u.photons → Fin 4, (∏ l, sdTraceMetricSign (r l)) •
    (List.ofFn fun i : Fin u.sites.length =>
      let g := match u.sites.get i with
        | none => μ
        | some l => if h : l ∈ u.photons then r ⟨l,h⟩ else μ
      let G : SeCtDual := TrivSqZeroExt.inl (V i • gamma g)
      if i.val + 1 = u.sites.length then G else
        Y i (lineMomentum u z ξ i) (transferCoeff u i) b * G).reverse.prod

/-- The projection of the electron line: the self-energy, the magnetic moment or the charge. -/
def projection (q : Projection) (f : Fin 3 → Fin 4 → SeCtDual) : ℂ :=
  if q = .pauli then seCovPauliValue (fun μ => (f 0 μ).fst) (fun b μ => (f b μ).snd)
  else Matrix.trace (sdRestSpinSum * (f 0 0).fst) / 4

/-- The power of the propagator of a line with mass insertions. -/
def bareLine (u : PlacedWord) (a : u.Insertions) : LineFactor := fun i p c b =>
  if h : i < u.sites.length then (-seCtProp c p b) ^ ((a ⟨i,h⟩).val + 1) else 1

/-- The electron line of a word with mass insertions, read by `q`. -/
def spinFactor (q : Projection) (u : PlacedWord) (a : u.Insertions) (z b : ℝ) (x :
    Reference.PhotonMomenta u.w) : ℂ :=
  projection q (lineMatrix u z (shiftedMomenta u.w b x) 1 (bareLine u a))

/-- The photon propagators at fixed Schwinger parameters on the contour with shift `b`. -/
def heatWeight (u : PlacedWord) (t : Times) (b : ℝ) (x : Reference.PhotonMomenta u.w) : ℂ :=
  ∏ i : ↥u.photons, ((t i : ℂ) / (Real.pi : ℂ)^2) *
    Complex.exp (-(t i : ℂ) * dotV (shiftedBy b (x i)) (shiftedBy b (x i)))

/-- The regulated photon propagators: for each photon the difference for the masses `lam` and `Λ`,
over `π²`. -/
def photonWeight (u : PlacedWord) (lam Λ b : ℝ) (x : Reference.PhotonMomenta u.w) : ℂ :=
  ∏ i : ↥u.photons,
    let d := dotV (shiftedBy b (x i)) (shiftedBy b (x i))
    ((d + (lam : ℂ)^2)⁻¹ - (d + (Λ : ℂ)^2)⁻¹) / (Real.pi : ℂ)^2

/-- `photonWeight` at the regulators of `P`, in units of the electron mass, on the contour
`contourShift`. -/
def regulatedPhotons (P : Params) (u : PlacedWord) :=
    photonWeight u (P.mγ / P.m) (P.Λ / P.m) (contourShift P)

/-- The integrand of a word with mass insertions at fixed regulators. -/
def bareIntegrand (P : Params) (q : Projection) (z : ℝ) (u : PlacedWord) (a : u.Insertions) (x :
    Reference.PhotonMomenta u.w) : ℂ :=
  regulatedPhotons P u x * spinFactor q u a z (contourShift P) x

/-- The momentum integral of a word with mass insertions at fixed regulators. -/
def bareValue (P : Params) (q : Projection) (z : ℝ) (u : PlacedWord) (a : u.Insertions) : ℂ :=
  ∫ x, bareIntegrand P q z u a x

/-- The value of a word at fixed Schwinger parameters, from the word values `W`. -/
def timeValue (W : WordValues) (q : Projection) (z : ℝ) (u : PlacedWord) (j k : ℕ) (t : Times) :
    ℂ :=
  match u.p with
  | none => if k = 0 then W.selfEnergyAt 4 t u.w j z else 0
  | some p => W.vertex (q == .pauli) 4 t u.w p j k

/-- The integrand of `Reference.values`. -/
def referenceIntegrand (q : Projection) (z : ℝ) (u : PlacedWord) (j k : ℕ) (t : Times) :=
  Reference.integrand t u.w u.p (q == .pauli) j k z

/-- The Schwinger parameters of the photons of `T`. -/
abbrev PhotonTimes (T : Finset Photon) := ↥T → ℝ

/-- The parameter `1` for the other photons. -/
def extendTimes (T : Finset Photon) (s : PhotonTimes T) : Times := fun i => if h :
    i ∈ T then s ⟨i,h⟩ else 1

/-- The regulator factor of the photons, with the measure `∏ dtᵢ / tᵢ`. -/
def regulatorFactor (P : Params) (T : Finset Photon) (s : PhotonTimes T) : ℂ :=
  ((setERegulator T P.m (P.mγ, P.Λ) (extendTimes T s) / ∏ i ∈ T, extendTimes T s i : ℝ) : ℂ)

/-- A function of the Schwinger parameters times the regulator factor. -/
def regulated (P : Params) (T : Finset Photon) (f : Times → ℂ) (s : PhotonTimes T) : ℂ :=
  regulatorFactor P T s * f (extendTimes T s)

/-- The regulated integral over the Schwinger parameters of the photons of `T`. -/
def timeIntegral (P : Params) (T : Finset Photon) (f : Times → ℂ) : ℂ :=
  ∫ s in orth (↥T), regulated P T f s

/-- The integrand in the Schwinger parameters and the momenta together. -/
def jointIntegrand (P : Params) (q : Projection) (z : ℝ) (u : PlacedWord) (a : u.Insertions)
    (y : PhotonTimes u.photons × Reference.PhotonMomenta u.w) : ℂ :=
  regulatorFactor P u.photons y.1 * (heatWeight u (extendTimes u.photons y.1) (contourShift P) y.2
      * spinFactor q u a z (contourShift P) y.2)

/-- **The shift of the contour is admissible**: positive, at most `1/16`, below both photon masses,
and small enough for four photons. -/
def ContourShiftBounds : Prop := ∀ P, Physical P → 0 < contourShift P ∧ contourShift P ≤ 1/16 ∧
  contourShift P * P.m < P.mγ ∧ contourShift P * P.m < P.Λ ∧ 4 * contourShift P < 1

/-- **No electron denominator vanishes on the contour**: its real part is at least half the shift.
-/
def HalfShiftLeReDenominator : Prop := ∀ q u, PlacedWord.IsFor u q → ∀ (b z : ℝ), 0 < b → b ≤ 1/16 →
  |z - 1| < b/2 → ∀ (x : Reference.PhotonMomenta u.w) (i : ℕ), i+1 < u.sites.length →
    let p := lineMomentum u z (shiftedMomenta u.w b x) i
    b/2 ≤ (dotV p p + 1).re

/-- One plus the norm of the momenta. -/
def momentumSize (w : List Photon) (x : Reference.PhotonMomenta w) : ℝ := 1 + ‖x‖

/-- **Decay of the electron line**: it is bounded by a constant over the size of the largest
momentum. -/
def NormSpinFactorLe : Prop := ∀ P, Physical P → ∀ q u, PlacedWord.IsFor u q → ∀ a, u.IsAllowed a →
  ∃ C : ℝ, 0 < C ∧ ∀ z, IsNearShell P q z → ∀ x,
    ‖spinFactor q u a z (contourShift P) x‖ ≤ C / momentumSize u.w x

/-- **The reference integrand is a sum over the places of the mass insertions**. -/
def ReferenceIntegrandEqSum : Prop := ∀ q u, PlacedWord.IsFor u q → ∀ (j k : ℕ), u.photonCount +
    j + k ≤ 4 →
  ∀ (z : ℝ) (t : Times) (x : Reference.PhotonMomenta u.w),
    referenceIntegrand q z u j k t x = ∑ a ∈ u.massOrders j k,
        heatWeight u t (1/16) x * spinFactor q u a z (1/16) x

/-- **Change of the contour at fixed Schwinger parameters**: the momentum integral is absolutely
convergent and the same for all shifts from `contourShift` to `1/16`. -/
def IntegralEqIntegralContourShift : Prop := ∀ P, Physical P → ∀ q u, PlacedWord.IsFor u q → ∀ a,
    u.IsAllowed a →
  ∀ z, IsNearShell P q z → ∀ t ∈ orth Photon, ∀ b ∈ Icc (contourShift P) (1/16 : ℝ),
  Integrable (fun x => heatWeight u t b x * spinFactor q u a z b x) ∧
    (∫ x, heatWeight u t b x * spinFactor q u a z b x) =
      ∫ x, heatWeight u t (contourShift P) x * spinFactor q u a z (contourShift P) x

/-- **The Schwinger form of the regulated photon propagators**, at fixed momenta. -/
def IntegralRegulatedHeatWeight : Prop := ∀ P, Physical P → ∀ u x,
  let g := fun s : PhotonTimes u.photons => regulatorFactor P u.photons s * heatWeight u
      (extendTimes u.photons s) (contourShift P) x
  IntegrableOn g (orth (↥u.photons)) ∧ (∫ s in orth (↥u.photons), g s) = regulatedPhotons P u x

/-- An integrable bound, uniform in the energy. -/
def majorant (w : List Photon) (x : Reference.PhotonMomenta w) : ℝ :=
  (momentumSize w x)⁻¹ * ∏ i, (1 + ‖x i‖ ^ 2)⁻¹ ^ 2

/-- The integral of the absolute value over the Schwinger parameters decays with the fourth power
of each momentum. -/
def IntegralNormHeatWeightLe : Prop := ∀ P, Physical P → ∀ u : PlacedWord,
  ∃ C : ℝ, 0 < C ∧ ∀ x,
    (∫ s in orth (↥u.photons), ‖regulatorFactor P u.photons s * heatWeight u (extendTimes u.photons
        s) (contourShift P) x‖) ≤
      C * ∏ i, (1 + ‖x i‖ ^ 2)⁻¹ ^ 2

/-- The bound `majorant` is integrable, for each word. -/
def IntegrableMajorant : Prop := ∀ w : List Photon, Integrable (majorant w)

/-- **Absolute convergence in the Schwinger parameters and the momenta together.** -/
def IntegrableJointIntegrand : Prop := ∀ P, Physical P → ∀ q u, PlacedWord.IsFor u q → ∀ a,
    u.IsAllowed a →
  ∀ z, IsNearShell P q z →
    IntegrableOn (jointIntegrand P q z u a) (orth (↥u.photons) ×ˢ univ) ∧
    Integrable (bareIntegrand P q z u a)

/-- **The integral over the Schwinger parameters of a word with mass insertions is its value at
fixed regulators.** -/
def TimeIntegralEqBareValue : Prop := ∀ P, Physical P → ∀ q u, PlacedWord.IsFor u q → ∀ a,
    u.IsAllowed a →
  ∀ z, IsNearShell P q z →
    let f := fun t => ∫ x, heatWeight u t (1/16) x * spinFactor q u a z (1/16) x
    IntegrableOn (regulated P u.photons f) (orth (↥u.photons)) ∧ timeIntegral P u.photons f =
        bareValue P q z u a

/-- **The regulated integral of a reference value** is the sum of the momentum integrals at fixed
regulators over the places of the mass insertions. The reference value depends on the parameters of
its own photons only. -/
def TimeIntegralTimeValue (W : WordValues) : Prop := ∀ P, Physical P → ∀ q u, PlacedWord.IsFor u q →
  ∀ j k, u.photonCount + j + k ≤ 4 → ∀ z, IsNearShell P q z →
    let f := timeValue W q z u j k
    IntegrableOn (regulated P u.photons f) (orth (↥u.photons)) ∧
    timeIntegral P u.photons f = ∑ a ∈ u.massOrders j k, bareValue P q z u a ∧
    ∀ t ∈ orth Photon, ∀ t' ∈ orth Photon, (∀ i ∈ u.photons, t i = t' i) → f t = f t'

/-- A renaming of the photons does not change the value of a placed word: the places of the mass
insertions correspond, and so do the values. -/
def BareValueRename : Prop := ∀ P, Physical P → ∀ q u v, PlacedWord.IsFor u q →
    PlacedWord.IsFor v q →
  ∀ π : Equiv.Perm Photon, v.w = u.w.map π → v.p = u.p →
  ∀ j k, u.photonCount + j + k ≤ 4 → ∀ z, IsNearShell P q z →
    (∑ a ∈ u.massOrders j k, bareValue P q z u a) = ∑ a ∈ v.massOrders j k, bareValue P q z v a

/-- Coefficients of the powers of `x = e²/(16π²)`. -/
abbrev Coefficients := ℕ → ℂ

/-- The coefficients of `1`. -/
def unitCoefficients : Coefficients := fun n => if n = 0 then 1 else 0

/-- The product of two series, as coefficients. -/
def convolution (a b : Coefficients) : Coefficients := fun n => ∑ i ∈ Finset.range (n+1),
    a i * b (n-i)

/-- The powers of a series. -/
def convolutionPower (a : Coefficients) : ℕ → Coefficients
  | 0 => unitCoefficients
  | j+1 => convolution a (convolutionPower a j)

/-- The inverse of a series with constant term one, up to the fourth power. -/
def reciprocal (a : Coefficients) : Coefficients := ∑ j ∈ Finset.range 5,
    convolutionPower (unitCoefficients - a) j

/-- Two sequences of coefficients agree up to the index `n`. -/
def AgreeUpTo (n : ℕ) (a b : Coefficients) : Prop := ∀ i ≤ n, a i = b i

/-- The sum over all words with `n` photons, with `j` mass insertions before the external vertex
and `k` after it. -/
def massJetSplit (P : Params) (q : Projection) (z : ℝ) (j k : ℕ) : Coefficients := fun n =>
  if n+j+k ≤ 4 then
    ∑ u ∈ representatives (isVertex q) n, ∑ a ∈ u.massOrders j k, bareValue P q z u a
  else 0

/-- The sum over all words with `n` photons and `d` mass insertions. -/
def massJet (P : Params) (q : Projection) (z : ℝ) (d : ℕ) : Coefficients :=
  ∑ j ∈ Finset.range (d+1), massJetSplit P q z j (d-j)

/-- The sum over all words, with the mass series `H` in place of the mass insertions. -/
def withMass (P : Params) (q : Projection) (z : ℝ) (H : Coefficients) : Coefficients :=
  ∑ d ∈ Finset.range 5, convolution (massJet P q z d) (convolutionPower H d)

/-- The solution of the mass condition, order by order. -/
def bareMassSeries (P : Params) : Coefficients := (fun H => -withMass P .self 1 H)^[4] 0

/-- The series of the charge with the mass series `H`. -/
def chargeSeries (P : Params) (H : Coefficients) : Coefficients := unitCoefficients +
    withMass P .charge 1 H

/-- The factor from units of the electron mass and powers of `x` to physical units. -/
def unitFactor (P : Params) (q : Projection) (n : ℕ) : ℂ :=
  (if q = .self then -(P.m : ℂ) else P.e) * loopFactor P ^ n

/-- The electron counterterm of level `i - 1` as the coefficient of `x ^ i`; `0` for `i = 0`. -/
def countertermCoeff (d : Fields → ℕ → ℝ) : Coefficients := fun i =>
  if i = 0 then 0 else (16 * (Real.pi : ℂ)^2)^i * (d electron (i-1) : ℂ)

/-- The coefficients of `1 + δ₁`. -/
def vertexSeries (D : Ct) : Coefficients := unitCoefficients + countertermCoeff D.d₁

/-- The coefficients of `1 + δ₂`. -/
def kineticSeries (D : Ct) : Coefficients := unitCoefficients + countertermCoeff D.d₂

/-- The coefficients of `δ_m - δ₂`: the part of an electron counterterm that is a mass insertion.
-/
def insertionSeries (D : Ct) : Coefficients := countertermCoeff D.dm - countertermCoeff D.d₂

/-- The mass insertions after the summation of the wave function counterterms: `U / K`. -/
def massSeries (D : Ct) : Coefficients := convolution (insertionSeries D) (reciprocal
    (kineticSeries D))

/-- `δ₁ = δ₂` at the first two levels. -/
def HasLowerWard (D : Ct) : Prop := ∀ k ≤ 1, D.d₁ electron k = D.d₂ electron k

/-- The difference of `δ₁` and `δ₂` at the third level. -/
def wardDefect (D : Ct) : ℂ := vertexSeries D 3 - kineticSeries D 3

/-- The term that is left at order four if `δ₁` and `δ₂` differ at the third level. -/
def wardCorrection (P : Params) (D : Ct) := 2 * wardDefect D * massJet P .pauli 1 0 1

/-- The counterterms at a vertex: the level of the vertex counterterm plus one, or `0`, and the
levels plus one of the electron counterterms on the line after it, in order. -/
abbrev SiteContacts := ℕ × List ℕ

/-- `SiteContacts` for each vertex of a word. -/
abbrev Contacts := List SiteContacts

/-- The lists of electron counterterms on one line with total order at most three. -/
def lineContacts : List (List ℕ) := [[],[1],[2],[1,1],[3],[1,2],[2,1],[1,1,1]]

/-- The counterterms of order at most `d` at one vertex. -/
def siteContactsUpTo (d : ℕ) : List SiteContacts :=
  ((List.range (d+1)).flatMap fun v => lineContacts.map fun L => (v,L)).filter
    fun t => t.1 + t.2.sum ≤ d

/-- The counterterms of total order `d` on `m` vertices, with none on a line after the last vertex.
-/
def contactsOfOrder : ℕ → ℕ → List Contacts
  | 0, d => if d = 0 then [[]] else []
  | 1, d => [[(d,[])]]
  | m+2, d => (siteContactsUpTo d).flatMap fun t =>
      (contactsOfOrder (m+1) (d - (t.1 + t.2.sum))).map (t :: ·)

/-- The counterterms at vertex `i`. -/
def contactsAt (r : Contacts) (i : ℕ) : SiteContacts := r[i]?.getD (0,[])

/-- The electron counterterm of order `r` in units of the electron mass, with its derivative in the
transfer. -/
def contactVertex (D : Ct) (p : Reference.ComplexMomentum) (c : ℂ) (b : Fin 3) (r : ℕ) : SeCtDual :=
  ⟨countertermCoeff D.d₂ r • slashV p + countertermCoeff D.dm r • (1 : SeSpinMatrix),
      (countertermCoeff D.d₂ r * c) • gamma b.succ⟩

/-- A line with contacts: `Y B Y ⋯ B Y`. -/
def lineWithContacts (Y : SeCtDual) (B : ℕ → SeCtDual) (L : List ℕ) :=
  Y * (L.map (fun r => B r * Y)).reverse.prod

/-- The lines of a word with their electron counterterms. -/
def dressedLine (D : Ct) (r : Contacts) : LineFactor := fun i p c b =>
  lineWithContacts (-seCtProp c p b) (contactVertex D p c b) (contactsAt r i).2

/-- The electron line of an entry, read by `q`. -/
def entrySpinFactor (P : Params) (D : Ct) (q : Projection) (z : ℝ) (u : PlacedWord) (r :
    Contacts) (y : Reference.PhotonMomenta u.w) :=
  projection q (lineMatrix u z (shiftedMomenta u.w (contourShift P) y) (fun i => vertexSeries D
      (contactsAt r i).1) (dressedLine D r))

/-- The integrand of an entry in units of the electron mass. -/
def entryIntegrand (P : Params) (D : Ct) (q : Projection) (z : ℝ) (u : PlacedWord) (r :
    Contacts) (y : Reference.PhotonMomenta u.w) :=
  regulatedPhotons P u y * entrySpinFactor P D q z u r y

/-- The momentum integral of an entry in units of the electron mass. -/
def entryValue (P : Params) (D : Ct) (q : Projection) (z : ℝ) (u : PlacedWord) (r : Contacts) : ℂ :=
  ∫ y, entryIntegrand P D q z u r y

/-- The coefficient of the power `k + 1` of the propagator in a line with the counterterms of a
list. -/
def insertionCoeff (D : Ct) : List ℕ → ℕ → ℂ
  | [], k => unitCoefficients k
  | r :: rs, k => -countertermCoeff D.d₂ r * insertionCoeff D rs k +
      if k = 0 then 0 else insertionSeries D r * insertionCoeff D rs (k-1)

/-- The factor of a word with given counterterms, after the electron counterterms are written as
mass insertions. -/
def insertionWeight (D : Ct) (u : PlacedWord) (r : Contacts) (a : u.Insertions) : ℂ :=
  ∏ i : Fin u.sites.length, vertexSeries D (contactsAt r i).1 * insertionCoeff D (contactsAt r i).2
      (a i).val

/-- The mass insertions that can come from counterterms of total order `d`. -/
def insertionPatterns (u : PlacedWord) (d : ℕ) : Finset u.Insertions :=
  Finset.univ.filter fun a => u.IsAllowed a ∧ u.insertionCount a ≤ d

/-- A counterterm between two lines is a sum of one line and of two lines. -/
def ContactBetweenLines : Prop := ∀ D p c b r, dotV p p + 1 ≠ 0 →
  let Y := -seCtProp c p b
  Y * contactVertex D p c b r * Y = -(countertermCoeff D.d₂ r • Y) + insertionSeries D r • (Y ^ 2)

/-- A line with a list of counterterms as a sum of powers of the propagator. -/
def LineWithContactsEq : Prop := ∀ D p c b L, dotV p p + 1 ≠ 0 →
  let Y := -seCtProp c p b
  lineWithContacts Y (contactVertex D p c b) L =
    ∑ k ∈ Finset.range (L.length+1), insertionCoeff D L k • (Y ^ (k+1))

/-- The integrand of an entry is a sum over mass insertions. -/
def EntryIntegrandEqSum : Prop := ∀ P D, Physical P → ∀ q z, IsNearShell P q z → ∀ u,
    PlacedWord.IsFor u q →
  ∀ d, u.photonCount + d ≤ 4 → ∀ r ∈ contactsOfOrder u.sites.length d, ∀ y,
  entryIntegrand P D q z u r y =
    ∑ a ∈ insertionPatterns u d, insertionWeight D u r a * bareIntegrand P q z u a y

/-- **The value of an entry with counterterms is a sum of values of its word with mass
insertions.** -/
def EntryValueEqSum : Prop := ∀ P D, Physical P → ∀ q z, IsNearShell P q z → ∀ u,
    PlacedWord.IsFor u q →
  ∀ d, u.photonCount + d ≤ 4 → ∀ r ∈ contactsOfOrder u.sites.length d,
  Integrable (entryIntegrand P D q z u r) ∧
    entryValue P D q z u r = ∑ a ∈ insertionPatterns u d,
        insertionWeight D u r a * bareValue P q z u a

/-- All lists of counterterms of order `d` on one line together give the coefficient of `H ^ k /
K`. -/
def SumInsertionCoeff : Prop := ∀ D d k, d ≤ 3 →
  (((lineContacts.filter fun L => L.sum == d).map fun L => insertionCoeff D L k).sum) =
    convolution (reciprocal (kineticSeries D)) (convolutionPower (massSeries D) k) d

/-- The factor of a chain with `n` lines and `k` mass insertions, summed over all counterterms. -/
def chainWeight (D : Ct) (n k : ℕ) : Coefficients :=
  convolution (vertexSeries D) (convolution (convolutionPower (convolution (vertexSeries D)
      (reciprocal (kineticSeries D))) n) (convolutionPower (massSeries D) k))

/-- All counterterms of order `d` on a word together give `chainWeight`. -/
def SumInsertionWeight : Prop := ∀ D q u, PlacedWord.IsFor u q → ∀ d, u.photonCount + d ≤ 4 →
    ∀ a ∈ insertionPatterns u d,
  ((contactsOfOrder u.sites.length d).map fun r => insertionWeight D u r a).sum =
    chainWeight D (u.sites.length-1) (u.insertionCount a) d

/-- If `δ₁ = δ₂` at the first two levels, the vertices and lines cancel, up to the difference at
the third level. -/
def ChainWeightEq : Prop := ∀ D, HasLowerWard D → ∀ n k d, d ≤ 3 →
  chainWeight D n k d = convolution (vertexSeries D) (convolutionPower (massSeries D) k) d +
    if d = 3 ∧ k = 0 then (n : ℂ) * wardDefect D else 0

/-- The sum over all entries of order `n` with at least one photon. -/
def loopSum (P : Params) (D : Ct) (q : Projection) (z : ℝ) (n : ℕ) : ℂ :=
  ∑ l ∈ Finset.Icc 1 n, ∑ u ∈ representatives (isVertex q) l,
    ((contactsOfOrder u.sites.length (n-l)).map (entryValue P D q z u)).sum

/-- The entry of order `n` without photons. -/
def treeValue (D : Ct) (q : Projection) (z : ℝ) (n : ℕ) : ℂ :=
  match q with
  | .self => countertermCoeff D.dm n - (z : ℂ) * countertermCoeff D.d₂ n
  | .charge => vertexSeries D n
  | .pauli => 0

/-- The sum over all entries of order `n`. -/
def orderSum (P : Params) (D : Ct) (q : Projection) (z : ℝ) (n : ℕ) :=
  treeValue D q z n + loopSum P D q z n

/-- The orders in `x` that occur: `1` to `4` for the magnetic moment, `1` to `3` for the charge and
the self-energy. -/
def IsOrderFor (q : Projection) (n : ℕ) : Prop :=
  1 ≤ n ∧ n ≤ if q = .pauli then 4 else 3

/-- **The sum over all entries is the series with the mass series in place of the mass
insertions**, times `1 + δ₁`; at order four a term with the difference of `δ₁` and `δ₂` at the
third level is left. -/
def LoopSumEq : Prop := ∀ P D, Physical P → HasLowerWard D → ∀ q z, IsNearShell P q z → ∀ n,
    IsOrderFor q n →
  loopSum P D q z n = convolution (vertexSeries D) (withMass P q z (massSeries D)) n +
    if q = .pauli ∧ n = 4 then wardCorrection P D else 0

open scoped QED.TwoLoop.Enumeration

variable {v : ℕ}

/-- The vertices along the electron line, from the incoming end. -/
def CatalogueEntry.lineOrder (r : CatalogueEntry v) : List (Fin r.N) :=
  (List.range r.N).filterMap fun j =>
    Sum.elim (fun _ => none) (fun t => some t.val)
      ((r.C.1.1.symm^[j+1]) (.inl 0))

/-- One plus the place of the other end of the photon at a vertex; `0` for the external photon and
for electron counterterms. -/
def CatalogueEntry.partner (r : CatalogueEntry v) (t : Fin r.N) : ℕ :=
  if h : 0 < (r.kinds t).photonSlots then
    Sum.elim (fun _ => 0) (fun s => r.lineOrder.idxOf s.1 + 1) (r.C.1.2 (.inr ⟨t,⟨0,h⟩⟩))
  else 0

/-- The order in `e` and the partner of each vertex along the line. -/
def CatalogueEntry.code (r : CatalogueEntry v) : List (ℕ × ℕ) :=
  r.lineOrder.map fun i => (OpenCatalogue.cost r.g i, r.partner i)

/-- The members of a table with one open line and no closed loop. -/
def openRows {k : ℕ} (T : Campaign.Source.Table 1 0 k) : List (CatalogueEntry 0) :=
  (List.range (k+1)).flatMap fun N =>
    ((T.rows N).filter fun r => decide (IsOpenSelfEnergy r.rep)).map fun r =>
        ⟨N,r.kinds,r.rep,r.grad⟩

/-- The self-energy graphs with `N` vertices of the kind `k` at the first order. -/
def firstRows (N : ℕ) (k : QED.Wick.VertexKind) : List (CatalogueEntry 0) :=
  let κ : Fin N → QED.Wick.VertexKind := fun _ => k
  let L := (Finset.univ : Finset (Contraction 1 0 κ)).toList
  (L.map (fun C => (⟨N,κ,C,0⟩ : CatalogueEntry 0))).filter fun r =>
    decide (IsOnePI r.C ∧ IsOpenSelfEnergy r.C ∧ r.lineOrder = (List.finRange r.N).reverse)

open QED.OrderNine.Campaign.Source in
/-- The irreducible self-energy graphs of order `e ^ (2n)` with one open line and no closed loop,
with all counterterms, for `n ≤ 3`. -/
def selfEnergyCatalogue : ℕ → List (CatalogueEntry 0)
  | 1 => firstRows 1 .fermionCt ++ firstRows 2 .gauge
  | 2 => openRows SigmaTwo.table
  | 3 => openRows Sigma.table
  | _ => []

/-- The vertices and electron counterterms along the line: the order in `e` and the photon. -/
def nodes (u : PlacedWord) (r : Contacts) : List (ℕ × Option Photon) :=
  (u.sites.zip r).flatMap fun t =>
    (2*t.2.1 + 1, t.1) :: t.2.2.map (fun k => (2*k,none))

/-- The code of the entry that `(u, r)` describes. -/
def wordCode (u : PlacedWord) (r : Contacts) : List (ℕ × ℕ) :=
  let a := nodes u r
  (List.range a.length).map fun i =>
    let t := a[i]?.getD (0,none)
    (t.1, match t.2 with
      | none => 0
      | some l => match (List.range a.length).find? (fun j =>
          j != i && (a[j]?.getD (0,none)).2 == some l) with
        | none => 0
        | some j => j+1)

/-- The code of the entry without photons. -/
def treeCode (vertex : Bool) (n : ℕ) : List (ℕ × ℕ) :=
  [(2*n + if vertex then 1 else 0, 0)]

/-- The codes of all entries of order `n`. -/
def codeList (vertex : Bool) (n : ℕ) : List (List (ℕ × ℕ)) :=
  treeCode vertex n :: (List.range n).flatMap fun i =>
    (representatives vertex (i+1)).toList.flatMap fun u =>
      (contactsOfOrder u.sites.length (n-(i+1))).map (wordCode u)

/-- `(u, r)` describes an entry of order `n` with at least one photon. -/
def IsEntry (q : Projection) (n : ℕ) (u : PlacedWord) (r : Contacts) : Prop :=
  1 ≤ u.photonCount ∧ u.photonCount ≤ n ∧ u ∈ representatives (isVertex q) u.photonCount ∧
      r ∈ contactsOfOrder u.sites.length (n-u.photonCount)

/-- The photons of the graph `e` are those of the word `u`, with the counterterms `r`: a numbering
of the photon lines that respects the order along the electron line. -/
def HasWiring (e : CatalogueEntry v) (u : PlacedWord) (r : Contacts) : Prop :=
  e.lineOrder.Perm (List.finRange e.N) ∧ e.N = (nodes u r).length ∧
  (e.lineOrder.map (OpenCatalogue.cost e.g)) = (nodes u r).map Prod.fst ∧
  ∃ ρ : ↥u.photons ≃ PhotonLine e.C, ∀ i : ↥u.photons,
    let a := e.lineOrder.idxOf (ρ i).1.1
    let b := e.lineOrder.idxOf (ρ i).head.1
    (∀ j < e.N, ((nodes u r)[j]?.getD (0,none)).2 = some i.val ↔ j = a ∨ j = b) ∧
    ∀ j < e.N, (((nodes u r).take (j+1)).map Prod.snd).count (some i.val) = 1 ↔
      min a b ≤ j ∧ j < max a b

/-- **The codes of the self-energy graphs are those of the words with counterterms**, each as
often. -/
def SelfEnergyCodes : Prop := ∀ n, 1 ≤ n → n ≤ 3 →
  ((selfEnergyCatalogue n).map CatalogueEntry.code).Perm (codeList false n)

/-- **The codes of the vertex graphs are those of the placed words with counterterms**, each as
often. -/
def VertexCodes : Prop := ∀ n, 1 ≤ n → n ≤ 4 →
  ((vertexCatalogue n).map CatalogueEntry.code).Perm (codeList true n)

/-- Each graph of the catalogues is irreducible, has one open line and no closed loop, has the
right order, and the sign of its photon and electron pairing is `1`. -/
def CatalogueFacts : Prop := (∀ n, 1 ≤ n → n ≤ 3 → ∀ r ∈ selfEnergyCatalogue n,
    IsOnePI r.C ∧ IsOpenSelfEnergy r.C ∧ Graded.gradedOrder r.kinds r.g = 2*n ∧ fermionSign r.C =
        1) ∧
  ∀ n, 1 ≤ n → n ≤ 4 → ∀ r ∈ vertexCatalogue n,
    IsOnePI r.C ∧ ThreeLoop.IsOpenLineOnly r.C ∧ Graded.gradedOrder r.kinds r.g = 2*n+1 ∧
    r.lineOrder = (List.finRange r.N).reverse ∧ fermionSign r.C = 1

/-- A graph with the code of a word with counterterms has the photon lines of the word. -/
def HasWiringOfCode : Prop := ∀ q n, IsOrderFor q n → ∀ u r, IsEntry q n u r → u.IsFor q ∧
  (∀ e ∈ selfEnergyCatalogue n, q = .self → e.code = wordCode u r → HasWiring e u r) ∧
  (∀ e ∈ vertexCatalogue n, q ≠ .self → e.code = wordCode u r → HasWiring e u r)

/-- The trace of a self-energy with `1 + γ⁰`, over four. -/
def restTrace (A : SeSpinMatrix) : ℂ := Matrix.trace (sdRestSpinSum * A) / 4

/-- The self-energy of a graph at rest, at energy `m z`. -/
def entrySelfEnergy (P : Params) (D : Ct) (s : CatalogueEntry 0) (z ε : ℝ) : ℂ :=
  let p := restMomentum (P.m*z)
  restTrace (Matrix.of fun i j => (1/Complex.I) *
    Graded.contractionValue {P with ε} (flavors P) D s.C s.g ![p] ![p] ![] ![i] ![j] ![])

/-- The sum of all self-energy graphs of order `n` with one open line. -/
def openSelfEnergy (P : Params) (D : Ct) (n : ℕ) (z ε : ℝ) : ℂ :=
  restTrace (Graded.selfEnergySelPart {P with ε} (flavors P) D
    (fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C) electron n (restMomentum (P.m*z)))

/-- The sum of all vertex graphs of order `n` with one open line. -/
def openVertex (P : Params) (D : Ct) (n : ℕ) (ε : ℝ) : VertexFun :=
  Graded.familyVertex {P with ε} (flavors P) D
    (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) (2*n+1)

/-- The sum of all open self-energy graphs is the sum over the catalogue. -/
def OpenSelfEnergyEqSum : Prop := ∀ P D, Physical P → ∀ n, 1 ≤ n → n ≤ 3 → ∀ z ε, 0 < ε →
  openSelfEnergy P D n z ε = ((selfEnergyCatalogue n).map (fun s => entrySelfEnergy P D s z ε)).sum

/-- The sum of all open vertex graphs is the sum over the catalogue. -/
def OpenVertexEqSum : Prop := ∀ P D, Physical P → ∀ n, 1 ≤ n → n ≤ 4 →
  openVertex P D n = ((vertexCatalogue n).map (entryVertex P D)).sum

/-- The electron counterterm of level `r - 1` with its power of `e²`; `0` for `r = 0`. -/
def gradedCounterterm (P : Params) (d : Fields → ℕ → ℝ) (r : ℕ) : ℂ :=
  if r = 0 then 0 else ((P.e : ℂ)^(2*r)) * (d electron (r-1) : ℂ)

/-- The factor of a vertex, `i e` or its counterterm. -/
def vertexFactor (P : Params) (D : Ct) (r : Contacts) (i : ℕ) :=
  let k := (contactsAt r i).1
  Complex.I * (P.e : ℂ) * (if k = 0 then 1 else gradedCounterterm P D.d₁ k)

/-- The electron propagator with the factor `1/i` at the Feynman prescription `ε`, and `m` times
its derivative in the transfer. -/
def electronFactor (P : Params) (ε : ℝ) (p : Reference.ComplexMomentum) (c : ℂ) (b : Fin 3) :
    SeCtDual :=
  let m : ℂ := P.m
  let d := dotV p p + m^2 - (ε : ℂ) * Complex.I
  let A := d⁻¹ • (m • (1 : SeSpinMatrix) - slashV p)
  (1/Complex.I) • (⟨A, (-(m*c) / d) • gamma b.succ -
    (2 * p b.succ * m * c / d) • A⟩ : SeCtDual)

/-- The electron counterterm vertex in physical units, with `m` times its derivative in the
transfer. -/
def insertionFactor (P : Params) (D : Ct) (p : Reference.ComplexMomentum) (c : ℂ) (b : Fin 3) (r :
    ℕ) : SeCtDual :=
  let m : ℂ := P.m
  let a := gradedCounterterm P D.d₂ r
  let d := gradedCounterterm P D.dm r
  (-Complex.I) • (⟨a • slashV p + (d*m) • (1 : SeSpinMatrix),
    (a*m*c) • gamma b.succ⟩ : SeCtDual)

/-- The lines of an entry in physical units. -/
def physicalLine (P : Params) (D : Ct) (r : Contacts) (ε : ℝ) : LineFactor := fun i p c b =>
  lineWithContacts (electronFactor P ε p c b) (insertionFactor P D p c b) (contactsAt r i).2

/-- The regulated photon propagator without the metric. -/
def photonDifference (P : Params) (ε : ℝ) (p : Reference.ComplexMomentum) : ℂ :=
  (dotV p p + (P.mγ : ℂ)^2 - (ε : ℂ)*Complex.I)⁻¹ -
  (dotV p p + (P.Λ : ℂ)^2 - (ε : ℂ)*Complex.I)⁻¹

/-- The integrand of an entry in physical units, before the rotation of the energies. -/
def physicalKernel (P : Params) (D : Ct) (q : Projection) (z : ℝ) (u : PlacedWord) (r : Contacts)
    (ε : ℝ) (ξ : Photon → Reference.ComplexMomentum) : ℂ :=
  (1/Complex.I) / (2 * (Real.pi : ℂ)) ^ (4*u.photonCount) *
    ((∏ i : ↥u.photons, (1/Complex.I) * photonDifference P ε (ξ i)) *
    projection q (lineMatrix u (P.m*z) ξ (vertexFactor P D r) (physicalLine P D r ε)))

/-- The photon momenta before the rotation of the energies, with the sign of the routing. -/
def unrotatedMomenta (l : ℕ) (y : Fin l → Momentum) (i : Photon) : Reference.ComplexMomentum :=
  if h : i.val < l then (fun μ => -(y ⟨i.val,h⟩ μ : ℂ)) else 0

/-- The integrand of an entry in physical units on the shifted contour, at `ε = 0`. -/
def physicalIntegrand (P : Params) (D : Ct) (q : Projection) (z : ℝ) (u : PlacedWord) (r : Contacts)
    (y : Reference.PhotonMomenta u.w) :=
  Complex.I ^ u.photonCount * physicalKernel P D q z u r 0 (shiftedMomenta u.w (P.m * contourShift
      P) y)

/-- The momentum integral of an entry in physical units. -/
def physicalValue (P : Params) (D : Ct) (q : Projection) (z : ℝ) (u : PlacedWord) (r : Contacts) :=
  ∫ y, physicalIntegrand P D q z u r y

/-- The counterterms in powers of `x`. -/
def GradedCountertermEq : Prop := ∀ P, Physical P → ∀ r d, gradedCounterterm P d r =
    loopFactor P ^ r * countertermCoeff d r

/-- The electron propagator in units of the electron mass. -/
def ElectronFactorSmul : Prop := ∀ P, Physical P → ∀ p c b, dotV p p + 1 ≠ 0 →
  electronFactor P 0 ((P.m : ℂ) • p) c b =
    (Complex.I / P.m) • (-seCtProp c p b)

/-- A line with its electron counterterms in units of the electron mass. -/
def PhysicalLineSmul : Prop := ∀ P D, Physical P → ∀ p c b r i, dotV p p + 1 ≠ 0 →
  physicalLine P D r 0 i ((P.m : ℂ) • p) c b =
    ((Complex.I / P.m) * loopFactor P ^ (contactsAt r i).2.sum) • dressedLine D r i p c b

/-- **The integrand of an entry in units of the electron mass.** -/
def PhysicalIntegrandSmul : Prop := ∀ P D, Physical P → ∀ q n, IsOrderFor q n → ∀ z,
    IsNearShell P q z →
  ∀ u r, IsEntry q n u r → ∀ y : Reference.PhotonMomenta u.w,
  (P.m : ℂ) ^ (4*u.photonCount) * physicalIntegrand P D q z u r (P.m • y) =
    unitFactor P q n * entryIntegrand P D q z u r y

/-- **The momentum integral of an entry converges absolutely**, and its value in physical units is
`unitFactor` times the value in units of the electron mass. -/
def PhysicalValueEq : Prop := ∀ P D, Physical P → ∀ q n, IsOrderFor q n → ∀ z, IsNearShell P q z →
  ∀ u r, IsEntry q n u r → Integrable (physicalIntegrand P D q z u r) ∧
    physicalValue P D q z u r = unitFactor P q n * entryValue P D q z u r

/-- The integrand before the rotation of the energies. -/
def unrotatedIntegrand (P : Params) (D : Ct) (q : Projection) (z : ℝ) (u : PlacedWord) (r :
    Contacts)
    (ε : ℝ) (y : Fin u.photonCount → Momentum) :=
  physicalKernel P D q z u r ε (unrotatedMomenta u.photonCount y)

/-- **The self-energy of a graph is the integral of its word** at the Feynman prescription `ε`,
with the energies integrated first. -/
def EntrySelfEnergyEqIntegral : Prop := ∀ P D, Physical P → ∀ n, IsOrderFor .self n →
  ∀ u r, IsEntry .self n u r → ∀ e ∈ selfEnergyCatalogue n, e.code = wordCode u r →
  ∀ z, IsNearShell P .self z → ∀ ε, 0 < ε →
    TwoLoop.jointEnergyFirstIntegrable u.photonCount (unrotatedIntegrand P D .self z u r ε) ∧
    entrySelfEnergy P D e z ε =
      TwoLoop.jointEnergyFirstIntegral u.photonCount (unrotatedIntegrand P D .self z u r ε)

/-- The integrand after the rotation of the energies and the shift of the contour, at the Feynman
prescription `ε`. -/
def rotatedIntegrand (P : Params) (D : Ct) (q : Projection) (z : ℝ) (u : PlacedWord) (r : Contacts)
    (ε : ℝ) (y : Reference.PhotonMomenta u.w) :=
  Complex.I ^ u.photonCount * physicalKernel P D q z u r ε (shiftedMomenta u.w (P.m * contourShift
      P) y)

/-- **The rotation of the photon energies** at a fixed Feynman prescription `ε`. -/
def IntegralRotate : Prop := ∀ P D, Physical P → ∀ q n, IsOrderFor q n → q ≠ .pauli →
  ∀ u r, IsEntry q n u r → ∀ z, IsNearShell P q z → ∀ ε, 0 < ε →
  TwoLoop.jointEnergyFirstIntegrable u.photonCount (unrotatedIntegrand P D q z u r ε) →
    Integrable (rotatedIntegrand P D q z u r ε) ∧
    TwoLoop.jointEnergyFirstIntegral u.photonCount (unrotatedIntegrand P D q z u r ε) =
      ∫ y, rotatedIntegrand P D q z u r ε y

/-- The integrand after the rotation has an integrable bound that does not depend on `ε`. -/
def NormRotatedIntegrandLe : Prop := ∀ P D, Physical P → ∀ q n, IsOrderFor q n → q ≠ .pauli →
  ∀ u r, IsEntry q n u r → ∀ z, IsNearShell P q z →
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ y,
      ‖rotatedIntegrand P D q z u r ε y‖ ≤ C * majorant u.w y

/-- The limit `ε → 0⁺` after the rotation. -/
def TendstoIntegralRotatedIntegrand : Prop := ∀ P D, Physical P → ∀ q n, IsOrderFor q n →
    q ≠ .pauli →
  ∀ u r, IsEntry q n u r → ∀ z, IsNearShell P q z →
    Tendsto (fun ε => ∫ y, rotatedIntegrand P D q z u r ε y) (𝓝[>] 0)
      (𝓝 (physicalValue P D q z u r))

open QED.OpenCatalogue.Routing (Standard Marked) in
/-- **The integrand of a graph is that of its word**: for an entry of the catalogue with the code
of `(u, r)`, the integrand of `Standard.soft` on the shifted contour is `physicalIntegrand`, after
a numbering of the photons and a change of sign of all momenta. -/
def IntegrandEqPhysicalIntegrand : Prop := ∀ P D, Physical P → ∀ n, IsOrderFor .pauli n →
  ∀ u r, IsEntry .pauli n u r → ∀ m (R : ChainProof.SetCLink.RepC (m+1)),
  R ∈ OpenCatalogue.entries (2*n+1) (m+1) →
    (⟨m+1,R.kinds,R.rep,R.grad⟩ : CatalogueEntry 1).code = wordCode u r →
    ∀ h : Standard R.rep, ∃ (π : ↥u.photons ≃ Fin u.photonCount)
      (d : Fin u.photonCount ≃ PhotonLine R.rep) (tag : Fin (m+1) → Fin u.photonCount) (ht :
          Marked d tag),
      ∀ y : Reference.PhotonMomenta u.w,
        (1/Complex.I) * Complex.I ^ u.photonCount *
          h.integrand P (flavors P) D d (h.layout d ht) R.grad (fun _ => -(P.m * contourShift P))
            (fun j => -y (π.symm j)) = physicalIntegrand P D .pauli 1 u r y

/-- A numbering of the photons with a change of sign of all momenta preserves the volume. -/
def MeasurePreservingNegReindex : Prop := ∀ (u : PlacedWord) (π : ↥u.photons ≃ Fin u.photonCount),
  MeasurePreserving (fun y : Reference.PhotonMomenta u.w => fun j => -y (π.symm j)) volume volume

/-- **The magnetic moment of a graph with its counterterms**: the vertex of an entry has the limit
`ε → 0⁺` near zero momentum transfer, this limit is differentiable there, and its projection on the
Pauli form factor is `physicalValue`. -/
def SoftEntryVertex : Prop := ∀ P D, Physical P → ∀ n, IsOrderFor .pauli n → ∀ u r,
    IsEntry .pauli n u r →
  ∀ e ∈ vertexCatalogue n, e.code = wordCode u r →
    Soft P.m (entryVertex P D e) (physicalValue P D .pauli 1 u r)

/-- The graphs without photons: their self-energy, their charge, and their magnetic moment, which
is zero. -/
def EntryTreeCode : Prop := ∀ P D, Physical P →
  (∀ n, IsOrderFor .self n → ∀ e ∈ selfEnergyCatalogue n, e.code = treeCode false n → ∀ z,
      IsNearShell P .self z →
    ∀ ε, 0 < ε → entrySelfEnergy P D e z ε = unitFactor P .self n * treeValue D .self z n) ∧
  ∀ n, 1 ≤ n → n ≤ 4 → ∀ e ∈ vertexCatalogue n, e.code = treeCode true n →
    (∀ ε, 0 < ε → chargeTrace P.m (entryVertex P D e) ε =
      unitFactor P .charge n * treeValue D .charge 1 n) ∧ Soft P.m (entryVertex P D e) 0

/-- The conditions on the counterterms through order `h`. -/
def ShellConditions (P : Params) (D : Ct) (h : ℕ) : Prop :=
  if h = 2 then IsOnShellTwo P D else IsOpenLineOnShell P D

/-- **`δ₁ = δ₂` at the first two levels** follows from the conditions on the counterterms at the
first two orders. -/
def HasLowerWardOfConditions : Prop := ∀ P D, Physical P → IsOnShellTwo P D → HasLowerWard D

/-- **The self-energy near the shell** has the limit `ε → 0⁺` given by the sum over all entries,
through order `h`. -/
def TendstoOpenSelfEnergy (h : ℕ) : Prop := ∀ P D, Physical P → ∀ n, 1 ≤ n → n ≤ h →
  ∀ z, IsNearShell P .self z →
    Tendsto (openSelfEnergy P D n z) (𝓝[>] 0) (𝓝 (unitFactor P .self n * orderSum P D .self z n))

/-- **The charge of the vertex at rest** has the limit `ε → 0⁺` given by the sum over all entries,
through order `h`. -/
def TendstoOpenVertex (h : ℕ) : Prop := ∀ P D, Physical P → ∀ n, 1 ≤ n → n ≤ h →
  Tendsto (chargeTrace P.m (openVertex P D n)) (𝓝[>] 0)
    (𝓝 (unitFactor P .charge n * orderSum P D .charge 1 n))

/-- The conditions on the counterterms say that the sums over all entries vanish, through order
`h`. -/
def OrderSumEqZero (h : ℕ) : Prop := ∀ P D, Physical P → ShellConditions P D h → ∀ n, 1 ≤ n →
    n ≤ h →
  orderSum P D .self 1 n = 0 ∧ orderSum P D .charge 1 n = 0

/-- The mass series solves the mass condition, and `1 + δ₁` is the inverse of the charge series,
through order `h`. -/
def MassSeriesEquation (h : ℕ) : Prop := ∀ P D, Physical P → ShellConditions P D h →
  AgreeUpTo h (massSeries D) (-withMass P .self 1 (massSeries D)) ∧
    AgreeUpTo h (convolution (vertexSeries D) (chargeSeries P (massSeries D))) unitCoefficients

/-- The mass condition has only one solution, order by order. -/
def BareMassSeriesUnique : Prop := ∀ P, Physical P → ∀ h ≤ 3, ∀ a : Coefficients,
  AgreeUpTo h a (-withMass P .self 1 a) → AgreeUpTo h a (bareMassSeries P)

/-- **The counterterms of the open line in terms of the words**: `δ₁ = δ₂` at the first two levels,
the mass series is `bareMassSeries`, and `1 + δ₁` is the inverse of the charge series. -/
def SeriesEqOfConditions (h : ℕ) : Prop := ∀ P D, Physical P → ShellConditions P D h →
    HasLowerWard D ∧
  AgreeUpTo h (massSeries D) (bareMassSeries P) ∧ AgreeUpTo h (vertexSeries D) (reciprocal
      (chargeSeries P (bareMassSeries P)))

/-- The integrand of the self-energy of a word, summed over the places of `j` mass insertions. -/
def selfEnergyIntegrand (P : Params) (w : List Photon) (j : ℕ) (z : ℝ) (y :
    Reference.PhotonMomenta w) :=
  let u : PlacedWord := ⟨w,none⟩
  ∑ a ∈ u.massOrders j 0, bareIntegrand P .self z u a y

/-- The integrand of the charge, summed over the places of the external vertex and of `j` mass
insertions. -/
def chargeIntegrand (P : Params) (w : List Photon) (j : ℕ) (y : Reference.PhotonMomenta w) :=
  ∑ p ∈ Finset.Ico 1 w.length, ∑ i ∈ Finset.range (j+1),
    let u : PlacedWord := ⟨w,some p⟩
    ∑ a ∈ u.massOrders i (j-i), bareIntegrand P .charge 1 u a y

/-- The derivative of the propagator in the energy is the propagator with an external vertex at
zero momentum. -/
def HasDerivAtLine : Prop := ∀ q : Reference.ComplexMomentum, dotV q q + 1 ≠ 0 →
  let y := fun t : ℝ => (-seCtProp 0 (q + Pi.single 0 (t : ℂ)) 0).fst
  ∀ i j, HasDerivAt (fun t => y t i j) (-(y 0 * gamma 0 * y 0) i j) 0

/-- **The derivative of the self-energy integrand in the energy** is, up to sign, the integrand of
the charge. -/
def HasDerivAtSelfEnergyIntegrand : Prop := ∀ P, Physical P → ∀ T w, IsIrreducibleWord T w → ∀ j,
    T.card+j ≤ 3 →
  ∀ y, HasDerivAt (fun z => selfEnergyIntegrand P w j z y) (-chargeIntegrand P w j y) 1

/-- The difference quotients of the self-energy integrand have an integrable bound. -/
def NormSelfEnergyIntegrandSubLe : Prop := ∀ P, Physical P → ∀ T w, IsIrreducibleWord T w → ∀ j,
    T.card+j ≤ 3 →
  ∃ C : ℝ, 0 < C ∧ ∀ y, ∀ z, IsNearShell P .self z →
    ‖selfEnergyIntegrand P w j z y - selfEnergyIntegrand P w j 1 y‖ ≤ C * majorant w y * |z - 1|

/-- **The derivative of the self-energy in the energy** is, up to sign, the charge, for each order
and each number of mass insertions. -/
def HasDerivAtMassJet : Prop := ∀ P, Physical P → ∀ n j, n+j ≤ 3 →
  HasDerivAt (fun z => massJet P .self z j n) (-massJet P .charge 1 j n) 1

/-- The derivative of the self-energy with all counterterms at the third order, in terms of the
charge and the difference of `δ₁` and `δ₂`. -/
def HasDerivAtOrderSum : Prop := ∀ P D, Physical P → HasLowerWard D →
  HasDerivAt (fun z => orderSum P D .self z 3)
    (wardDefect D - orderSum P D .charge 1 3) 1

/-- By the conditions on the counterterms this derivative vanishes. -/
def HasDerivAtOrderSumZero : Prop := ∀ P D, Physical P → IsOpenLineOnShell P D →
  HasDerivAt (fun z => orderSum P D .self z 3) 0 1

end

end

end QED.FourLoop.GroupV.Link
