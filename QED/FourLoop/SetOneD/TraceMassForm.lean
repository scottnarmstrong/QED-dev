/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronZero
public import QED.FourLoop.SetOneD.TraceMassTable

/-!
# The loops with mass insertions in the parameters of the electron lines

The words with one photon and one mass insertion have five electron lines, those with `r` mass
insertions and no photon have `r + 2`. They are written with the nine lines and the three loop
momenta of `QED.FourLoop.SetOneD.ElectronForm`: electron lines that do not occur have the parameter
zero, and a photon that does not occur has the parameter one. So `GaussStatement` applies to them.

`OnePhotonExpansion` and `NoPhotonExpansion` are the formulas for these loops as integrals over the
parameters of the electron lines, in the form of `Expansion`. Without photons a single flavour does
not converge, and the sum over the flavours is inside the coefficients. This is possible since the
rate in the squared external momentum does not depend on the flavour. The two formulas are
statements, proved as `onePhotonExpansion` (TraceMassOne.lean) and `noPhotonExpansion`
(TraceMassNone.lean). They are divided into four statements:

* `MassTraceStatement`: the traces are given by `massTable` (`Trace.massTraceStatement`,
  TraceMass.lean);
* `OnePhotonSchwinger`: the five electron denominators as an integral over their parameters
  (`onePhotonSchwinger`, TraceMassPhoton.lean);
* `NoPhotonIntegral`: the integral over the loop momentum without photons, for a single word after
  the sum over the flavours (`noPhotonIntegral`, TraceMassNone.lean);
* `WordScaling`: the integral of a word at electron mass `M` in terms of the one at mass one
  (`wordScaling`, TraceMassScale.lean).
-/

@[expose] public section

open MeasureTheory QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {n m : ℕ}

/-! ### Words with fewer photons in the format of nine lines -/

/-- A vertex as a vertex of the words with two photons. -/
def wide : Letter n → Letter 2
  | .leg => .leg
  | .light i => .light (if (i : ℕ) = 0 then 0 else 1)
  | .mass => .mass

/-- The coefficients of the loop momenta in the nine lines of a word. -/
def massRow (l : List (Letter n)) : Fin 9 → Fin 3 → ℤ := lineRow (l.map wide)

/-- The coefficients of the external momentum in the nine lines of a word. -/
def massExt (l : List (Letter n)) : Fin 9 → ℤ := lineExt (l.map wide)

/-- The parameters of the nine lines: `α` for the electron lines that occur, zero for the others,
`t` for the photons that occur, one for the others. -/
def massParam (t : Fin n → ℝ) (α : Fin m → ℝ) : Fin 9 → ℝ :=
  lineParam (fun i => if h : (i : ℕ) < n then t ⟨i, h⟩ else 1)
    fun i => if h : (i : ℕ) < m then α ⟨i, h⟩ else 0

/-- The three loop momenta, with zero for the photons that do not occur. -/
def placed (z : Vec × (Fin n → Vec)) : Fin 3 → Vec :=
  Fin.cons z.1 fun i : Fin 2 => if h : (i : ℕ) < n then z.2 ⟨i, h⟩ else 0

/-- The momenta of the nine lines of a word. -/
def massMom (l : List (Letter n)) (κ : ℝ) (z : Vec × (Fin n → Vec)) : Fin 9 → Vec :=
  lineMom (massRow l) (massExt l) κ (placed z)

/-- The combination of the trace table of the word `l`, with the value `F P` for the product `P`. -/
def massSum (l : List (Letter n)) (F : List (Fin 9 × Fin 9) → ℝ) : ℝ :=
  ((massTable l).map fun r => (r.1 : ℝ) * F r.2).sum

/-! ### Densities -/

/-- The integrand of the word `l` in the parameters of its `m` electron lines, at electron mass
one. -/
def massDensity (l : List (Letter n)) (t : Fin n → ℝ) (κ : ℝ) (α : Fin m → ℝ) : ℝ :=
  let L := massRow l
  let e := massExt l
  let β := massParam t α
  (gU L β)⁻¹ ^ 2 * Real.exp (-(∑ i, α i) - κ ^ 2 * rad L e β) *
    massSum l (pairMean (cov L β) (mean L e β) (κ ^ 2))

/-- The rate of the word `l` in the squared external momentum. -/
def massRate (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ) : ℝ :=
  rad (massRow l) (massExt l) (massParam t α)

/-- The coefficients of `massDensity` in the squared external momentum, without the exponential of
the external momentum. -/
def massCoeff (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ) (k : Fin 4) : ℝ :=
  let β := massParam t α
  (gU (massRow l) β)⁻¹ ^ 2 * Real.exp (-∑ i, α i) *
    massSum l fun P => pairCoeff (cov (massRow l) β) (mean (massRow l) (massExt l) β) P k

/-! ### The formulas -/

/-- The flavours and the words with one photon and one mass insertion. -/
abbrev OneIndex : Type := Fields × {l // l ∈ loopWords 1 1}

/-- The rates of the loops with one photon and one mass insertion. -/
def oneRate (X : Params) (t : Fin 1 → ℝ) (i : OneIndex) (α : Fin 5 → ℝ) : ℝ :=
  massRate i.2.1 (fun j => relMass X i.1 ^ 2 * t j) α / relMass X i.1 ^ 2

/-- The coefficients of the loops with one photon and one mass insertion. -/
def oneCoeff (X : Params) (t : Fin 1 → ℝ) (i : OneIndex) (k : Fin 4) (α : Fin 5 → ℝ) : ℝ :=
  (flavors X).coeff i.1 * relMass X i.1 ^ 4 / 12 *
    (massCoeff i.2.1 (fun j => relMass X i.1 ^ 2 * t j) α k / (relMass X i.1 ^ 2) ^ (k : ℕ))

/-- **The loops with one photon and one mass insertion in the parameters of the five electron
lines**, as a statement. It is proved as `onePhotonExpansion` in TraceMassOne.lean. -/
def OnePhotonExpansion : Prop :=
  ∀ X : Params, Regulated X → ∀ t : Fin 1 → ℝ, (∀ i, 0 < t i) →
    Expansion (volume.restrict (posT 5)) (loopTensor X 1 1 t) (oneRate X t) (oneCoeff X t)

/-- The coefficients of the loops with `r` mass insertions and no photon, summed over the
flavours. -/
def noneCoeff (X : Params) (r : ℕ) (l : List (Letter 0)) (k : Fin 4) (α : Fin (r + 2) → ℝ) : ℝ :=
  (-1) ^ r / 3 * ∑ f, (flavors X).coeff f * relMass X f ^ (2 * (r + 3)) *
    (massCoeff l ![] (fun i => relMass X f ^ 2 * α i) k / (relMass X f ^ 2) ^ (k : ℕ))

/-- **The loops with one or two mass insertions and no photon in the parameters of the electron
lines**, as a statement. The rates do not depend on the flavour. It is proved as `noPhotonExpansion`
in TraceMassNone.lean. -/
def NoPhotonExpansion : Prop :=
  ∀ X : Params, Regulated X → ∀ r : ℕ, r = 1 ∨ r = 2 →
    Expansion (volume.restrict (posT (r + 2))) (loopTensor X 0 r ![])
      (fun (l : {l // l ∈ loopWords 0 r}) α => massRate l.1 ![] α) fun l => noneCoeff X r l.1

/-! ### The four parts -/

/-- **The traces of the words with mass insertions**, contracted over all polarizations, at electron
mass one and without the factors of the mass at the insertions, as a statement. It is proved as
`Trace.massTraceStatement` in TraceMass.lean. -/
def MassTraceStatement : Prop :=
  ∀ n r : ℕ, (n, r) ∈ [(1, 1), (0, 1), (0, 2)] → ∀ l ∈ loopWords n r,
    ∀ (z : Vec × (Fin n → Vec)) (κ : ℝ),
      ∑ a, (Minkowski.metric a a : ℂ) * wordTraceAt a 1 z.1 ![0, κ, 0, 0] z.2 l =
        ((-4 * (-1) ^ n * massSum l (pairProduct (massMom l κ z)) *
          ∏ i ∈ Finset.univ.filter fun i : Fin 9 => (i : ℕ) < 2 * n + 2 + r,
            (dotE (massMom l κ z i) (massMom l κ z i) + 1)⁻¹ : ℝ) : ℂ)

/-- **The five electron denominators of the words with one photon and one mass insertion as an
integral over their parameters**, for a numerator that grows at most linearly in the momentum of
every electron line, as a statement. It is proved as `onePhotonSchwinger` in TraceMassPhoton.lean.
-/
def OnePhotonSchwinger : Prop :=
  ∀ l ∈ loopWords 1 1, ∀ t : Fin 1 → ℝ, (∀ i, 0 < t i) → ∀ (κ : ℝ)
    (N : Vec × (Fin 1 → Vec) → ℝ), Continuous N →
    let v := massMom l κ
    (∃ C, ∀ z, |N z| ≤ C * ∏ i : Fin 9 with i < 5, √(dotE (v z i) (v z i) + 1)) →
    let f := fun z => Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) *
      (N z * ∏ i : Fin 9 with i < 5, (dotE (v z i) (v z i) + 1)⁻¹)
    let g := fun α : Fin 5 → ℝ => Real.exp (-∑ i, α i) *
      ∫ z, N z * Real.exp (-∑ i, massParam t α i * dotE (v z i) (v z i))
    Integrable f ∧ IntegrableOn g (posT 5) ∧ ∫ z, f z = ∫ α in posT 5, g α

/-- **The integral over the loop momentum of a word without photons**, after the sum over the
flavours, in the parameters of the electron lines, as a statement. The integrals of the single
flavours do not converge absolutely. It is proved as `noPhotonIntegral` in TraceMassNone.lean. -/
def NoPhotonIntegral : Prop :=
  ∀ X : Params, Regulated X → ∀ r : ℕ, r = 1 ∨ r = 2 → ∀ l ∈ loopWords 0 r, ∀ κ : ℝ,
    let v := fun (f : Fields) (x : Vec) => massMom l (κ / relMass X f) ((relMass X f)⁻¹ • x, ![])
    let F := fun x : Vec => ∑ f, (flavors X).coeff f * (relMass X f)⁻¹ ^ 2 *
      (massSum l (pairProduct (v f x)) *
        ∏ i ∈ Finset.univ.filter fun i : Fin 9 => (i : ℕ) < r + 2,
          (dotE (v f x i) (v f x i) + 1)⁻¹)
    let G := fun α : Fin (r + 2) → ℝ => ∑ f, (flavors X).coeff f * relMass X f ^ (2 * (r + 3)) *
      massDensity l ![] (κ / relMass X f) fun i => relMass X f ^ 2 * α i
    Integrable F ∧ IntegrableOn G (posT (r + 2)) ∧
      ∫ x, F x = Real.pi ^ 2 * ∫ α in posT (r + 2), G α

/-- **Scaling to electron mass one** for any word, as a statement. It is proved as `wordScaling` in
TraceMassScale.lean. -/
def WordScaling : Prop :=
  ∀ (n : ℕ) (a : Fin 4) (l : List (Letter n)) (t : Fin n → ℝ) (M κ : ℝ), 0 < M →
    ∫ z : Vec × (Fin n → Vec), (Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℂ) *
      wordTraceAt a M z.1 ![0, κ, 0, 0] z.2 l =
    (M : ℂ) ^ (4 * (n + 1)) * ((M : ℂ)⁻¹) ^ (l.length + 1) * ∫ z : Vec × (Fin n → Vec),
      (Real.exp (-∑ i, M ^ 2 * t i * ∑ j, z.2 i j ^ 2) : ℂ) *
        wordTraceAt a 1 z.1 ![0, κ / M, 0, 0] z.2 l

end

end QED.FourLoop.QuenchedLoop.Electron
end
