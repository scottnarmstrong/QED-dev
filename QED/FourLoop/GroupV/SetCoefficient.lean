/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Coefficient
public import QED.DimReg.DilVal
public import QED.ThreeLoopE.SetEInterior
public import QED.ThreeLoopE.SetECtNumDefs
public import QED.ThreeLoopE.SetETraceNumerator

/-!
# The six sets of group V and the coefficient of one set

A graph of group V without counterterms is a word: along the electron line each of the four photons
is met twice. The external field acts at a position between two letters. A photon with one end on
each side crosses the external vertex; the others lie before it or after it. The number of crossing
photons and the numbers on the two sides, in either order, divide the 518 graphs into six sets.

The photon with label `i` has a Schwinger parameter `t i > 0`. For fixed parameters:

* `WordValues`: the values of the self-energies and vertices of all words, for a general dimension;
* `Series`: families of numbers indexed by sets of photons. The product is the sum over all ways to
  divide the photons between the two factors, so a product of subgraphs is one product of series;
* `massShift`: the shift of the mass, from the condition that the pole stays at the mass;
* `vertexSeries`, `renormalizedMoment`: the charge and the magnetic moment with these mass
  shifts, and the moment divided by the charge;
* `density`: one of the six sets, as a function of the four parameters.

`Reference.values` gives the values of all words in four dimensions by integrals over the photon
momenta and traces of Dirac matrices. `IsGroupVSetCoefficient s A` is a statement about the density
with these values, a function of the four photon parameters: its regulated integral converges to `A`
when the photon mass goes to `0` and the photon cutoff to `∞`, jointly. It is not a statement about
a family of graphs. The link to the graphs is `IsSumOfSets`, for all six sets together: at fixed
regulators the six integrals add up to the graphs of group V. `IsSumOfSets` is a definition; it is
not proved here, and theorems that need it have it as a hypothesis.
-/

@[expose] public section

open QED.WickModel QED.OrderNine MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.ChainPilot.KS (Physical)
open QED.ThreeLoopE.SetEShp (setERegulator)
open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-! ### Words and sets -/

/-- The labels of the four photons. -/
abbrev Photon := Fin 4

/-- The Schwinger parameters of the photons. -/
abbrev Times := Photon → ℝ

/-- The index of one of the six sets, from `0`: the index `2` is set 3. -/
abbrev SetIndex := Fin 6

/-- The position of a photon relative to the external vertex. -/
abbrev Side := Fin 3

/-- The photon crosses the external vertex. -/
abbrev Side.crossing : Side := 0

/-- Both ends of the photon come before the external vertex. -/
abbrev Side.before : Side := 1

/-- Both ends of the photon come after the external vertex. -/
abbrev Side.after : Side := 2

/-- A side for each photon. -/
abbrev Sides := Photon → Side

/-- The number of photons of `T` with side `k`. -/
def sideCount (c : Sides) (k : Side) (T : Finset Photon) : ℕ := (T.filter fun i => c i = k).card

/-- The type of a set: the number of crossing photons, then the smaller and the larger number of
photons on one side. -/
def setType (s : SetIndex) : ℕ × ℕ × ℕ :=
  ![(1, 0, 3), (2, 0, 2), (1, 1, 2), (2, 1, 1), (3, 0, 1), (4, 0, 0)] s

/-- The sides of the photons are those of a graph in set `s`. -/
def IsInSet (s : SetIndex) (c : Sides) : Prop :=
  let a := sideCount c Side.before Finset.univ
  let b := sideCount c Side.after Finset.univ
  (sideCount c Side.crossing Finset.univ, min a b, max a b) = setType s

/-- **An irreducible word with the photons `T`**: each photon occurs twice, and at each position
inside the word at least one photon has begun and not ended. -/
def IsIrreducibleWord (T : Finset Photon) (w : List Photon) : Prop :=
  T.Nonempty ∧ w.toFinset = T ∧ (∀ i ∈ T, w.count i = 2) ∧
  ∀ j : ℕ, 0 < j → j < w.length → ∃ i ∈ T, (w.take j).count i = 1

/-- The sides of the photons of `w` when the external vertex comes after the first `p` letters. -/
def sidesAt (w : List Photon) (p : ℕ) : Sides := fun i =>
  match (w.take p).count i with
  | 0 => Side.after
  | 1 => Side.crossing
  | _ => Side.before

/-- The irreducible words with the photons `T`. -/
def irreducibleWords (T : Finset Photon) : Finset (Fin (2 * T.card) → Photon) :=
  Finset.univ.filter fun w => IsIrreducibleWord T (List.ofFn w)

/-! ### Series indexed by sets of photons -/

/-- A number for each set of photons. -/
abbrev Series := Finset Photon → ℂ

namespace Series

/-- The unit for `Series.mul`. -/
def one : Series := fun T => if T = ∅ then 1 else 0

/-- The product: the sum over all ways to divide the photons between the factors. -/
def mul (a b : Series) : Series := fun T => ∑ U ∈ T.powerset, a U * b (T \ U)

/-- The powers for `Series.mul`. -/
def pow (a : Series) : ℕ → Series
  | 0 => one
  | n + 1 => mul a (pow a n)

/-- The inverse of a series with the value `1` at `∅`. The geometric series ends, since there are
four photons. -/
def inv (c : Series) : Series := ∑ k ∈ Finset.range 5, pow (one - c) k

/-- The expansion `∑ p k * m ^ k` in a mass shift `m`. -/
def subst (p : ℕ → Series) (m : Series) : Series :=
  ∑ k ∈ Finset.range 5, mul (p k) (pow m k)

/-- The solution `m` of `m = -∑ p k * m ^ k`, for `p` with the value `0` at `∅`. Four steps are
enough, since there are four photons. -/
def massSolution (p : ℕ → Series) : Series := (fun m => -subst p m)^[4] 0

end Series

/-! ### The density of a set -/

/-- **The values of the words** at fixed Schwinger parameters, in dimension `d`, at electron mass
`1`. The measure for the parameters is `∏ dtᵢ / tᵢ`, each photon carries `e² / (16 π²)`, and a
factor `(4 π) ^ (2 - d / 2)` for each photon is left out. An expansion in a mass shift is given by
its Taylor coefficients, which contain the inverse factorials. -/
structure WordValues where
  /-- `selfEnergyAt d t w k z`: the coefficient of the power `k` of the mass shift in the
  self-energy of the word `w`, at rest with energy `z`. -/
  selfEnergyAt : ℝ → Times → List Photon → ℕ → ℝ → ℂ
  /-- `vertex mag d t w p j k`: the vertex of the word `w` with the external field after `p`
  letters, at order `j` in the mass shift before the external vertex and at order `k` after it: the
  magnetic moment for `mag = true`, the charge for `mag = false`. -/
  vertex : Bool → ℝ → Times → List Photon → ℕ → ℕ → ℕ → ℂ

/-- The self-energy on the mass shell. -/
def WordValues.selfEnergy (W : WordValues) (d : ℝ) (t : Times) (w : List Photon) (k : ℕ) : ℂ :=
  W.selfEnergyAt d t w k 1

/-- The self-energies at order `j` in the mass shift, for photons that all have side `a`. -/
def bareSelfEnergy (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (a : Side) (j : ℕ) : Series :=
  fun T => if ∀ i ∈ T, c i = a then
    ∑ w ∈ irreducibleWords T, W.selfEnergy d t (List.ofFn w) j else 0

/-- The vertices at orders `j` and `k` in the two mass shifts, over all words and positions of the
external vertex that give the photons the sides `c`. -/
def bareVertex (W : WordValues) (mag : Bool) (d : ℝ) (t : Times) (c : Sides) (j k : ℕ) : Series :=
  fun T => ∑ w ∈ irreducibleWords T, ∑ p ∈ Finset.Ico 1 (2 * T.card),
    if ∀ i ∈ T, c i = sidesAt (List.ofFn w) p i then W.vertex mag d t (List.ofFn w) p j k else 0

/-- **The mass shift** from photons with side `a`: it keeps the pole of the propagator at the
mass. -/
def massShift (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (a : Side) : Series :=
  Series.massSolution (bareSelfEnergy W d t c a)

/-- The magnetic moment (`mag = true`) or the charge (`mag = false`) with the mass shifts before
and after the external vertex. The charge begins with `1`, the graph without photons. -/
def vertexSeries (W : WordValues) (mag : Bool) (d : ℝ) (t : Times) (c : Sides) : Series :=
  (if mag then 0 else Series.one) +
  ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
    Series.mul (bareVertex W mag d t c j k)
      (Series.mul (Series.pow (massShift W d t c Side.before) j)
        (Series.pow (massShift W d t c Side.after) k))

/-- **The renormalized magnetic moment**: the moment divided by the charge. -/
def renormalizedMoment (W : WordValues) (d : ℝ) (t : Times) (c : Sides) : Series :=
  Series.mul (vertexSeries W true d t c) (Series.inv (vertexSeries W false d t c))

/-- The normalization: the factors `(4 π) ^ (2 - d / 2)` of the four photons, `1 / 4!` for the
labels of the photons, and `(e² / (16 π²))⁴ = (α / π)⁴ / 256`. -/
def normFactor (d : ℝ) : ℝ :=
  (4 * Real.pi) ^ (4 * (2 - d / 2)) / (24 * 256)

/-- Set `s` at fixed Schwinger parameters, for the measure `∏ dtᵢ / tᵢ`. -/
def logDensity (W : WordValues) (s : SetIndex) (d : ℝ) (t : Times) : ℂ :=
  (normFactor d : ℂ) *
    ∑ c : Sides, if IsInSet s c then renormalizedMoment W d t c Finset.univ else 0

/-- **The density of set `s`** for the measure `∏ dtᵢ`. -/
def density (W : WordValues) (s : SetIndex) (d : ℝ) (t : Times) : ℂ :=
  logDensity W s d t / ((∏ i, t i : ℝ) : ℂ)

/-- The density in four dimensions with the regulator factor of each photon, at electron mass `m`
and `r = (m_γ, Λ)`. -/
def regulatedDensity (W : WordValues) (s : SetIndex) (m : ℝ) (r : ℝ × ℝ) (t : Times) : ℂ :=
  (setERegulator Finset.univ m r t : ℂ) * density W s 4 t

/-- **The regulated integral of the density of set `s`** over the four photon parameters. -/
def regulatedValue (W : WordValues) (s : SetIndex) (m : ℝ) (r : ℝ × ℝ) : ℂ :=
  ∫ t in orth Photon, regulatedDensity W s m r t

/-! ### The values of the words in four dimensions -/

/-- A word with the external vertex, `none`, after `p` letters; `p = none` is a self-energy. -/
def markedWord (w : List Photon) (p : Option ℕ) : List (Option Photon) :=
  match p with
  | none => w.map some
  | some j => (w.take j).map some ++ [none] ++ (w.drop j).map some

/-- The external vertex lies inside the word. -/
def IsPosition (w : List Photon) : Option ℕ → Prop
  | none => True
  | some j => 0 < j ∧ j < w.length

namespace Reference

open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace

/-- A complex momentum. -/
abbrev ComplexMomentum := Fin 4 → ℂ

/-- A real momentum for each photon of the word. -/
abbrev PhotonMomenta (w : List Photon) := ↥w.toFinset → Momentum

/-- The momentum of a photon on the shifted contour: the energy is `1 / 16 + i x₀`. -/
def shifted (x : Momentum) : ComplexMomentum := fun μ =>
  if μ = 0 then 1/16 + Complex.I * x μ else x μ

/-- The photon propagators at fixed Schwinger parameters: `(tᵢ / π²) exp (-tᵢ qᵢ²)` for each
photon. -/
def photonWeight (t : Times) (w : List Photon) (x : PhotonMomenta w) : ℂ :=
  ∏ i : ↥w.toFinset, ((t i : ℂ) / (Real.pi : ℂ)^2) *
    Complex.exp (-(t i : ℂ) * dotV (shifted (x i)) (shifted (x i)))

/-- The ways to distribute `j` mass insertions over the propagators before position `p` and `k`
over those from `p` on. No propagator follows the last vertex. -/
def massOrders (v : List (Option Photon)) (p j k : ℕ) : Finset (Fin v.length → Fin 5) :=
  Finset.univ.filter fun a : Fin v.length → Fin 5 =>
    (∀ i, i.val + 1 = v.length → a i = 0) ∧
    (∑ i, if i.val < p then (a i).val else 0) = j ∧
    (∑ i, if p ≤ i.val then (a i).val else 0) = k

/-- **The electron line of a word**, from the incoming end, with its derivative in the momentum
transfer in the spatial direction `b`. The metric is mostly plus, the electron is at rest with
energy `z`, the propagator is `-seCtProp`, and a term with `n` mass insertions has the power
`n + 1` of the propagator. The incoming momentum has the transfer `-1/2`, the outgoing momentum
`1/2`. The external vertex has the index `μ`; the indices of the photons are contracted. -/
def electronLine (w : List Photon) (p : Option ℕ) (j k : ℕ) (z : ℝ) (x : PhotonMomenta w)
    (b : Fin 3) (μ : Fin 4) : SeCtDual :=
  let v := markedWord w p
  let cut := p.getD v.length
  ∑ r : ↥w.toFinset → Fin 4, (∏ i, sdTraceMetricSign (r i)) •
    ∑ a ∈ massOrders v cut j k, (List.ofFn fun i : Fin v.length =>
      let g := match v.get i with
        | none => μ
        | some l => if h : l ∈ w.toFinset then r ⟨l, h⟩ else μ
      let G : SeCtDual := TrivSqZeroExt.inl (gamma g)
      if i.val + 1 = v.length then G else
        let q : ComplexMomentum := (Pi.single (0 : Fin 4) (z : ℂ) : ComplexMomentum) -
          ∑ l : ↥w.toFinset, if (v.take (i.val + 1)).count (some l.val) = 1
            then shifted (x l) else 0
        let c : ℂ := if p.isNone then 0 else if i.val < cut then -1/2 else 1/2
        (-seCtProp c q b) ^ ((a i).val + 1) * G).reverse.prod

/-- The integrand of a word: the photons times the magnetic moment (`mag = true`) or the charge
(`mag = false`) of the electron line. For a self-energy the second trace gives its value on the
rest spinors. -/
def integrand (t : Times) (w : List Photon) (p : Option ℕ) (mag : Bool) (j k : ℕ) (z : ℝ)
    (x : PhotonMomenta w) : ℂ :=
  let f := electronLine w p j k z x
  let V := fun μ => (f 0 μ).fst
  photonWeight t w x * (if mag then seCovPauliValue V (fun b μ => (f b μ).snd)
    else Matrix.trace (sdRestSpinSum * V 0) / 4)

/-- **The values of the words in four dimensions**, as integrals over the photon momenta. The
dimension in the arguments is not used. -/
def values : WordValues where
  selfEnergyAt _ t w j z := ∫ x, integrand t w none false j 0 z x
  vertex mag _ t w p j k := ∫ x, integrand t w (some p) mag j k 1 x

/-- **The momentum integrals converge absolutely** through total degree four in photons and mass
shifts, the self-energies also for energies near `1`. -/
def IsIntegrable : Prop :=
  ∀ t ∈ orth Photon, ∀ T w, IsIrreducibleWord T w →
    (∀ j : ℕ, T.card + j ≤ 4 → ∀ z : ℝ, |z - 1| < 1/32 →
      Integrable (integrand t w none false j 0 z)) ∧
    ∀ p, IsPosition w (some p) → ∀ mag (j k : ℕ), T.card + j + k ≤ 4 →
      Integrable (integrand t w (some p) mag j k 1)

/-- The orders `j` in the mass shift that occur when `n` photons on one side are left: each mass
shift takes at least one photon, and there is a mass shift if a photon is left. -/
def IsMassOrder (n j : ℕ) : Prop := j ≤ n ∧ (0 < n → 0 < j)

/-- **`W` agrees with the reference values on set `s`**, for a set with one crossing photon: in
four dimensions the values that occur in the density of `s` are convergent momentum integrals and
equal to those of `W`. -/
def AgreesOnSet (W : WordValues) (s : SetIndex) : Prop :=
  (setType s).1 = 1 ∧
  ∀ c, IsInSet s c → ∀ t ∈ orth Photon, ∀ T w, IsIrreducibleWord T w →
    (∀ a, (a = Side.before ∨ a = Side.after) → (∀ i ∈ T, c i = a) →
      ∀ j : ℕ, T.card + j ≤ sideCount c a Finset.univ →
        Integrable (integrand t w none false j 0 1) ∧
        W.selfEnergy 4 t w j = values.selfEnergy 4 t w j) ∧
    ∀ p, IsPosition w (some p) → (∀ i ∈ T, c i = sidesAt w p i) →
      ∀ j k, IsMassOrder (sideCount c Side.before (Finset.univ \ T)) j →
        IsMassOrder (sideCount c Side.after (Finset.univ \ T)) k →
        Integrable (integrand t w (some p) true j k 1) ∧
        W.vertex true 4 t w p j k = values.vertex true 4 t w p j k

end Reference

/-! ### The statements -/

/-- **The regulated integral of the density of set `s` converges to `A`**, in units of `(α/π)⁴`,
when the photon mass goes to `0` and the photon cutoff to `∞`, jointly, for each electron mass.

This is a statement about a density in the four photon parameters, built from the reference values
of the words. It is not stated for a family of graphs. The link to the graphs is a separate
statement: `IsSumOfSets`, for all six sets together.

The integrability in the first part concerns the four photon parameters only. The convergence of
the integrals over the photon momenta in `Reference.values` is not part of the definition; a
divergent one would count as `0`. That they converge is `Reference.IsIntegrable`, for one set with a
single crossing photon a part of `Reference.AgreesOnSet`, and has to be proved separately. -/
def IsGroupVSetCoefficient (s : SetIndex) (A : ℝ) : Prop :=
  ∀ m : ℝ, 0 < m →
    (∀ r : ℝ × ℝ, 0 < r.1 → r.1 < r.2 →
      IntegrableOn (regulatedDensity Reference.values s m r) (orth Photon)) ∧
    Tendsto (regulatedValue Reference.values s m) (𝓝[>] 0 ×ˢ atTop) (𝓝 (A : ℂ))

/-- **The statement that the six sets together are group V**: the momentum integrals of the words
converge absolutely, and at fixed regulators the magnetic moment of the graphs with one open line,
with the counterterms of group V, is the sum of the six regulated integrals. This is a definition,
not a theorem. -/
def IsSumOfSets : Prop :=
  Reference.IsIntegrable ∧ ∀ P D (x : Allocation), Physical P → through P D → x.IsOnShell P D →
    openValue P (x.remainder D) = ∑ s, regulatedValue Reference.values s P.m (P.mγ, P.Λ)

end

end QED.FourLoop.GroupV

end
