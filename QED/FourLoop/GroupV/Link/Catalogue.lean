/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SumOfSetsFromWords
public import QED.FourLoop.GroupV.Words

/-!
# The graphs of one set of group V, and what is to be compared
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open QED.DimReg.DilVal (orth)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.OpenCatalogue.Routing (Soft)
open MeasureTheory
open scoped Classical
open MeasureTheory Filter Topology
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ThreeLoopD.SetDTrace (sdRestSpinSum)

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- A graded contraction with one incoming and one outgoing electron and `v` external photons. -/
structure CatalogueEntry (v : ℕ) where
  N : ℕ
  kinds : Fin N → QED.Wick.VertexKind
  C : Contraction 1 v kinds
  g : Graded.Grading kinds

/-- The irreducible vertex graphs of order `e ^ (2n+1)` with one open line and no closed loop, with
all counterterms. -/
def vertexCatalogue (n : ℕ) : List (CatalogueEntry 1) :=
  (List.range (2*n+2)).flatMap fun N => (OpenCatalogue.entries (2*n+1) N).map
    fun r => ⟨N,r.kinds,r.rep,r.grad⟩

/-- The vertex function of an entry at the Feynman prescription `ε`, with the factor `1/i`. -/
def entryVertex (P : Params) (D : Ct) (s : CatalogueEntry 1) (ε : ℝ) : VertexFun :=
  fun p' p μ => Matrix.of fun i j => (1/Complex.I) *
    Graded.contractionValue {P with ε} (flavors P) D s.C s.g
      (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => i) (fun _ => j) (fun _ => μ)

/-- The position of the external vertex in the catalogue order, which runs from the outgoing end.
-/
def externalPosition (e : CatalogueEntry 1) : ℕ :=
  Sum.elim (fun _ => e.N) (fun t => t.1.val) (e.C.1.2 (.inl 0))

/-- The photon at the vertex `t` ends on the other side of the external vertex. -/
def crossesExternal (e : CatalogueEntry 1) (t : Fin e.N) : Bool :=
  if h : 0 < (e.kinds t).photonSlots then
    Sum.elim (fun _ => false) (fun u => decide (externalPosition e < u.1.val))
      (e.C.1.2 (.inr ⟨t,⟨0,h⟩⟩))
  else false

/-- The number of photons that cross the external vertex. -/
def crossingPhotons (e : CatalogueEntry 1) : ℕ :=
  ((List.finRange e.N).filter (fun t => decide (t.val < externalPosition e) && crossesExternal e
      t)).length

/-- The order in `e` of the vertices before the external vertex, in catalogue order. -/
def orderBefore (e : CatalogueEntry 1) : ℕ :=
  ∑ i : Fin e.N, if i.val < externalPosition e then OpenCatalogue.cost e.g i else 0

/-- The order in `e` of the vertices after the external vertex, in catalogue order. -/
def orderAfter (e : CatalogueEntry 1) : ℕ :=
  ∑ i : Fin e.N, if externalPosition e < i.val then OpenCatalogue.cost e.g i else 0

/-- The order in `e` of the external vertex. -/
def externalOrder (e : CatalogueEntry 1) : ℕ :=
  ∑ i : Fin e.N, if i.val = externalPosition e then OpenCatalogue.cost e.g i else 0

/-- The number of crossing photons and the orders of the two sides, the smaller one first. -/
def sideData (e : CatalogueEntry 1) : ℕ × ℕ × ℕ :=
  (crossingPhotons e, min (orderBefore e) (orderAfter e), max (orderBefore e) (orderAfter e))

/-- The value of `sideData` on the graphs of the set `s`. -/
def setSideData (s : SetIndex) : ℕ × ℕ × ℕ :=
  let (z,l,r) := setType s
  (z, 2*l+z, 2*r+z)

/-- The graphs of the set `s`: the external vertex carries no counterterm, and the two sides have
the orders of `s`. -/
def setEntries (s : SetIndex) : List (CatalogueEntry 1) :=
  (vertexCatalogue 4).filter fun e => externalOrder e == 1 && sideData e == setSideData s

/-- The graph has no counterterm. -/
def isBare (e : CatalogueEntry 1) : Bool :=
  (List.finRange e.N).all fun t => e.kinds t == .gauge

/-- The four-loop graphs of the set `s`. -/
def bareEntries (s : SetIndex) := (setEntries s).filter isBare

/-- The counterterm graphs of the set `s`. -/
def countertermEntries (s : SetIndex) := (setEntries s).filter (fun e => !isBare e)

/-- The sum of the graphs of the set `s`, at the Feynman prescription `ε`. -/
def setVertex (s : SetIndex) (P : Params) (D : Ct) : ℝ → VertexFun :=
  ((setEntries s).map (entryVertex P D)).sum

/-- The mass, wave function and charge conditions of the open electron line at the first two
orders. -/
def IsOnShellTwo (P : Params) (D : Ct) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
    Graded.IsOnShellSelAt P (flavors P) D (fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C)
      (flavors P).openLine j ∧
    Graded.IsChargeNormalizedSelAt P (flavors P) D
      (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) (flavors P).openLine j

/-- A value for each graph. -/
abbrev EntryValues := CatalogueEntry 1 → ℂ

/-- `Y e` is the magnetic moment of `e`, for each graph `e` of the list: the limit at the shell in
the sense of `Soft`. -/
def IsMomentOf (P : Params) (D : Ct) (L : List (CatalogueEntry 1)) (Y : EntryValues) : Prop :=
  ∀ e ∈ L, Soft P.m (entryVertex P D e) (Y e)

/-- The factor from the vertex of order `e⁹` to the coefficient of `(α/π)⁴`. -/
def momentUnit (P : Params) (y : ℂ) := OpenCatalogue.Routing.unit4 * y / (P.e : ℂ)^9

/-- The sum of the normalized values over a list. -/
def listMoment (P : Params) (Y : EntryValues) (L : List (CatalogueEntry 1)) : ℂ :=
  (L.map fun e => momentUnit P (Y e)).sum

/-- The sum of the values of all graphs of the set `s`. -/
def setMoment (P : Params) (Y : EntryValues) (s : SetIndex) :=
  listMoment P Y (bareEntries s) + listMoment P Y (countertermEntries s)

/-- At fixed regulators, the density of the set `s` is integrable, each graph has a value, and the
regulated integral is the sum of these values. -/
def SetMatches (W : WordValues) (s : SetIndex) (P : Params) (D : Ct) : Prop :=
  IntegrableOn (regulatedDensity W s P.m (P.mγ,P.Λ)) (orth Photon) ∧
  (∃ Y, IsMomentOf P D (setEntries s) Y) ∧
  ∀ Y, IsMomentOf P D (setEntries s) Y →
    Soft P.m (setVertex s P D) (((setEntries s).map Y).sum) ∧
    regulatedValue W s P.m (P.mγ,P.Λ) = setMoment P Y s

/-- **The comparison for set 3**: the numbers of its graphs, and `SetMatches` for all physical
regulators and all counterterms that satisfy the conditions at the first two orders. -/
def SetThreeMatches : Prop :=
  (bareEntries 2).length = 40 ∧ (countertermEntries 2).length = 168 ∧ (setEntries 2).length = 208 ∧
  ∀ P D, Physical P → IsOnShellTwo P D → SetMatches Word.wickWords 2 P D

/-- The expansion parameter `x = e²/(16π²)`. -/
def loopFactor (P : Params) : ℂ := (P.e : ℂ)^2 / (16 * (Real.pi : ℂ)^2)

/-- The temporal component of a vertex at rest, traced with `1 + γ⁰`. -/
def chargeTrace (m : ℝ) (Y : ℝ → VertexFun) (ε : ℝ) :=
  Matrix.trace (sdRestSpinSum * Y ε (restMomentum m) (restMomentum m) 0) / 4

/-- The graphs of order `e ^ (2n+1)` whose external vertex carries no counterterm and is crossed by
a photon. -/
def coreEntries (n : ℕ) : List (CatalogueEntry 1) :=
  (vertexCatalogue n).filter fun e => externalOrder e == 1 && 0 < crossingPhotons e

/-- The numbers of photons and counterterm orders: across the external vertex, on the incoming
side, on the outgoing side. -/
abbrev SideOrders := ℕ × ℕ × ℕ

/-- The orders of a graph. -/
def entryOrders (e : CatalogueEntry 1) : SideOrders :=
  let z := crossingPhotons e
  (z,(orderAfter e - z)/2,(orderBefore e - z)/2)

/-- The two sides in increasing order. -/
def SideOrders.sort (p : SideOrders) : SideOrders := (p.1,min p.2.1 p.2.2,max p.2.1 p.2.2)

/-- A graph with its order. -/
abbrev OrderedEntry := ℕ × CatalogueEntry 1

/-- A graph for the magnetic moment with a list of graphs for the charge. -/
structure EntryProduct where
  main : OrderedEntry
  other : List OrderedEntry

/-- The sum of the orders of all factors. -/
def EntryProduct.orders (a : EntryProduct) : SideOrders :=
  entryOrders a.main.2 + (a.other.map fun b => entryOrders b.2).sum

/-- The ordered lists of graphs of total order `n`, with at most `fuel` members. -/
def chargeLists : ℕ → ℕ → List (List OrderedEntry)
  | _, 0 => [[]]
  | 0, _+1 => []
  | fuel+1, n+1 => (List.range (n+1)).flatMap fun i =>
      (coreEntries (i+1)).flatMap fun e =>
        (chargeLists fuel (n-i)).map fun l => (i+1,e) :: l

/-- The products of a magnetic moment and at least one charge factor, of total order four. -/
def chargeProducts : List EntryProduct :=
  (List.range 3).flatMap fun i => (coreEntries (i+1)).flatMap fun e =>
    (chargeLists 3 (3-i)).map fun l => ⟨(i+1,e),l⟩

/-- The products of the set `s`. -/
def setProducts (s : SetIndex) := chargeProducts.filter fun a => SideOrders.sort a.orders ==
    setType s

/-- Values for the magnetic moment and for the charge. -/
structure ProjectedValues where
  pauli : EntryValues
  charge : EntryValues

/-- The value of a graph as a coefficient of a power of `x`. -/
def entryCoefficient (P : Params) (Y : EntryValues) (r : OrderedEntry) : ℂ :=
  Y r.2 / ((P.e : ℂ) * loopFactor P ^ r.1)

/-- The contribution of a product, with the sign of the inverse of the charge. -/
def EntryProduct.value (P : Params) (Y : ProjectedValues) (a : EntryProduct) :=
  (-1:ℂ)^a.other.length * entryCoefficient P Y.pauli a.main *
    (a.other.map (entryCoefficient P Y.charge)).prod / 256

/-- The contribution of the set `s`: its graphs and its products. -/
def setGraphValue (P : Params) (Y : ProjectedValues) (s : SetIndex) :=
  setMoment P Y.pauli s + ((setProducts s).map (EntryProduct.value P Y)).sum

/-- `C e` is the charge of `e`: the limit of `chargeTrace`. -/
def IsChargeOf (P : Params) (D : Ct) (C : EntryValues) (e : CatalogueEntry 1) : Prop :=
  Tendsto (chargeTrace P.m (entryVertex P D e)) (𝓝[>] 0) (𝓝 (C e))

/-- `Y` gives the value of each graph and of each factor of the set `s`. -/
def IsValueOnSet (s : SetIndex) (P : Params) (D : Ct) (Y : ProjectedValues) : Prop :=
  IsMomentOf P D (setEntries s) Y.pauli ∧
  ∀ a ∈ setProducts s, Soft P.m (entryVertex P D a.main.2) (Y.pauli a.main.2) ∧
    ∀ b ∈ a.other, IsChargeOf P D Y.charge b.2

/-- The conditions on the counterterms: three orders for set 1, two orders for the other sets. -/
def SetConditions (s : SetIndex) (P : Params) (D : Ct) : Prop :=
  if s = 0 then IsOpenLineOnShell P D else IsOnShellTwo P D

/-- At fixed regulators, the density of the set `s` is integrable, all graphs and factors have
values, and the regulated integral is their sum. -/
def SetValueMatches (W : WordValues) (s : SetIndex) (P : Params) (D : Ct) : Prop :=
  IntegrableOn (regulatedDensity W s P.m (P.mγ,P.Λ)) (orth Photon) ∧
  (∃ Y, IsValueOnSet s P D Y) ∧
  ∀ Y, IsValueOnSet s P D Y → regulatedValue W s P.m (P.mγ,P.Λ) = setGraphValue P Y s

/-- The numbers of graphs, counterterm graphs and products of the set `s`. -/
def HasSetCounts (s : SetIndex) : Prop :=
  (bareEntries s).length = (![148,148,40,50,108,24] : SetIndex → ℕ) s ∧
  (countertermEntries s).length = (![312,208,168,112,72,0] : SetIndex → ℕ) s ∧
  (setProducts s).length = (![0,136,0,64,128,23] : SetIndex → ℕ) s

/-- **The comparison for the set `s`**: its numbers of graphs and `SetValueMatches` for all
physical regulators. -/
def SetComparison (s : SetIndex) : Prop :=
  HasSetCounts s ∧ ∀ P D, Physical P → SetConditions s P D → SetValueMatches Word.wickWords s P D

end

end QED.FourLoop.GroupV.Link
