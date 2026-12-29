/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OneCrossing
public import QED.FourLoop.GroupV.Link.Entries

/-!
# Coefficients for given orders on the two sides of the external vertex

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
open Filter Topology Set MeasureTheory

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- Coefficients for each triple of side orders. -/
abbrev OrderSeries := SideOrders → ℂ

/-- A family of series, for each assignment of sides and each value of the Schwinger parameters. -/
abbrev SidedSeries := Sides → Times → Series

/-- The total order. -/
def SideOrders.total (p : SideOrders) := p.1 + p.2.1 + p.2.2

/-- The numbers of photons of `T` on the three sides. -/
def ordersOf (c : Sides) (T : Finset Photon) : SideOrders :=
  (sideCount c Side.crossing T, sideCount c Side.before T, sideCount c Side.after T)

/-- The triples that are at most `p`. -/
def SideOrders.below (p : SideOrders) : Finset SideOrders :=
  (Finset.range (p.1+1)) ×ˢ (Finset.range (p.2.1+1)) ×ˢ (Finset.range (p.2.2+1))

/-- The product of two series in three variables. -/
def OrderSeries.mul (a b : OrderSeries) : OrderSeries := fun p => ∑ r ∈ SideOrders.below p,
    a r * b (p-r)

/-- The unit series. -/
def OrderSeries.one : OrderSeries := fun p => if p = 0 then 1 else 0

/-- The powers of a series in three variables. -/
def OrderSeries.pow (a : OrderSeries) : ℕ → OrderSeries
  | 0 => OrderSeries.one
  | j+1 => OrderSeries.mul a (OrderSeries.pow a j)

/-- The inverse of a series with constant term one, up to the fourth power. -/
def OrderSeries.inv (a : OrderSeries) : OrderSeries := ∑ j ∈ Finset.range 5,
    OrderSeries.pow (OrderSeries.one-a) j

/-- The assignments of sides to the photons of `T`; the other photons are fixed. -/
def sidesOn (T : Finset Photon) : Finset Sides := Finset.univ.filter fun c => ∀ i ∉ T, c i =
    Side.crossing

/-- The assignment of sides, restricted to `T`. -/
def restrictSides (c : Sides) (T : Finset Photon) : Sides :=
    fun i => if i ∈ T then c i else Side.crossing

/-- The function depends on the Schwinger parameters of `T` only. -/
def DependsOn (T : Finset Photon) (f : Times → ℂ) : Prop :=
  ∀ t ∈ orth Photon, ∀ s ∈ orth Photon, (∀ i ∈ T, t i = s i) → f t = f s

/-- The function times the regulator factor is integrable. -/
def IsRegulatedIntegrable (P : Params) (T : Finset Photon) (f : Times → ℂ) : Prop :=
  IntegrableOn (regulated P T f) (orth (↥T))

/-- The regulated integral, summed over all assignments of sides with the side orders `p`. -/
def sidedIntegral (P : Params) (T : Finset Photon) (p : SideOrders) (f : SidedSeries) : ℂ :=
  ∑ c ∈ sidesOn T with ordersOf c T = p, timeIntegral P T (fun t => f c t T)

/-- The regulated integrals of the family `f` are the coefficients `a`, times the number of
numberings of the photons, for all side orders below `b`; `f` starts at order `l` and the statement
holds up to order `h`. -/
def HasCoefficients (P : Params) (b : SideOrders) (l h : ℕ) (f : SidedSeries) (a : OrderSeries) :
    Prop :=
  (∀ p ≤ b, SideOrders.total p < l → a p = 0) ∧
  (∀ T : Finset Photon, T.card < l → ∀ c, ordersOf c T ≤ b → ∀ t ∈ orth Photon, f c t T = 0) ∧
  ∀ T : Finset Photon, T.card ≤ h →
    (∀ c, ordersOf c T ≤ b →
      IsRegulatedIntegrable P T (fun t => f c t T) ∧ ∀ c', (∀ i ∈ T, c i = c' i) →
        ∀ t ∈ orth Photon, ∀ s ∈ orth Photon, (∀ i ∈ T, t i = s i) → f c t T = f c' s T) ∧
    ∀ p ≤ b, SideOrders.total p = T.card → sidedIntegral P T p f = (T.card.factorial : ℂ) * a p

/-- The product, for each assignment of sides. -/
def sidedMul (f g : SidedSeries) : SidedSeries := fun c t => Series.mul (f c t) (g c t)

/-- The powers, for each assignment of sides. -/
def sidedPow (f : SidedSeries) (j : ℕ) : SidedSeries := fun c t => Series.pow (f c t) j

/-- The inverse, for each assignment of sides. -/
def sidedInv (f : SidedSeries) : SidedSeries := fun c t => Series.inv (f c t)

/-- **The regulated integral of a product of functions of disjoint sets of photons** is the product
of the integrals. -/
def TimeIntegralMul : Prop := ∀ P, Physical P → ∀ T U : Finset Photon, Disjoint T U →
  ∀ f g, DependsOn T f → DependsOn U g → IsRegulatedIntegrable P T f → IsRegulatedIntegrable P U g →
  IsRegulatedIntegrable P (T ∪ U) (fun t => f t * g t) ∧
  timeIntegral P (T ∪ U) (fun t => f t * g t) = timeIntegral P T f * timeIntegral P U g

/-- The assignments of sides to a disjoint union are the pairs of assignments to the two parts, and
the side orders add up. -/
def SidesOnUnion : Prop := ∀ T U : Finset Photon, Disjoint T U →
  Set.BijOn (fun c => (restrictSides c T, restrictSides c U)) ↑(sidesOn (T ∪ U))
    (↑(sidesOn T) ×ˢ ↑(sidesOn U)) ∧
  ∀ c, ordersOf c (T ∪ U) = ordersOf (restrictSides c T) T + ordersOf (restrictSides c U) U

/-- The sum of `i! (n-i)!` over the subsets with `i` of `n` elements is `n!`. -/
def SumFactorialMulFactorial : Prop := ∀ (T : Finset Photon) (i : ℕ), i ≤ T.card →
  (∑ U ∈ T.powerset with U.card = i, U.card.factorial * (T \ U).card.factorial) =
    T.card.factorial

/-- The family of units has the coefficients of `1`; the zero family has the coefficients `0`; sums
and signs pass to the coefficients; and the range of orders may be made smaller. -/
def HasCoefficientsBasic : Prop := ∀ P, Physical P → ∀ b,
  HasCoefficients P b 0 4 (fun _ _ => Series.one) OrderSeries.one ∧ HasCoefficients P b 1 4 0 0 ∧
  (∀ l h f g a c, HasCoefficients P b l h f a → HasCoefficients P b l h g c →
      HasCoefficients P b l h (f+g) (a+c)) ∧
  (∀ l h f a, HasCoefficients P b l h f a → HasCoefficients P b l h (-f) (-a)) ∧
  ∀ l h l' h' f a, l' ≤ l → h' ≤ h → HasCoefficients P b l h f a → HasCoefficients P b l' h' f a

/-- **The coefficients of a product of families are those of the product of the series.** -/
def HasCoefficientsMul : Prop := ∀ P, Physical P → ∀ b l l' h h' k f g a d,
  HasCoefficients P b l h f a → HasCoefficients P b l' h' g d → k ≤ h+l' → k ≤ h'+l →
  HasCoefficients P b (l+l') k (sidedMul f g) (OrderSeries.mul a d)

/-- **The coefficients of the powers and of the inverse of a family** are those of the powers and
the inverse of the series. -/
def HasCoefficientsPowInv : Prop := ∀ P, Physical P → ∀ b,
  (∀ l f a, HasCoefficients P b l 4 f a → ∀ j, HasCoefficients P b (j*l) 4 (sidedPow f j)
      (OrderSeries.pow a j)) ∧
  ∀ f a, HasCoefficients P b 0 4 f a → HasCoefficients P b 0 4 (sidedInv f) (OrderSeries.inv a)

/-- **The sum over all placed words with the photons `T`** is `n!` times the sum over one word of
each class, if renaming the photons does not change the terms. -/
def SumPlacedWords : Prop := ∀ v T, ∀ f : PlacedWord → ℂ,
  (∀ u ∈ placedWords v T, ∀ w ∈ representatives v T.card, ∀ π : Equiv.Perm Photon,
    u.w = w.w.map π → u.p = w.p → f u = f w) →
  (∑ u ∈ placedWords v T, f u) = (T.card.factorial : ℂ) * ∑ u ∈ representatives v T.card, f u

/-- All orders on one side. -/
def oneSided (side : Side) (n : ℕ) : SideOrders :=
  if side = Side.before then (0,n,0) else (0,0,n)

/-- A series in one variable as a series in three variables, supported on one side. -/
def onSide (side : Side) (a : Coefficients) : OrderSeries := fun p =>
  if p = oneSided side (SideOrders.total p) then a (SideOrders.total p) else 0

/-- The numbers of photons of a placed word on the three sides. -/
def wordOrders (u : PlacedWord) := ordersOf (sidesAt u.w u.cut) u.photons

/-- The sum over all vertex words with given side orders and numbers of mass insertions on the two
sides. -/
def vertexJet (P : Params) (m : Bool) (j k : ℕ) : OrderSeries := fun p =>
  if SideOrders.total p + j + k ≤ 4 then
    ∑ u ∈ representatives true (SideOrders.total p) with wordOrders u = p,
      ∑ a ∈ u.massOrders j k, bareValue P (if m then .pauli else .charge) 1 u a
  else 0

/-- The bare self-energy of one side with `j` mass insertions. -/
def selfEnergyTerm (W : WordValues) (side : Side) (j : ℕ) : SidedSeries :=
    fun c t => bareSelfEnergy W 4 t c side j

/-- The bare vertex with `j` and `k` mass insertions. -/
def vertexTerm (W : WordValues) (m : Bool) (j k : ℕ) : SidedSeries :=
    fun c t => bareVertex W m 4 t c j k

/-- **The bare self-energies and vertices have the momentum integrals of the words as
coefficients.** -/
def HasCoefficientsWords (W : WordValues) : Prop := ∀ P, Physical P → ∀ b, SideOrders.total b ≤ 4 →
  (∀ side, (side = Side.before ∨ side = Side.after) → ∀ j, j ≤ 4 →
    HasCoefficients P b 1 (4-j) (selfEnergyTerm W side j) (onSide side (massJetSplit P .self 1 j
        0))) ∧
  ∀ m j k, j ≤ 4 → k ≤ 4 →
    HasCoefficients P b 1 (4-(j+k)) (vertexTerm W m j k) (vertexJet P m j k)

/-- The substitution of a mass series into the bare self-energy, in terms of coefficients. -/
def HasCoefficientsWithMass (W : WordValues) : Prop := ∀ P, Physical P → ∀ b,
    SideOrders.total b ≤ 4 →
  ∀ side, (side = Side.before ∨ side = Side.after) → ∀ f a, a 0 = 0 →
  HasCoefficients P b 1 4 f (onSide side a) →
  HasCoefficients P b 1 4 (fun c t => -Series.subst (bareSelfEnergy W 4 t c side) (f c t))
    (onSide side (-withMass P .self 1 a))

/-- **The mass shift has the coefficients of `bareMassSeries`.** -/
def HasCoefficientsMassShift (W : WordValues) : Prop := ∀ P, Physical P → ∀ b,
    SideOrders.total b ≤ 4 →
  ∀ side, (side = Side.before ∨ side = Side.after) →
  HasCoefficients P b 1 4 (fun c t => massShift W 4 t c side) (onSide side (bareMassSeries P))

/-- The vertex series with the mass series on both sides. -/
def withSideMasses (P : Params) (m : Bool) : OrderSeries :=
  ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
    OrderSeries.mul (vertexJet P m j k) (OrderSeries.mul (onSide Side.before (convolutionPower
        (bareMassSeries P) j))
      (onSide Side.after (convolutionPower (bareMassSeries P) k)))

/-- The magnetic moment over the charge. -/
def momentQuotient (P : Params) :=
  OrderSeries.mul (withSideMasses P true) (OrderSeries.inv (OrderSeries.one +
      withSideMasses P false))

/-- **The vertex after the substitution of the mass shift** has the coefficients `withSideMasses`,
for the magnetic moment and for the charge. -/
def HasCoefficientsVertexSeries (W : WordValues) : Prop := ∀ P, Physical P → ∀ b,
    SideOrders.total b ≤ 4 →
  HasCoefficients P b 1 4 (fun c t => GroupV.vertexSeries W true 4 t c) (withSideMasses P true) ∧
  HasCoefficients P b 0 4 (fun c t => GroupV.vertexSeries W false 4 t c) (OrderSeries.one +
      withSideMasses P false)

/-- The side orders of the set `s`, in both directions. -/
def setOrders (s : SetIndex) : Finset SideOrders :=
  let (z,l,r) := setType s
  {(z,l,r),(z,r,l)}

/-- The sum over both directions, over 256. -/
def setCoefficient (s : SetIndex) (a : OrderSeries) : ℂ := (∑ p ∈ setOrders s, a p) / 256

/-- **The regulated integral of the set `s` is its coefficient in the quotient of the magnetic
moment and the charge**, and the density is integrable. -/
def RegulatedValueEqQuotient (W : WordValues) (s : SetIndex) : Prop := ∀ P, Physical P →
  IntegrableOn (regulatedDensity W s P.m (P.mγ,P.Λ)) (orth Photon) ∧
  regulatedValue W s P.m (P.mγ,P.Λ) = setCoefficient s (momentQuotient P)

/-- The order of the counterterms on the incoming side. -/
def incomingContacts (u : PlacedWord) (r : Contacts) : ℕ :=
  ∑ i ∈ Finset.range u.cut, ((contactsAt r i).1 + (contactsAt r i).2.sum)

/-- The order of the counterterms on the outgoing side. -/
def outgoingContacts (u : PlacedWord) (r : Contacts) : ℕ :=
  (∑ i ∈ Finset.Ico (u.cut+1) u.sites.length, (contactsAt r i).1) +
  ∑ i ∈ Finset.Ico u.cut u.sites.length, (contactsAt r i).2.sum

/-- The external vertex carries no counterterm. -/
def isCore (u : PlacedWord) (r : Contacts) : Bool := (contactsAt r u.cut).1 == 0

/-- The side orders of a word with its counterterms. -/
def contactOrders (u : PlacedWord) (r : Contacts) : SideOrders :=
  wordOrders u + (0,incomingContacts u r,outgoingContacts u r)

/-- The graphs with the side orders `p`. -/
def entriesWith (p : SideOrders) : List (CatalogueEntry 1) :=
  (coreEntries (SideOrders.total p)).filter fun e => entryOrders e == p

/-- The counterterms with which the word `u` has the side orders `p`. -/
def contactsWith (p : SideOrders) (u : PlacedWord) : List Contacts :=
  (contactsOfOrder u.sites.length (SideOrders.total p - u.photonCount)).filter fun r =>
    isCore u r && contactOrders u r == p

/-- The sum of the values of all words with counterterms, with the side orders `p`. -/
def wordSum (P : Params) (D : Ct) (m : Bool) (p : SideOrders) :=
  ∑ i ∈ Finset.Icc 1 (SideOrders.total p), ∑ u ∈ representatives true i,
    ((contactsWith p u).map (entryValue P D (if m then .pauli else .charge) 1 u)).sum

/-- `Y e` is the magnetic moment or the charge of `e`. -/
def HasProjection (P : Params) (D : Ct) (m : Bool) (Y : EntryValues) (e : CatalogueEntry 1) :
    Prop :=
  if m then Soft P.m (entryVertex P D e) (Y e) else IsChargeOf P D Y e

/-- At least one crossing photon, and total order at most four for the magnetic moment and three
for the charge. -/
def IsRelevant (m : Bool) (p : SideOrders) : Prop :=
  0 < p.1 ∧ SideOrders.total p ≤ if m then 4 else 3

/-- The sum of the coefficients of all graphs with the side orders `p`. -/
def graphSum (P : Params) (Y : EntryValues) : OrderSeries := fun p =>
  ((entriesWith p).map fun e => entryCoefficient P Y (SideOrders.total p,e)).sum

/-- The side orders of a graph, read from its code. -/
def EntryOrdersOfCode : Prop := ∀ n, 1 ≤ n → n ≤ 4 →
  ∀ u r, IsEntry .pauli n u r → ∀ e ∈ vertexCatalogue n, e.code = wordCode u r →
    externalOrder e = 2 * (contactsAt r u.cut).1 + 1 ∧
    let a := contactOrders u r
    0 < a.1 ∧ crossingPhotons e = a.1 ∧ orderAfter e = 2*a.2.1+a.1 ∧ orderBefore e = 2*a.2.2+a.1

/-- The codes of the graphs with given side orders are those of the words with counterterms with
these side orders. -/
def CodesEntriesWith : Prop := ∀ p : SideOrders, 0 < p.1 → SideOrders.total p ≤ 4 →
  ((entriesWith p).map CatalogueEntry.code).Perm
    ((List.range (SideOrders.total p)).flatMap fun i =>
      (representatives true (i+1)).toList.flatMap fun u => (contactsWith p u).map (wordCode u))

/-- **The graphs with given side orders have values**, and their sum is the sum over the words with
counterterms. -/
def GraphSumEqWordSum : Prop := ∀ P D, Physical P → ∀ m p, IsRelevant m p →
  (∃ Y, ∀ e ∈ entriesWith p, HasProjection P D m Y e) ∧
  ∀ Y, (∀ e ∈ entriesWith p, HasProjection P D m Y e) → graphSum P Y p = wordSum P D m p

/-- The factor of one side of the external vertex, summed over all counterterms. -/
def sideWeight (D : Ct) (sites inserts : ℕ) : Coefficients :=
  convolution (convolutionPower (convolution (vertexSeries D) (reciprocal (kineticSeries D)))
      sites) (convolutionPower (massSeries D) inserts)

/-- All counterterms with given orders on the two sides together give the product of two factors,
one for each side. -/
def SumInsertionWeightSides : Prop := ∀ D u, PlacedWord.IsFor u .pauli → ∀ l r,
    u.photonCount+l+r ≤ 4 →
  ∀ j k, u.photonCount+j+k ≤ 4 → ∀ a ∈ u.massOrders j k,
  let L := (contactsOfOrder u.sites.length (l+r)).filter fun d =>
    isCore u d && incomingContacts u d == l && outgoingContacts u d == r
  (L.map fun d => insertionWeight D u d a).sum =
    sideWeight D u.cut j l * sideWeight D (u.sites.length-1-u.cut) k r

/-- If `δ₁ = δ₂` at the first two levels, the vertices and lines of a side cancel, up to the
difference at the third level. -/
def SideWeightEq : Prop := ∀ D, HasLowerWard D → ∀ n j i, i ≤ 3 →
  sideWeight D n j i = convolutionPower (massSeries D) j i +
    if i = 3 ∧ j = 0 then (n : ℂ) * wardDefect D else 0

/-- The term that is left in set 1 if `δ₁` and `δ₂` differ at the third level. -/
def orderDefect (P : Params) (D : Ct) (p : SideOrders) : ℂ :=
  if p = (1,3,0) ∨ p = (1,0,3) then wardDefect D * massJet P .pauli 1 0 1 else 0

/-- **The sum over the words with counterterms is the vertex series with the mass series on both
sides**, up to one term in set 1. -/
def WordSumEq (h : ℕ) : Prop := ∀ P D, Physical P → HasLowerWard D →
    AgreeUpTo h (massSeries D) (bareMassSeries P) →
  ∀ m p, IsRelevant m p → p.2.1 ≤ h → p.2.2 ≤ h →
  wordSum P D m p = withSideMasses P m p + orderDefect P D p

/-- `Y` gives the magnetic moment of all graphs through order four. -/
def AreMoments (P : Params) (D : Ct) (Y : EntryValues) : Prop :=
  ∀ n, 1 ≤ n → n ≤ 4 → IsMomentOf P D (coreEntries n) Y

/-- `Y` gives the charge of all graphs through order three. -/
def AreCharges (P : Params) (D : Ct) (Y : EntryValues) : Prop :=
  ∀ n, 1 ≤ n → n ≤ 3 → ∀ e ∈ coreEntries n, IsChargeOf P D Y e

/-- `Y` gives all magnetic moments and charges. -/
def AreValues (P : Params) (D : Ct) (Y : ProjectedValues) : Prop :=
  AreMoments P D Y.pauli ∧ AreCharges P D Y.charge

/-- The magnetic moment over the charge, from the graphs. -/
def graphQuotient (P : Params) (Y : ProjectedValues) :=
  OrderSeries.mul (graphSum P Y.pauli) (OrderSeries.inv (OrderSeries.one + graphSum P Y.charge))

/-- Without a crossing photon there are no graphs and no words. -/
def NoCrossingNoGraph : Prop := ∀ p, p.1 = 0 →
  entriesWith p = [] ∧ ∀ P m, withSideMasses P m p = 0

/-- All graphs have magnetic moments and charges, and these give the values on each set. -/
def ExistsValues : Prop := ∀ P D, Physical P → (∃ Y, AreValues P D Y) ∧
  ∀ Y, AreValues P D Y → ∀ s, IsValueOnSet s P D Y

/-- The value of a set does not depend on the choice of the values of the graphs. -/
def SetGraphValueUnique : Prop := ∀ s P D Y Y', IsValueOnSet s P D Y → IsValueOnSet s P D Y' →
  setGraphValue P Y s = setGraphValue P Y' s

/-- The value of the set `s` is the regulated integral, up to the term with the difference of `δ₁`
and `δ₂` in set 1. -/
def SetResidual (s : SetIndex) : Prop := ∀ P D, Physical P → SetConditions s P D →
  ∀ Y, IsValueOnSet s P D Y →
    setGraphValue P Y s = regulatedValue Reference.values s P.m (P.mγ,P.Λ) +
      if s = 0 then wardCorrection P D / 256 else 0

/-- One term of the product of two families: the photons `U` belong to the first factor. -/
def splitProduct (f g : SidedSeries) (T U : Finset Photon) (c : Sides) (t : Times) :=
  f c t U * g c t (T \ U)

/-- One term of a product: it is integrable, its regulated integral is the product of the two
integrals, and it depends on the sides and parameters of its photons only. -/
def SplitProductIntegral : Prop := TimeIntegralMul → ∀ P, Physical P → ∀ b l l' h h' f g a d,
  HasCoefficients P b l h f a → HasCoefficients P b l' h' g d →
  ∀ T : Finset Photon, T.card ≤ h+l' → T.card ≤ h'+l → ∀ U ⊆ T, ∀ c, ordersOf c T ≤ b →
  IsRegulatedIntegrable P T (splitProduct f g T U c) ∧
    timeIntegral P T (splitProduct f g T U c) =
      timeIntegral P U (fun t => f c t U) * timeIntegral P (T \ U) (fun t => g c t (T \ U)) ∧
    ∀ c', (∀ i ∈ T, c i = c' i) → ∀ t ∈ orth Photon, ∀ s ∈ orth Photon,
      (∀ i ∈ T, t i = s i) → splitProduct f g T U c t = splitProduct f g T U c' s

/-- The integral of a product, summed over the sides, as a sum over the photons and the side orders
of the first factor. -/
def SidedIntegralMul : Prop := TimeIntegralMul → SidesOnUnion → SplitProductIntegral → ∀ P,
    Physical P → ∀ b l l' h h' f g a d,
  HasCoefficients P b l h f a → HasCoefficients P b l' h' g d →
  ∀ T : Finset Photon, T.card ≤ h+l' → T.card ≤ h'+l → ∀ p ≤ b, SideOrders.total p = T.card →
    sidedIntegral P T p (sidedMul f g) =
      ∑ U ∈ T.powerset, ∑ r ∈ SideOrders.below p with SideOrders.total r = U.card,
        sidedIntegral P U r f * sidedIntegral P (T \ U) (p-r) g

/-- This sum is the coefficient of the product of the two series in three variables, times `n!`. -/
def SumSidedIntegralMul : Prop := SumFactorialMulFactorial → ∀ P b l l' h h' f g a d,
  HasCoefficients P b l h f a → HasCoefficients P b l' h' g d →
  ∀ T : Finset Photon, T.card ≤ h+l' → T.card ≤ h'+l → ∀ p ≤ b, SideOrders.total p = T.card →
    (∑ U ∈ T.powerset, ∑ r ∈ SideOrders.below p with SideOrders.total r = U.card,
      sidedIntegral P U r f * sidedIntegral P (T \ U) (p-r) g) = (T.card.factorial :
          ℂ) * OrderSeries.mul a d p

/-- The bare self-energies of one side have the momentum integrals of the words as coefficients. -/
def HasCoefficientsSelfEnergy : Prop := TimeIntegralTimeValue Reference.values → BareValueRename →
    SumPlacedWords →
  ∀ P, Physical P → ∀ b, SideOrders.total b ≤ 4 →
  ∀ side, (side = Side.before ∨ side = Side.after) → ∀ j, j ≤ 4 →
    HasCoefficients P b 1 (4-j) (selfEnergyTerm Reference.values side j) (onSide side (massJetSplit
        P .self 1 j 0))

/-- The bare vertices have the momentum integrals of the words as coefficients. -/
def HasCoefficientsVertex : Prop := TimeIntegralTimeValue Reference.values → BareValueRename →
    SumPlacedWords →
  ∀ P, Physical P → ∀ b, SideOrders.total b ≤ 4 →
  ∀ m j k, j ≤ 4 → k ≤ 4 →
    HasCoefficients P b 1 (4-(j+k)) (vertexTerm Reference.values m j k) (vertexJet P m j k)

/-- If a family has the coefficients `a` and equals the renormalized magnetic moment on the set
`s`, then the regulated integral of the set is `setCoefficient s a`. -/
def RegulatedValueEqSetCoefficient : Prop := ∀ P, Physical P → ∀ s f a,
  (∀ b ∈ setOrders s, HasCoefficients P b 1 4 f a) →
  ∀ W, (∀ c, IsInSet s c → ∀ t ∈ orth Photon, renormalizedMoment W 4 t c Finset.univ =
      f c t Finset.univ) →
    IntegrableOn (regulatedDensity W s P.m (P.mγ,P.Λ)) (orth Photon) ∧
    regulatedValue W s P.m (P.mγ,P.Λ) = setCoefficient s a

/-- The vertex graphs are irreducible, with one open line and no closed loop, in the catalogue
order, and the sign of their pairing is `1`. -/
def CatalogueShape : Prop := ∀ n, 1 ≤ n → n ≤ 4 → ∀ r ∈ vertexCatalogue n,
  IsOnePI r.C ∧ ThreeLoop.IsOpenLineOnly r.C ∧ Graded.gradedOrder r.kinds r.g = 2*n+1 ∧
  r.lineOrder = (List.finRange r.N).reverse ∧ fermionSign r.C = 1

/-- A vertex graph with the code of a word with counterterms has the photon lines of the word. -/
def CatalogueWiring : Prop := ∀ n, 1 ≤ n → n ≤ 4 → ∀ u r, IsEntry .pauli n u r →
  u.IsFor .pauli ∧ ∀ e ∈ vertexCatalogue n, e.code = wordCode u r → HasWiring e u r

/-- The side orders of a graph add up to its order. -/
def TotalEntryOrders : Prop := ∀ n, 1 ≤ n → n ≤ 4 → ∀ e ∈ coreEntries n,
    SideOrders.total (entryOrders e) = n

/-- **The charge of a graph is the momentum integral of its word.** -/
def IsChargeOfEntry : Prop := ∀ P D, Physical P → ∀ n, 1 ≤ n → n ≤ 3 →
  ∀ u r, IsEntry .charge n u r → ∀ e ∈ vertexCatalogue n, e.code = wordCode u r →
    Tendsto (chargeTrace P.m (entryVertex P D e)) (𝓝[>] 0)
      (𝓝 (unitFactor P .charge n * entryValue P D .charge 1 u r))

/-- The magnetic moment and the charge of a graph with given side orders are the values of its
word. -/
def HasProjectionEntry : Prop := ∀ P D, Physical P → ∀ m p, IsRelevant m p →
  ∀ i ∈ Finset.Icc 1 (SideOrders.total p), ∀ u ∈ representatives true i,
  ∀ r ∈ contactsWith p u, ∀ e ∈ entriesWith p, e.code = wordCode u r →
    let q := if m then Projection.pauli else Projection.charge
    HasProjection P D m (fun _ => unitFactor P q (SideOrders.total p) * entryValue P D q 1 u r) e

/-- The graphs of the set `s` are those with the side orders of `s`, in both directions. -/
def SetEntriesPerm (s : SetIndex) : Prop := (setEntries s).Perm ((setOrders s).toList.flatMap
    entriesWith)

/-- The numbers of graphs of the set `s` without and with counterterms. -/
def SetEntriesLength (s : SetIndex) : Prop :=
  (bareEntries s).length = (![148,148,40,50,108,24] : SetIndex → ℕ) s ∧
  (countertermEntries s).length = (![312,208,168,112,72,0] : SetIndex → ℕ) s

/-- The number of products of the set `s`. -/
def SetProductsLength (s : SetIndex) : Prop :=
  (setProducts s).length = (![0,136,0,64,128,23] : SetIndex → ℕ) s

/-- The first part of the facts on the catalogue. -/
theorem catalogueShape_of (h : CatalogueFacts) : CatalogueShape := h.2

/-- The photon lines of the vertex graphs. -/
theorem catalogueWiring_of (h : HasWiringOfCode) : CatalogueWiring := by
  intro n hn hn' u r hu
  obtain ⟨hf, _, he⟩ := h .pauli n ⟨hn, hn'⟩ u r hu
  exact ⟨hf, fun e hmem => he e hmem (by decide)⟩

/-- The numbers of graphs and of products together. -/
theorem hasSetCounts_of {s} (hp : SetEntriesLength s) (hc : SetProductsLength s) : HasSetCounts s :=
  ⟨hp.1, hp.2, hc⟩

/-- The two cases that are used: two or three orders. -/
def IsShellOrder (h : ℕ) := h = 2 ∨ h = 3

/-- The self-energy on the shell has the limit given by the sum over all entries, through order
`h`. -/
def SelfEnergyAtShell (h : ℕ) : Prop := ∀ P D, Physical P → ∀ n, 1 ≤ n → n ≤ h →
  Tendsto (openSelfEnergy P D n 1) (𝓝[>] 0) (𝓝 (unitFactor P .self n * orderSum P D .self 1 n))

/-- From the conditions through order `h`: the lower Ward identity, and the mass series is the
solution of the mass condition. -/
def MassAgrees (h : ℕ) : Prop := ∀ P D, Physical P → ShellConditions P D h →
  HasLowerWard D ∧ AgreeUpTo h (massSeries D) (bareMassSeries P)

/-- If two mass series agree below the index `n`, the self-energies with these series agree up to
`n`. -/
def WithMassCongr : Prop := ∀ P, Physical P → ∀ a b : Coefficients, ∀ n ≤ 3,
  (∀ i < n, a i = b i) → AgreeUpTo n (withMass P .self 1 a) (withMass P .self 1 b)

/-- The rest energy lies in the range of the energy. -/
theorem near_one (P : Params) (hp : Physical P) (q : Projection) : IsNearShell P q 1 := by
  have h : 0 < contourShift P := lt_min (by norm_num) (div_pos hp.hγ (mul_pos two_pos hp.hm))
  exact ⟨by simpa using half_pos h, fun _ => rfl⟩

/-- The limit on the shell, from the limit near the shell. -/
theorem selfEnergyAtShell_of {h} (he : TendstoOpenSelfEnergy h) : SelfEnergyAtShell h :=
  fun P D hp i hi hi' => he P D hp i hi hi' 1 (near_one P hp .self)

/-- The mass series is the solution of the mass condition. -/
theorem massAgrees_of_series {h} (hm : SeriesEqOfConditions h) : MassAgrees h := by
  intro P D hp hj
  obtain ⟨hl, ha, _⟩ := hm P D hp hj
  exact ⟨hl, ha⟩

/-- The conditions at three orders contain those at two orders. -/
theorem isOnShellTwo_of_isOpenLineOnShell {P : Params} {D : Ct} (hj : IsOpenLineOnShell P D) :
    IsOnShellTwo P D :=
  fun j hj1 hj2 => hj j hj1 (by omega)

/-- If the derivative of the self-energy is the charge and vanishes, then `δ₁ = δ₂` at the third
level. -/
private theorem ward_of_derivative : (HasLowerWardOfConditions → OrderSumEqZero 3 →
    HasDerivAtOrderSum → HasDerivAtOrderSumZero → (∀ P X, Physical P → IsOpenLineOnShell P X →
        ∀ k : ℕ, k ≤ 2 → X.d₁ (flavors P).openLine k = X.d₂ (flavors P).openLine k)) := by
  intro h0 h3 h11 h12 P D hp hj k hk
  have hl := h0 P D hp (isOnShellTwo_of_isOpenLineOnShell hj)
  change D.d₁ electron k = D.d₂ electron k
  by_cases h : k ≤ 1
  · exact hl k h
  have hk2 : k = 2 := by omega
  subst k
  have hz := (h3 P D hp hj 3 (by decide) (by decide)).2
  have hd := (h11 P D hp hl).unique (h12 P D hp hj)
  rw [hz, sub_zero] at hd
  have he : vertexSeries D 3 = kineticSeries D 3 := sub_eq_zero.mp hd
  have hn : (16 * (Real.pi : ℂ)^2)^3 ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hpi))
  change unitCoefficients 3 + countertermCoeff D.d₁ 3 = unitCoefficients 3 +
      countertermCoeff D.d₂ 3 at he
  have hct : (16 * (Real.pi : ℂ)^2)^3 * (D.d₁ electron 2 : ℂ) =
      (16 * (Real.pi : ℂ)^2)^3 * (D.d₂ electron 2 : ℂ) := add_left_cancel he
  exact Complex.ofReal_injective (mul_left_cancel₀ hn hct)

/-- **The Ward identity at the third level**, from the derivative of the self-energy. -/
theorem openVertex_eq_openField_of_shell (a1 : ContourShiftBounds) (a2 :
    HalfShiftLeReDenominator) (a8 : IntegrableMajorant) (a9 : IntegrableJointIntegrand)
    (d : LoopSumEq) (h0 : HasLowerWardOfConditions) (h1 : TendstoOpenSelfEnergy 3) (h3 :
        OrderSumEqZero 3)
    (h7 : HasDerivAtLine) (h8 : (ContourShiftBounds → HalfShiftLeReDenominator → HasDerivAtLine →
        HasDerivAtSelfEnergyIntegrand)) (h9 : (ContourShiftBounds → HalfShiftLeReDenominator →
            HasDerivAtLine → NormSelfEnergyIntegrandSubLe)) (h10 : (ContourShiftBounds →
                IntegrableMajorant → IntegrableJointIntegrand → HasDerivAtSelfEnergyIntegrand →
                    NormSelfEnergyIntegrandSubLe → HasDerivAtMassJet))
    (h11 : (LoopSumEq → HasDerivAtMassJet → HasDerivAtOrderSum)) (h12 : (TendstoOpenSelfEnergy 3 →
        HasDerivAtOrderSumZero)) : (∀ P X, Physical P → IsOpenLineOnShell P X → ∀ k : ℕ, k ≤ 2 →
            X.d₁ (flavors P).openLine k = X.d₂ (flavors P).openLine k) :=
  ward_of_derivative h0 h3 (h11 d (h10 a1 a8 a9 (h8 a1 a2 h7) (h9 a1 a2 h7))) (h12 h1)

/-- At the first two orders the codes of the self-energy graphs are those of the words with
counterterms. -/
def SelfEnergyCodesTwo : Prop := ∀ n, 1 ≤ n → n ≤ 2 →
    ((selfEnergyCatalogue n).map CatalogueEntry.code).Perm (codeList false n)

/-- At the first two orders the self-energy graphs are irreducible, with one open line, of the
right order, and with the sign `1`. -/
def SelfEnergyFactsTwo : Prop := ∀ n, 1 ≤ n → n ≤ 2 → ∀ r ∈ selfEnergyCatalogue n,
  IsOnePI r.C ∧ IsOpenSelfEnergy r.C ∧ Graded.gradedOrder r.kinds r.g = 2*n ∧ fermionSign r.C = 1

/-- Each placed word has a crossing photon. -/
theorem crossing_pos_of_mem_placedWords {u : PlacedWord} {n : ℕ} (h : u ∈ representatives true n) :
    0 < (wordOrders u).1 := by
  obtain ⟨w,hw,hu⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  change a ∈ (Finset.Ico 1 (List.ofFn w).length).image some at ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  have ht := (Finset.mem_filter.mp hw).2
  change 0 < sideCount (sidesAt (List.ofFn w) p) Side.crossing (List.ofFn w).toFinset
  rw [ht.2.1]
  exact sideCount_crossing_pos ht (Finset.mem_Ico.mp hp) (fun _ _ => rfl)

/-- The members are the triples that are at most `p`. -/
theorem mem_below {r p} : r ∈ SideOrders.below p ↔ r ≤ p := by
  simp only [SideOrders.below, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  rfl

end

end QED.FourLoop.GroupV.Link
