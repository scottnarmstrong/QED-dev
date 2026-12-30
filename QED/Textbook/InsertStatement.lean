/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.WardLoop
public import QED.GradedProof.LeptonFamilies.PhotonCone
public import QED.TwoLoop.RoutingChange

/-!
# Inserting a photon at zero transfer
-/

@[expose] public section

open MeasureTheory Complex QED.WickModel QED.Graded QED.PowerCounting
open QED.PowerCounting.Frame QED.Dirac QED.TwoLoop.Bridge QED.TwoLoop.Routing
open QED.TwoLoop.Relabel QED.LeptonFamilies QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV
open scoped Classical Matrix

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} [Fintype F] [DecidableEq F]

/-- The direction for differentiation with respect to the covariant momentum component. -/
def direction (ν : Fin 4) : Vec := Pi.single ν (Minkowski.metric ν ν)

/-- A marked fermion vertex belongs to the specified closed cycle, or to an open path
when the cycle is absent. -/
def onPath (C : Contraction nf na κ) (z : Option (ClosedLoop C))
    (t : Wick.FermionVertex κ) : Prop :=
  tag C (.inr t) = z

/-- Shift the incoming external fermion momenta if the open paths are being differentiated. -/
def shiftIncoming (C : Contraction nf na κ) (z : Option (ClosedLoop C))
    (p : Fin nf → Vec) (ν : Fin 4) (s : ℝ) : Fin nf → Vec :=
  fun i => p i + if z = none then s • direction ν else 0

/-- Shift the momentum of every internal fermion line on the chosen path or cycle. -/
def shiftLines (C : Contraction nf na κ) (z : Option (ClosedLoop C))
    (w : Line C → CVec) (ν : Fin 4) (s : ℝ) : Line C → CVec :=
  fun i => w i + match i with
    | .inl f => if onPath C z f.1 then s • cv (direction ν) else 0
    | .inr _ => 0

/-- The propagator as a spin matrix, including the frozen factor of one over i. -/
def electron (Φ : Lepton.Flavors F) (f : F) (w : CVec) : Mat :=
  QED.LeptonFamilies.prop Φ 0 f w

/-- The ordinary vertex matrix for the external photon component. -/
def probeVertex (P : Params) (ν : Fin 4) : Mat :=
  (I * (P.e : ℂ)) • gamma ν

/-- The graded two-fermion counterterm at complex momentum. -/
def kineticVertex (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (f : F) (k : ℕ) (w : CVec) : Mat :=
  (-I) • (((P.e ^ (2 * (k + 1)) * D.d₂ f k : ℝ) : ℂ) • slashC w +
    ((P.e ^ (2 * (k + 1)) * D.dm f k * Φ.mass f : ℝ) : ℂ) • (1 : Mat))

/-- The fermion momentum entering a vertex at its unbarred fermion field. -/
def psiComplex (C : Contraction nf na κ) (p : Fin nf → Vec) (w : Line C → CVec)
    (t : Wick.FermionVertex κ) : CVec :=
  match h : C.1.1 (.inr t) with
  | .inl i => cv (p i)
  | .inr _ => w (.inl ⟨t, by simp [h]⟩)

/-- The spin-vertex entry with its physical flavour and grading, continued to complex momentum. -/
def spinEntry (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
    (φ : Flavoring F κ) (α β : Wick.FermionVertex κ → Fin 4)
    (lor : Wick.PhotonSlot κ → Fin 4) (t : Wick.FermionVertex κ) (w : CVec) : ℂ :=
  if κ t.1 = .fermionCt then
    kineticVertex P Φ D (φ t) (level g t.1) w (α t) (β t)
  else
    QED.PowerCounting.vertex P D g α β lor (φ t) (Φ.mass (φ t)) t.1 0 0

/-- The spin entry of the contact vertex obtained by differentiating the kinetic counterterm. -/
def contactEntry (P : Params) (D : Counterterms F) (g : Grading κ)
    (φ : Flavoring F κ) (α β : Wick.FermionVertex κ → Fin 4)
    (t : Wick.FermionVertex κ) (ν : Fin 4) : ℂ :=
  if κ t.1 = .fermionCt then
    ((P.e ^ (2 * (level g t.1 + 1)) * D.d₂ (φ t) (level g t.1) : ℝ) : ℂ) *
      probeVertex P ν (α t) (β t)
  else 0

/-- A single local replacement of a fermion propagator by two propagators and a photon vertex,
or of a kinetic counterterm by its contact vertex. -/
abbrev Mark (C : Contraction nf na κ) := FermionLine C ⊕ Wick.FermionVertex κ

/-- The amplitude with an optional marked insertion, at arbitrary complex line momenta.
All spin and Lorentz indices and the regulator flavours are summed. With no mark the
factors are the original ones; a line mark gives the two propagators with the
ordinary vertex between them, and a vertex mark gives the differentiated counterterm. -/
def markedAmplitude (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (p : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (w : Line C → CVec)
    (ν : Fin 4) (m : Option (Mark C)) : ℂ :=
  ∑ φ ∈ (Finset.univ : Finset (Flavoring F κ)).filter (Preserves Φ C),
    (loopWeight Φ C φ : ℂ) *
      ∑ α, ∑ β, ∑ lor,
        matchLegs α β lor a b μ C *
          (lightBoundary P Φ D g α β lor q C *
            ∏ u : PhotonLine C,
              lifted P Φ D g α β lor (.inr u : Line C) (w (.inr u)) *
              dProdC 0 [P.mγ, P.Λ] (w (.inr u))) *
          ((∏ t : Wick.FermionVertex κ,
            if m = some (.inr t) then contactEntry P D g φ α β t ν else
              spinEntry P Φ D g φ α β lor t (psiComplex C p w t)) *
           ∏ f : FermionLine C,
             (if m = some (.inl f) then
               electron Φ (φ f.1) (w (.inl f)) * probeVertex P ν *
                 electron Φ (φ f.1) (w (.inl f))
             else electron Φ (φ f.1) (w (.inl f))) (β f.1) (α f.tail))

/-- The sum of all ordinary insertions on the chosen closed cycle or on the open paths. -/
def lineInsertions (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (p : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (w : Line C → CVec)
    (ν : Fin 4) (z : Option (ClosedLoop C)) : ℂ :=
  ∑ f ∈ Finset.univ.filter (fun f : FermionLine C => onPath C z f.1),
    markedAmplitude P Φ D C g p q a b μ w ν (some (.inl f))

/-- The sum of all kinetic contact insertions on the chosen cycle or on the open paths. -/
def contactInsertions (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (p : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (w : Line C → CVec)
    (ν : Fin 4) (z : Option (ClosedLoop C)) : ℂ :=
  ∑ t ∈ Finset.univ.filter (onPath C z),
    markedAmplitude P Φ D C g p q a b μ w ν (some (.inr t))

/-- The fermion lines have no mass pole at the specified complex momenta. -/
def NoFermionPole (Φ : Lepton.Flavors F) (C : Contraction nf na κ)
    (w : Line C → CVec) : Prop :=
  ∀ (f : FermionLine C) (x : F), denC (Φ.mass x) 0 (w (.inl f)) ≠ 0

/-- Pointwise zero-transfer insertion identity for any cycle or for the open paths.
The minus charge times the directional derivative of the regulated amplitude equals
the sum of both kinds of insertion. -/
def PointwiseInsertion : Prop :=
  ∀ (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (p : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (w : Line C → CVec)
    (ν : Fin 4) (z : Option (ClosedLoop C)),
    P.e ≠ 0 → NoFermionPole Φ C w →
    HasDerivAt
      (fun s : ℝ => -(P.e : ℂ) * amplitude P Φ D g (shiftIncoming C z p ν s) q a b μ
        (shiftLines C z w ν s) 0)
      (lineInsertions P Φ D C g p q a b μ w ν z +
        contactInsertions P Φ D C g p q a b μ w ν z) 0

/-- A closed-cycle shift in a complex multiple of the covariant coordinate direction.
In particular an imaginary time-component shift is obtained with the multiple i. -/
def ClosedPointwiseInsertion : Prop :=
  ∀ (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (p : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (w : Line C → CVec)
    (ν : Fin 4) (z : ClosedLoop C) (lam : ℂ),
    P.e ≠ 0 → NoFermionPole Φ C w →
    HasDerivAt
      (fun s : ℝ => -(P.e : ℂ) * amplitude P Φ D g p q a b μ
        (fun i => w i + match i with
          | .inl f => if onPath C (some z) f.1 then s • (lam • cv (direction ν)) else 0
          | .inr _ => 0) 0)
      (lam * (lineInsertions P Φ D C g p q a b μ w ν (some z) +
        contactInsertions P Φ D C g p q a b μ w ν (some z))) 0

/-- The selected Wick sum, using the limit on the imaginary-energy contour.
The weights, order filter and grading range are those of the frozen sum. -/
def weightedSum (nf na K : ℕ)
    (S : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction nf na κ → Grading κ → Prop)
    (V : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction nf na κ → Grading κ → ℂ) : ℂ :=
  ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K + 1)).filter
          (fun g => gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction nf na κ)).filter (fun C => S C g),
          ((fermionSign C : ℤ) : ℂ) * V C g

/-- The distinguished photon attaches to a fermion vertex of the specified kind and is
on a closed cycle exactly when the flag is true. -/
def markedKind (C : Contraction nf (na + 1) κ) (kind : Wick.VertexKind) (closed : Bool) :
    Prop :=
  ∃ (t : Wick.FermionVertex κ) (a : Wick.PhotonSlot κ),
    a.1 = t.1 ∧ C.1.2 (.inl (Fin.last na)) = .inr a ∧ κ t.1 = kind ∧
      (tag C (.inr t)).isSome = closed

/-- The non-singleton part of the graded amplitude with the last photon of zero momentum
on an ordinary vertex, classified by whether it is on a closed cycle. -/
def ordinaryPart (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (K : ℕ) (closed : Bool) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4) : ℂ :=
  weightedSum nf (na + 1) K
    (fun {N} {_} C _ => 1 < N ∧ IsOnePI C ∧ markedKind C .gauge closed)
    (fun C g => limitValue P Φ D C g po pi (Fin.snoc q 0) a b (Fin.snoc μ ν))

/-- The ordinary marked amplitude including the singleton gauge vertex and tadpole. -/
def fullOrdinaryPart (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (K : ℕ) (closed : Bool) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4) : ℂ :=
  weightedSum nf (na + 1) K
    (fun C _ => IsOnePI C ∧ markedKind C .gauge closed)
    (fun C g => limitValue P Φ D C g po pi (Fin.snoc q 0) a b (Fin.snoc μ ν))

/-- The part with the last photon at a vertex counterterm of a prescribed level. -/
def countertermPart (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (K k : ℕ) (closed : Bool) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4) : ℂ :=
  weightedSum nf (na + 1) K
    (fun {_} {κ} C g => IsOnePI C ∧
      ∃ (t : Wick.FermionVertex κ) (s : Wick.PhotonSlot κ),
        s.1 = t.1 ∧ C.1.2 (.inl (Fin.last na)) = .inr s ∧
        κ t.1 = .gaugeCt ∧ level g t.1 = k ∧ (tag C (.inr t)).isSome = closed)
    (fun C g => limitValue P Φ D C g po pi (Fin.snoc q 0) a b (Fin.snoc μ ν))

/-- The frozen line momenta on the imaginary-energy contour, with real displacement
of the loop energies. -/
def imaginaryMomenta (C : Contraction nf na κ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (θ : Shift (n C))
    (x : Loops (n C)) (i : Line C) : CVec :=
  QED.PowerCounting.lc (coefficients C i) (QED.GradedProof.X0.extPart C po pi q i)
    (move θ I (times x) (spaces x))

/-- One locally inserted density on the unshifted imaginary-energy contour. -/
def markedDensity (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4) (m : Mark C)
    (x : Loops (n C)) : ℂ :=
  (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
    markedAmplitude P Φ D C g pi q a b μ (imaginaryMomenta C po pi q 0 x) ν (some m)

/-- The original regulated density on the imaginary-energy contour with a real displacement. -/
def originalDensity (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (θ : Shift (n C))
    (x : Loops (n C)) : ℂ :=
  (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
    amplitude P Φ D g pi q a b μ (imaginaryMomenta C po pi q θ x) 0

/-- The sum of local insertions, with their original loop normalization and Wick Jacobian,
over all cycles or over the open paths according to the flag. -/
def integratedInsertions (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4) (closed contact : Bool) : ℂ :=
  I ^ n C * ∫ x : Loops (n C),
    (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
    let A := if contact then contactInsertions else lineInsertions
    if closed then
      ∑ z : ClosedLoop C, A P Φ D C g pi q a b μ (imaginaryMomenta C po pi q 0 x) ν (some z)
    else A P Φ D C g pi q a b μ (imaginaryMomenta C po pi q 0 x) ν none

/-- Every contributing reduced graph has a pole-clearing contour with zero displacement. -/
def Unshifted (P : Params) (Φ : Lepton.Flavors F) (nf na K : ℕ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) : Prop :=
  ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
    IsOnePI C → gradedOrder κ g = K → LineClear P Φ po pi q C 0

/-- The ordinary vertex insertion correspondence, summed over the Wick labels and the
fermion lines. The reduced graph has one lower unit of charge order. The inserted contours
are transported from the unshifted contours of the reduced graphs. -/
def OrdinaryInsertion : Prop :=
  ∀ (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (rep : F → F)
    (K : ℕ) (closed : Bool) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4),
    0 < nf + na → Blocks Φ rep → BlockedBelow D rep ((K + 1) / 2) →
    Unshifted P Φ nf na K po pi q →
    (∑ i, po i) = (∑ i, pi i) + ∑ j, q j →
    ordinaryPart P Φ D (K + 1) closed po pi q a b μ ν =
      weightedSum nf na K (fun C _ => IsOnePI C)
        (fun C g => integratedInsertions P Φ D C g po pi q a b μ ν closed false)

/-- With field counterterms common to the flavour block, the kinetic replacements give
the ordinary terms of lower order times the corresponding field-renormalization coefficient.
In particular the singleton kinetic term gives the singleton gauge vertex. The coefficient is
shared by all flavours: the case of one block, the electron with its two regulator fermions.
Several independent blocks would need one coefficient for each block. -/
def ContactInsertion : Prop :=
  ∀ (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (rep : F → F)
    (K : ℕ) (closed : Bool) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4),
    0 < nf + na → Blocks Φ rep → BlockedBelow D rep ((K + 1) / 2) →
    (∀ f k, 2 * (k + 1) ≤ K → D.d₂ f k = D.d₂ Φ.openLine k) →
    Unshifted P Φ nf na K po pi q →
    (∑ i, po i) = (∑ i, pi i) + ∑ j, q j →
    weightedSum nf na K (fun C _ => IsOnePI C)
        (fun C g => integratedInsertions P Φ D C g po pi q a b μ ν closed true) =
      ∑ k ∈ Finset.range (K / 2),
        ((P.e ^ (2 * (k + 1)) * D.d₂ Φ.openLine k : ℝ) : ℂ) *
          fullOrdinaryPart P Φ D (K + 1 - 2 * (k + 1)) closed po pi q a b μ ν

/-- The distinguished gauge counterterm at level k has the same amplitude as the
demoted ordinary vertex, multiplied by the shared vertex-renormalization coefficient.
The coefficient is shared by all flavours: the case of one block, the electron with its two
regulator fermions. Several independent blocks would need one coefficient for each block. -/
def CountertermBookkeeping : Prop :=
  ∀ (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (rep : F → F) (K k : ℕ) (closed : Bool) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4),
    Blocks Φ rep → BlockedBelow D rep ((K + 2 * (k + 1)) / 2) →
    Unshifted P Φ nf (na + 1) (K + 2 * (k + 1)) po pi (Fin.snoc q 0) →
    Unshifted P Φ nf (na + 1) K po pi (Fin.snoc q 0) →
    (∀ f, D.d₁ f k = D.d₁ Φ.openLine k) →
    countertermPart P Φ D (K + 2 * (k + 1)) k closed po pi q a b μ ν =
      ((P.e ^ (2 * (k + 1)) * D.d₁ Φ.openLine k : ℝ) : ℂ) *
        fullOrdinaryPart P Φ D K closed po pi q a b μ ν

/-- The full zero-transfer sum splits according to the kind and level of the
distinguished photon vertex and whether it is on a closed cycle. The contribution
of a photon counterterm at zero transfer vanishes. -/
def ProbePartition : Prop :=
  ∀ (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (rep : F → F)
    (K : ℕ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4),
    Blocks Φ rep → BlockedBelow D rep (K / 2) →
    Unshifted P Φ nf (na + 1) K po pi (Fin.snoc q 0) →
    (∑ i, po i) = (∑ i, pi i) + ∑ j, q j →
    limitPart P Φ D nf (na + 1) K po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) =
      fullOrdinaryPart P Φ D K true po pi q a b μ ν +
        fullOrdinaryPart P Φ D K false po pi q a b μ ν +
        ∑ k ∈ Finset.range ((K - 1) / 2),
          (countertermPart P Φ D K k true po pi q a b μ ν +
            countertermPart P Φ D K k false po pi q a b μ ν)

/-- A closed fermion cycle can be given an independent common momentum shift by
translating the frozen loop coordinates with integer coefficients. -/
def CycleRouting : Prop :=
  ∀ (C : Contraction nf na κ) (z : ClosedLoop C),
    ∃ r : Fin (n C) → ℤ,
      ∀ i : Line C, (∑ j, coefficients C i j * r j) =
        match i with
        | .inl f => if onPath C (some z) f.1 then 1 else 0
        | .inr _ => 0

/-- Shifting every open fermion path by the same momentum gives the frozen routing
at shifted external momenta after an integer combination of loop translations. -/
def OpenRouting : Prop :=
  ∀ (C : Contraction nf na κ) (po pi : Fin nf → Vec) (q : Fin na → Vec),
    ExternalsAttached C → VerticesConnected C →
    (∑ i, po i) = (∑ i, pi i) + ∑ j, q j →
    ∃ r : Fin (n C) → ℤ, ∀ (v : Vec) (ℓ : Loops (n C)) (i : Line C),
      lineMomentum₂ C (fun j => po j + v) (fun j => pi j + v) q
        (fun j => ℓ j + r j • v) i =
        lineMomentum₂ C po pi q ℓ i + match i with
          | .inl f => if onPath C none f.1 then v else 0
          | .inr _ => 0

/-- The local inserted density is the density of an irreducible graph with one more
external photon, after an integer-affine change of the loop variables. For a kinetic
replacement the new graph has an ordinary vertex at the marked site and the
field-renormalization coefficient is factored out. The coefficient is
shared by all flavours: the case of one block, the electron with its two regulator fermions.
Several independent blocks would need one coefficient for each block. -/
def MarkedDensityCorrespondence : Prop :=
  ∀ (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4) (m : Mark C),
    IsOnePI C → 0 < nf + na →
    (∑ i, po i) = (∑ i, pi i) + ∑ j, q j →
    LineClear P Φ po pi q C 0 →
    (∀ f k, 2 * (k + 1) ≤ gradedOrder κ g → D.d₂ f k = D.d₂ Φ.openLine k) →
    (∀ t, m = .inr t → κ t.1 = .fermionCt) →
    ∃ (N' : ℕ) (κ' : Fin N' → Wick.VertexKind)
      (B : Contraction nf (na + 1) κ') (h : n B = n C)
      (g' : Grading κ') (M : Matrix (Fin (n C)) (Fin (n C)) ℤ)
      (c : Fin (n C) → Vec),
      IsOnePI B ∧ IsUnit M.det ∧
      LineClear P Φ po pi (Fin.snoc q 0) B
        (fun _ j => c (Fin.cast h j) 0) ∧
      gradedOrder κ' g' = (match m with
        | .inl _ => gradedOrder κ g + 1
        | .inr t => gradedOrder κ g + 1 - 2 * (level g t.1 + 1)) ∧
      ∀ x : Loops (n C), markedDensity P Φ D C g po pi q a b μ ν m x =
        (match m with
          | .inl _ => 1
          | .inr t =>
            ((P.e ^ (2 * (level g t.1 + 1)) * D.d₂ Φ.openLine (level g t.1) : ℝ) : ℂ)) *
        originalDensity P Φ D B g' po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
          (fun _ j => c (Fin.cast h j) 0)
          (fun j => matAct M x (Fin.cast h j) +
            Fin.cons 0 (Fin.tail (c (Fin.cast h j))))

/-- The kinematic relation between a reduced graph and a graph with a zero-transfer
insertion: each new line has an old line supplying its momentum, with reversal
allowed for photon orientations, and the assignments satisfying vertex conservation
correspond by this extension and a restriction to representative lines. -/
structure RoutingSurgery {N' : ℕ} {κ' : Fin N' → Wick.VertexKind}
    (C : Contraction nf na κ) (B : Contraction nf (na + 1) κ')
    (po pi : Fin nf → Vec) (q : Fin na → Vec) where
  /-- The line of the reduced graph supplying the new line. -/
  old : Line B → Line C
  /-- The sign change on a line whose orientation is reversed. -/
  sign : Line B → ℤ
  /-- A representative new line for each old line. -/
  new : Line C → Line B
  /-- Any conserved old assignment extends to a conserved new assignment. -/
  extend : ∀ w, IsConserved C po pi q w →
    IsConserved B po pi (Fin.snoc q 0) (fun i => sign i • w (old i))
  /-- Any conserved new assignment restricts to a conserved old assignment. -/
  restrict : ∀ w, IsConserved B po pi (Fin.snoc q 0) w →
    IsConserved C po pi q (fun i => sign (new i) • w (new i))
  /-- Extension followed by restriction recovers the old momenta. -/
  left : ∀ w : Line C → Vec,
    IsConserved C po pi q w → (fun i => sign (new i) • (sign (new i) • w (old (new i)))) = w
  /-- Restriction followed by extension recovers the new momenta. -/
  right : ∀ w : Line B → Vec,
    IsConserved B po pi (Fin.snoc q 0) w →
      (fun i => sign i • (sign (new (old i)) • w (new (old i)))) = w

/-- The change of loop coordinates for a zero-transfer insertion is integer affine
and has an integer inverse, so its determinant is a unit. -/
def RoutingInsertion : Prop :=
  ∀ {N' L : ℕ} {κ' : Fin N' → Wick.VertexKind}
    (C : Contraction nf na κ) (B : Contraction nf (na + 1) κ')
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (S : RoutingSurgery C B po pi q),
    VerticesConnected C → VerticesConnected B →
    (∑ v, externalMomentum C po pi q v) = 0 →
    (∑ v, externalMomentum B po pi (Fin.snoc q 0) v) = 0 →
    loopCount C = L → loopCount B = L →
    ∃ (M : Matrix (Fin L) (Fin L) ℤ) (c : Fin L → Vec), IsUnit M.det ∧
      ∀ (ℓ : Fin L → Vec) (i : Line B),
        S.sign i • lineMomentum₂ C po pi q ℓ (S.old i) =
          lineMomentum₂ B po pi (Fin.snoc q 0) (matAct M ℓ + c) i

end

end QED.Textbook.Insertion

end
