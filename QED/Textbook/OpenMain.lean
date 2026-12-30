/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.OpenCorrespondence
public import QED.Textbook.OpenCycles
public import QED.Textbook.InsertDerivative
public import QED.Textbook.InsertPathRouting

/-! # The integrated Ward identity and equality of the electron counterterms -/

@[expose] public section

open Filter Topology Complex MeasureTheory
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.LeptonFamilies
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

open QED.Textbook.Insertion (weightedSum integratedInsertions MarkedDensityCorrespondence
  OpenRouting CycleRouting OrdinaryInsertion ContactInsertion CountertermBookkeeping
  ProbePartition pointwise_insertion closed_pointwise_insertion open_routing cycle_routing)

private theorem weighted_add (K : ℕ)
    (U V : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Grading κ → ℂ) :
    weightedSum 1 0 K (fun C _ => IsOnePI C) (fun C g => U C g + V C g) =
      weightedSum 1 0 K (fun C _ => IsOnePI C) U +
      weightedSum 1 0 K (fun C _ => IsOnePI C) V := by
  simp only [weightedSum, mul_add, Finset.sum_add_distrib]

private theorem weighted_scale (K : ℕ) (c : ℂ)
    (U : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Grading κ → ℂ) :
    weightedSum 1 0 K (fun C _ => IsOnePI C) (fun C g => c * U C g) =
      c * weightedSum 1 0 K (fun C _ => IsOnePI C) U := by
  unfold weightedSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro N _
  rw [mul_left_comm c]
  apply congrArg (fun z : ℂ => (N.factorial : ℂ)⁻¹ * z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro κ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  ring

private theorem weighted_congr (K : ℕ)
    (U V : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Grading κ → ℂ)
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ) (g : Grading κ),
      IsOnePI C → gradedOrder κ g = K → U C g = V C g) :
    weightedSum 1 0 K (fun C _ => IsOnePI C) U =
      weightedSum 1 0 K (fun C _ => IsOnePI C) V := by
  unfold weightedSum
  apply Finset.sum_congr rfl
  intro N _
  apply congrArg (fun z : ℂ => (N.factorial : ℂ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro κ _
  apply Finset.sum_congr rfl
  intro g hg
  apply Finset.sum_congr rfl
  intro C hc
  exact congrArg (fun z : ℂ => ((fermionSign C : ℤ) : ℂ) * z)
    (h C g (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hg).2)

/-- The complete integrated derivative identity follows from the pointwise insertion
rules, routing identities and graphwise density correspondence. The derivative on
the open path gives the momentum derivative; the derivatives on closed cycles integrate
to zero, with all regulator flavours included. -/
theorem openIntegratedWard_of_routing {P : Params} {D : Ct} {j : ℕ}
    (hp : Regulated P) (hb : BlockedBelow D leptonRep j)
    (hOpen : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, OpenRouting (nf := 1) (na := 0) (κ := κ))
    (hCycle : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, CycleRouting (nf := 1) (na := 0) (κ := κ))
    (hMark : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      MarkedDensityCorrespondence (nf := 1) (na := 0) (κ := κ) (F := Fields)) :
    OpenIntegratedWard P D j := by
  intro a b
  filter_upwards [rest_unshifted hp (2*j)] with t ht
  let U (closed contact : Bool) {N : ℕ} {κ : Fin N → Wick.VertexKind}
      (C : Contraction 1 0 κ) (g : Grading κ) :=
    integratedInsertions P (electronFlavors P) D C g ![V5Zero.Dirac.restVec t]
      ![V5Zero.Dirac.restVec t] ![] ![a] ![b]
      ![] 0 closed contact
  let S (closed contact : Bool) := weightedSum 1 0 (2*j) (fun C _ => IsOnePI C) (U closed contact)
  let V {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ) (g : Grading κ) :=
    I ^ n C * ∫ x, selfDerivativeDensity P D C g (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec 1)
      a b x
  let T := weightedSum 1 0 (2*j) (fun C _ => IsOnePI C) V
  have h₁ : S true false + S true true = 0 := by
    dsimp only [S]
    rw [← weighted_add]
    have h := weighted_congr (2*j) (fun C g => U true false C g + U true true C g)
      (fun _ _ => 0) (fun C g hc hg =>
        open_closed_cycles_zero hp hc hb hg (ht C g hc hg) hCycle closed_pointwise_insertion
          hMark a b)
    rw [h]
    simp [weightedSum]
  have h₂ : S false false + S false true = (P.e : ℂ) * T := by
    dsimp only [S, T]
    rw [← weighted_add, ← weighted_scale]
    apply weighted_congr
    intro N κ C g hc hg
    have hblk : Blocked (electronFlavors P) D g leptonRep C := hb.blocked (by omega)
    obtain ⟨hl, hk⟩ := open_mark_sums_integrable hp hb hc hg (ht C g hc hg) hMark a b none
    exact openPath_integrated_derivative hp hc hblk (ht C g hc hg)
      hOpen pointwise_insertion a b hl hk
  change (1 / I) * (∑ c : Bool, (S c false + S c true)) =
    (P.e : ℂ) * ((1 / I) * T)
  rw [Fintype.sum_bool, h₁, h₂]
  ring

/-- The graph correspondences needed for the all-order electron Ward identity.
Each is a statement about insertions among frozen labelled contractions and their
routings, including the weighted partition and the pointwise density correspondence. -/
structure ElectronInsertionFacts : Prop where
  /-- The weighted correspondence for ordinary marked photon insertion. -/
  ordinary : OrdinaryInsertion (nf := 1) (na := 0) (F := Fields)
  /-- The weighted correspondence for differentiated kinetic counterterms. -/
  contact : ContactInsertion (nf := 1) (na := 0) (F := Fields)
  /-- The demotion of a marked vertex counterterm with its coefficient. -/
  counterterm : CountertermBookkeeping (nf := 1) (na := 0) (F := Fields)
  /-- The partition of the full vertex by the marked vertex kind and level. -/
  partition : ProbePartition (nf := 1) (na := 0) (F := Fields)
  /-- The equality of each marked density with an irreducible inserted graph density. -/
  density : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
    MarkedDensityCorrespondence (nf := 1) (na := 0) (κ := κ) (F := Fields)

/-- Given the labelled graph insertion correspondences, on-shell renormalization
forces equality of the vertex and field counterterms at every level fixed by
renormalization, for the electron and both Pauli–Villars partners. -/
theorem d₁_eq_d₂_through_of_insertion (P : Params) (hp : Regulated P) (D : Ct) (n : ℕ)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep n) (hI : ElectronInsertionFacts) :
    ∀ f k, k < n → D.d₁ f k = D.d₂ f k := by
  apply d₁_eq_d₂_through_of_higher_openWard P hp D n hD
  intro k hk _ hlow
  have hb : BlockedBelow D leptonRep (k+1) := fun f l hl => hD.1 f l (by omega)
  apply openWard_of_correspondence hp (by omega) hb (by simpa only [Nat.add_sub_cancel] using hlow)
    hI.ordinary hI.contact hI.counterterm hI.partition
  exact openIntegratedWard_of_routing hp hb (fun {_} {_} => open_routing)
    (fun {_} {_} => cycle_routing) hI.density

end

end QED.GradedProof.Bridge

end
