/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Adapted from QED/TotalProof/FurryRevValue.lean (QED-dev, 0a752428).
This version reverses just one closed cycle with odd photon count.
"closed" and "open" in helper names denote the selected cycle and its complement.
-/
module

public import QED.FourLoop.Roster.CycleRevAmplitude
public import QED.FourLoop.Roster.CycleRevData
public import QED.Frozen.Graded.FamilyVertex
import QED.ChainProof.GradedMirrorConj
import QED.TwoLoop.LimitMirror

/-!
# Furry cancellation in the graded family vertex

The amplitude identity survives the unimodular change of routing, so the closed-cycle
reversal reindexes the selected 1PI sum and negates each term with a closed odd loop. This gives
cancellation at every order and regulator value in the graded model.
-/

public section

open Complex Matrix QED.WickModel QED.TwoLoop.Routing
open QED.ChainProof.GradedMirror (contractionValue_eq_of_loopCount)

namespace QED.CyclePilot

variable {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F)

open scoped Classical in
private theorem regulatedAmplitude_revOne (C : Contraction nf nA κ) (g : Graded.Grading κ)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ) (k' : Line (revOne C) → Fin 4 → ℝ)
    (hk : IsConserved C pOut pIn kIn ((corrRevOne C).pull k'))
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    Graded.regulatedAmplitude P Φ D (revOne C) g pIn kIn k' αOut βIn μ =
      (-1) ^ selectedPhotons C *
        Graded.regulatedAmplitude P Φ D C g pIn kIn ((corrRevOne C).pull k') αOut βIn μ := by
  unfold Graded.regulatedAmplitude
  rw [Finset.mul_sum]
  have hfil : (Finset.univ : Finset (Graded.Flavoring F κ)).filter
      (Graded.Preserves Φ (revOne C)) =
      (Finset.univ : Finset (Graded.Flavoring F κ)).filter (Graded.Preserves Φ C) :=
    Finset.filter_congr fun φ _ => preserves_revOne_iff Φ C φ
  rw [hfil]
  refine Finset.sum_congr rfl fun φ hφ => ?_
  rw [loopWeight_revOne, contractionAmplitude_revOne P Φ D C φ
    (Finset.mem_filter.mp hφ).2 g pOut pIn kIn k' hk]
  ring

/-- At conserved external momenta, closed-cycle reversal changes the value by the
parity sign of the photon fields on the selected cycle. -/
theorem contractionValue_revOne (C : Contraction nf nA κ)
    (_hatt : ∀ i j : Fin nf, C.1.1 (.inl i) ≠ .inl j) (hV : VerticesConnected C)
    (g : Graded.Grading κ) (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (hsum : ∑ v, externalMomentum C pOut pIn kIn v = 0)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    Graded.contractionValue P Φ D (revOne C) g pOut pIn kIn αOut βIn μ =
      (-1) ^ selectedPhotons C * Graded.contractionValue P Φ D C g pOut pIn kIn αOut βIn μ := by
  have hL := loopCount_revOne C
  obtain ⟨M, hM, a, hroute⟩ :=
    QED.TwoLoop.LimitMirror.exists_routing_change_of_ext (corrRevOne C) hV
      (verticesConnected_revOne hV) (externalMomentum_revOne C pOut pIn kIn) hsum rfl hL
  rw [contractionValue_eq_of_loopCount P Φ D hL, contractionValue_eq_of_loopCount P Φ D rfl]
  let L := loopCount C
  let c : ℂ := (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹
  let integrand (ℓ : Fin L → Fin 4 → ℝ) :=
    c * Graded.regulatedAmplitude P Φ D C g pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ)
      αOut βIn μ
  have he : (fun ℓ : Fin L → Fin 4 → ℝ =>
      c * Graded.regulatedAmplitude P Φ D (revOne C) g pIn kIn
        (lineMomentum₂ (revOne C) pOut pIn kIn ℓ) αOut βIn μ) =
      fun ℓ => (-1) ^ selectedPhotons C * integrand ((fun s => ∑ r, M s r • ℓ r) + a) := by
    funext ℓ
    have hk : IsConserved C pOut pIn kIn
        ((corrRevOne C).pull (lineMomentum₂ (revOne C) pOut pIn kIn ℓ)) := by
      rw [hroute ℓ]
      exact isConserved_lineMomentum₂ hV hsum _
    rw [regulatedAmplitude_revOne P Φ D C g pOut pIn kIn _ hk, hroute ℓ]
    exact mul_left_comm _ _ _
  change QED.TwoLoop.jointEnergyFirstIntegral L _ =
    (-1) ^ selectedPhotons C * QED.TwoLoop.jointEnergyFirstIntegral L integrand
  rw [he, QED.ChainProof.Inv.jointEnergyFirstIntegral_const_mul]
  exact congrArg _
    (QED.TwoLoop.JointIntegralInvariance.jointEnergyFirstIntegral_comp_matrix_add _
      integrand M hM a)

open scoped Classical in
theorem sum_furry_revOne (g : Graded.Grading κ)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (hm : ∑ i, pOut i = ∑ i, pIn i + ∑ j, kIn j)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    ∑ C ∈ Finset.univ.filter (fun C : Contraction nf nA κ => IsOnePI C ∧ HasOddCycle C),
      ((fermionSign C : ℤ) : ℂ) *
        Graded.contractionValue P Φ D C g pOut pIn kIn
          αOut βIn μ = 0 := by
  let S := Finset.univ.filter (fun C : Contraction nf nA κ => IsOnePI C ∧ HasOddCycle C)
  let f (C : Contraction nf nA κ) := ((fermionSign C : ℤ) : ℂ) *
    Graded.contractionValue P Φ D C g pOut pIn kIn
      αOut βIn μ
  have hmem {C : Contraction nf nA κ} (hC : C ∈ S) : revOne C ∈ S := by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      isOnePI_revOne_iff, hasOddCycle_revOne_iff] using hC
  have hf (C : Contraction nf nA κ) (hC : C ∈ S) : f (revOne C) = -f C := by
    obtain ⟨hPI, hOdd⟩ := (Finset.mem_filter.mp hC).2
    have hmom : ∑ v, externalMomentum C pOut pIn kIn v = 0 := by
      rw [QED.TwoLoop.Relabel.sum_externalMomentum hPI.1,hm,sub_self]
    have hs : (-1 : ℂ) ^ selectedPhotons C = -1 := (odd_selected hOdd).neg_one_pow
    simp only [f, fermionSign_revOne, contractionValue_revOne P Φ D C hPI.1.1 hPI.2.1
      g _ _ _ hmom, hs, neg_one_mul, mul_neg]
  have hsum : ∑ C ∈ S, f C = ∑ C ∈ S, -f C :=
    Finset.sum_nbij' revOne revOne (fun _ => hmem) (fun _ => hmem)
      (fun C _ => revOne_revOne C) (fun C _ => revOne_revOne C)
      (fun C hC => by rw [hf C hC, neg_neg])
  rw [Finset.sum_neg_distrib] at hsum
  change ∑ C ∈ S, f C = 0
  linear_combination hsum / 2

open scoped Classical in
/-- The selected 1PI contractions with at least one closed odd-photon cycle cancel. -/
theorem familyVertex_hasOddCycle_eq_zero (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (K : ℕ) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ HasOddCycle C) K p' p μ = 0 := by
  ext a b
  simp only [Graded.familyVertex, Matrix.of_apply, Matrix.zero_apply, Graded.selectedPart]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ => mul_eq_zero_of_right _ ?_)
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun g _ => ?_
  exact sum_furry_revOne P Φ D g (fun _ => p') (fun _ => p) (fun _ => p' - p)
    (by simp) (fun _ => a) (fun _ => b) (fun _ => μ)

end QED.CyclePilot

end
