/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.FurryRevAmplitude
public import QED.TotalProof.FurryRevData
public import QED.Frozen.Graded.FamilyVertex
import QED.ChainProof.GradedMirrorConj
import QED.TwoLoop.LimitMirror

/-!
# Furry cancellation in the graded family vertex

The amplitude identity survives the unimodular change of routing, so the closed-cycle
reversal reindexes the selected 1PI sum and negates every odd term. This gives
cancellation at every order and regulator value in the graded model.
-/

public section

open Complex Matrix QED.WickModel QED.TwoLoop.Routing
open QED.ChainProof.GradedMirror (contractionValue_eq_of_loopCount)

namespace QED.TotalProof

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}
variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F)

open scoped Classical in
private theorem regulatedAmplitude_revLoops (C : Contraction 1 1 κ) (g : Graded.Grading κ)
    (pOut pIn kIn : Fin 1 → Fin 4 → ℝ) (k' : Line (revLoops C) → Fin 4 → ℝ)
    (hk : IsConserved C pOut pIn kIn ((corrRevLoops C).pull k'))
    (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.regulatedAmplitude P Φ D (revLoops C) g pIn kIn k' αOut βIn μ =
      (-1) ^ loopPhotonCount C *
        Graded.regulatedAmplitude P Φ D C g pIn kIn ((corrRevLoops C).pull k') αOut βIn μ := by
  unfold Graded.regulatedAmplitude
  rw [Finset.mul_sum]
  have hfil : (Finset.univ : Finset (Graded.Flavoring F κ)).filter
      (Graded.Preserves Φ (revLoops C)) =
      (Finset.univ : Finset (Graded.Flavoring F κ)).filter (Graded.Preserves Φ C) :=
    Finset.filter_congr fun φ _ => preserves_revLoops_iff Φ C φ
  rw [hfil]
  refine Finset.sum_congr rfl fun φ hφ => ?_
  rw [loopWeight_revLoops, contractionAmplitude_revLoops P Φ D C φ
    (Finset.mem_filter.mp hφ).2 g pOut pIn kIn k' hk]
  ring

/-- At conserved external momenta, closed-cycle reversal changes the value by the
parity sign of the photon fields on those cycles. -/
theorem contractionValue_revLoops (C : Contraction 1 1 κ)
    (_hatt : ∀ i j : Fin 1, C.1.1 (.inl i) ≠ .inl j) (hV : VerticesConnected C)
    (g : Graded.Grading κ) (pOut pIn kIn : Fin 1 → Fin 4 → ℝ)
    (hsum : ∑ v, externalMomentum C pOut pIn kIn v = 0)
    (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.contractionValue P Φ D (revLoops C) g pOut pIn kIn αOut βIn μ =
      (-1) ^ loopPhotonCount C * Graded.contractionValue P Φ D C g pOut pIn kIn αOut βIn μ := by
  have hL := loopCount_revLoops C
  obtain ⟨M, hM, a, hroute⟩ :=
    QED.TwoLoop.LimitMirror.exists_routing_change_of_ext (corrRevLoops C) hV
      (verticesConnected_revLoops hV) (externalMomentum_revLoops C pOut pIn kIn) hsum rfl hL
  rw [contractionValue_eq_of_loopCount P Φ D hL, contractionValue_eq_of_loopCount P Φ D rfl]
  let L := loopCount C
  let c : ℂ := (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹
  let integrand (ℓ : Fin L → Fin 4 → ℝ) :=
    c * Graded.regulatedAmplitude P Φ D C g pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ)
      αOut βIn μ
  have he : (fun ℓ : Fin L → Fin 4 → ℝ =>
      c * Graded.regulatedAmplitude P Φ D (revLoops C) g pIn kIn
        (lineMomentum₂ (revLoops C) pOut pIn kIn ℓ) αOut βIn μ) =
      fun ℓ => (-1) ^ loopPhotonCount C * integrand ((fun s => ∑ r, M s r • ℓ r) + a) := by
    funext ℓ
    have hk : IsConserved C pOut pIn kIn
        ((corrRevLoops C).pull (lineMomentum₂ (revLoops C) pOut pIn kIn ℓ)) := by
      rw [hroute ℓ]
      exact isConserved_lineMomentum₂ hV hsum _
    rw [regulatedAmplitude_revLoops P Φ D C g pOut pIn kIn _ hk, hroute ℓ]
    exact mul_left_comm _ _ _
  change QED.TwoLoop.jointEnergyFirstIntegral L _ =
    (-1) ^ loopPhotonCount C * QED.TwoLoop.jointEnergyFirstIntegral L integrand
  rw [he, QED.ChainProof.Inv.jointEnergyFirstIntegral_const_mul]
  exact congrArg _
    (QED.TwoLoop.JointIntegralInvariance.jointEnergyFirstIntegral_comp_matrix_add _
      integrand M hM a)

open scoped Classical in
private theorem sum_furry_revLoops (g : Graded.Grading κ) (p' p : Fin 4 → ℝ)
    (αOut βIn μ : Fin 1 → Fin 4) :
    ∑ C ∈ Finset.univ.filter (fun C : Contraction 1 1 κ => IsOnePI C ∧ IsFurry C),
      ((fermionSign C : ℤ) : ℂ) *
        Graded.contractionValue P Φ D C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
          αOut βIn μ = 0 := by
  let S := Finset.univ.filter (fun C : Contraction 1 1 κ => IsOnePI C ∧ IsFurry C)
  let f (C : Contraction 1 1 κ) := ((fermionSign C : ℤ) : ℂ) *
    Graded.contractionValue P Φ D C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
      αOut βIn μ
  have hmem {C : Contraction 1 1 κ} (hC : C ∈ S) : revLoops C ∈ S := by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      isOnePI_revLoops_iff, isFurry_revLoops_iff] using hC
  have hf (C : Contraction 1 1 κ) (hC : C ∈ S) : f (revLoops C) = -f C := by
    obtain ⟨hPI, hOdd⟩ := (Finset.mem_filter.mp hC).2
    have hmom : ∑ v, externalMomentum C (fun _ => p') (fun _ => p) (fun _ => p' - p) v = 0 := by
      rw [QED.TwoLoop.Relabel.sum_externalMomentum hPI.1]
      simp
    have hs : (-1 : ℂ) ^ loopPhotonCount C = -1 := hOdd.neg_one_pow
    simp only [f, fermionSign_revLoops, contractionValue_revLoops P Φ D C hPI.1.1 hPI.2.1
      g _ _ _ hmom, hs, neg_one_mul, mul_neg]
  have hsum : ∑ C ∈ S, f C = ∑ C ∈ S, -f C :=
    Finset.sum_nbij' revLoops revLoops (fun _ => hmem) (fun _ => hmem)
      (fun C _ => revLoops_revLoops C) (fun C _ => revLoops_revLoops C)
      (fun C hC => by rw [hf C hC, neg_neg])
  rw [Finset.sum_neg_distrib] at hsum
  change ∑ C ∈ S, f C = 0
  linear_combination hsum / 2

open scoped Classical in
/-- The selected 1PI contractions with an odd number of closed-loop photon fields cancel. -/
theorem familyVertex_isFurry_eq_zero (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (K : ℕ) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ IsFurry C) K p' p μ = 0 := by
  ext a b
  simp only [Graded.familyVertex, Matrix.of_apply, Matrix.zero_apply, Graded.selectedPart]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ => mul_eq_zero_of_right _ ?_)
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun g _ => ?_
  exact sum_furry_revLoops P Φ D g p' p (fun _ => a) (fun _ => b) (fun _ => μ)

end QED.TotalProof

end
