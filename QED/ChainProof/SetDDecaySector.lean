/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDecayRayMargin
import all QED.ChainProof.SetDPhotonLimTree0
import all QED.ChainProof.SetDPhotonLimTree1
import all QED.ChainProof.SetDPhotonLimTree2
import all QED.ChainProof.SetDPhotonLimTree3
import all QED.ChainProof.SetDPhotonLimTree4
import all QED.ChainProof.SetDPhotonLimTree5
import all QED.ChainProof.SetDPhotonLimTree6
import all QED.ChainProof.SetDPhotonLimTree7

/-! # One closed line of maximal weight on each certified sector

Every sector of the certified trees has a closed line whose order is minimal among the three
closed lines on all of its generating rays, so the total closed weight is monomial there.
-/

public section

namespace QED.ChainProof.SetDDecay

open QED.ChainProof.SetDWard

/-- A soft leaf together with a common minimal closed line on its generating rays. -/
@[expose] def decayLeafCheck (o : Bool) (R : Fin 38 → SdSoftRay)
    (A : SdSectorRays 8) (d : SdSoftLeafData) : Bool :=
  sdSoftLeafCheck o R A d &&
    [(5 : Fin 8), 6, 7].any fun i => (List.finRange 8).all fun j =>
      (R (d.2.2.getD j.val 0)).w i == closedOrder (R (d.2.2.getD j.val 0)).w

/-- Recover the soft leaf and the closed line of minimal order. -/
theorem decayLeafCheck_sound (o : Bool) (R : Fin 38 → SdSoftRay)
    (A : SdSectorRays 8) (d : SdSoftLeafData) (h : decayLeafCheck o R A d = true) :
    sdSoftLeafCheck o R A d = true ∧ ∃ i : Fin 8, i ∈ [(5 : Fin 8), 6, 7] ∧ ∀ j : Fin 8,
      (R (d.2.2.getD j.val 0)).w i = closedOrder (R (d.2.2.getD j.val 0)).w := by
  simp only [decayLeafCheck, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨h₁, i, hi, hj⟩ := h
  exact ⟨h₁, i, hi, fun j => hj j (List.mem_finRange j)⟩

private theorem tree0_false : (sdSoftTree0 false).check
    (decayLeafCheck false (sdCertifiedSoftRay false)) (sdSoftInitialRays 0) = true := by
  decide +kernel

private theorem tree0_true : (sdSoftTree0 true).check
    (decayLeafCheck true (sdCertifiedSoftRay true)) (sdSoftInitialRays 0) = true := by
  decide +kernel

private theorem tree1_false : (sdSoftTree1 false).check
    (decayLeafCheck false (sdCertifiedSoftRay false)) (sdSoftInitialRays 1) = true := by
  decide +kernel

private theorem tree1_true : (sdSoftTree1 true).check
    (decayLeafCheck true (sdCertifiedSoftRay true)) (sdSoftInitialRays 1) = true := by
  decide +kernel

private theorem tree2_false : (sdSoftTree2 false).check
    (decayLeafCheck false (sdCertifiedSoftRay false)) (sdSoftInitialRays 2) = true := by
  decide +kernel

private theorem tree2_true : (sdSoftTree2 true).check
    (decayLeafCheck true (sdCertifiedSoftRay true)) (sdSoftInitialRays 2) = true := by
  decide +kernel

private theorem tree3_false : (sdSoftTree3 false).check
    (decayLeafCheck false (sdCertifiedSoftRay false)) (sdSoftInitialRays 3) = true := by
  decide +kernel

private theorem tree3_true : (sdSoftTree3 true).check
    (decayLeafCheck true (sdCertifiedSoftRay true)) (sdSoftInitialRays 3) = true := by
  decide +kernel

private theorem tree4_false : (sdSoftTree4 false).check
    (decayLeafCheck false (sdCertifiedSoftRay false)) (sdSoftInitialRays 4) = true := by
  decide +kernel

private theorem tree4_true : (sdSoftTree4 true).check
    (decayLeafCheck true (sdCertifiedSoftRay true)) (sdSoftInitialRays 4) = true := by
  decide +kernel

private theorem tree5_false : (sdSoftTree5 false).check
    (decayLeafCheck false (sdCertifiedSoftRay false)) (sdSoftInitialRays 5) = true := by
  decide +kernel

private theorem tree5_true : (sdSoftTree5 true).check
    (decayLeafCheck true (sdCertifiedSoftRay true)) (sdSoftInitialRays 5) = true := by
  decide +kernel

private theorem tree6_false : (sdSoftTree6 false).check
    (decayLeafCheck false (sdCertifiedSoftRay false)) (sdSoftInitialRays 6) = true := by
  decide +kernel

private theorem tree6_true : (sdSoftTree6 true).check
    (decayLeafCheck true (sdCertifiedSoftRay true)) (sdSoftInitialRays 6) = true := by
  decide +kernel

private theorem tree7_false : (sdSoftTree7 false).check
    (decayLeafCheck false (sdCertifiedSoftRay false)) (sdSoftInitialRays 7) = true := by
  decide +kernel

private theorem tree7_true : (sdSoftTree7 true).check
    (decayLeafCheck true (sdCertifiedSoftRay true)) (sdSoftInitialRays 7) = true := by
  decide +kernel

/-- The certified trees pass the check with the closed line on every simplex patch. -/
theorem decaySector_choose (o : Bool) (j : Fin 8) :
    ∃ tr : SdPhotonSector 8 SdSoftLeafData,
      tr.check (decayLeafCheck o (sdCertifiedSoftRay o)) (sdSoftInitialRays j) = true := by
  fin_cases j
  · exact ⟨sdSoftTree0 o, by cases o; exacts [tree0_false, tree0_true]⟩
  · exact ⟨sdSoftTree1 o, by cases o; exacts [tree1_false, tree1_true]⟩
  · exact ⟨sdSoftTree2 o, by cases o; exacts [tree2_false, tree2_true]⟩
  · exact ⟨sdSoftTree3 o, by cases o; exacts [tree3_false, tree3_true]⟩
  · exact ⟨sdSoftTree4 o, by cases o; exacts [tree4_false, tree4_true]⟩
  · exact ⟨sdSoftTree5 o, by cases o; exacts [tree5_false, tree5_true]⟩
  · exact ⟨sdSoftTree6 o, by cases o; exacts [tree6_false, tree6_true]⟩
  · exact ⟨sdSoftTree7 o, by cases o; exacts [tree7_false, tree7_true]⟩

end QED.ChainProof.SetDDecay

end
