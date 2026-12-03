/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativePhoton

/-!
# Fubini for the line-six logarithmic fiber

Absolute integrability of the projective logarithmic moment justifies taking
the line-six integration first.
-/

public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

private noncomputable def i6OuterProjectiveLog (w : Fin 5 → ℝ) : ℝ :=
  (i6U (w 0) 1 (w 2) (w 3) (w 4) (w 1) * i6F (w 0) 1 (w 2) (w 3) (w 4) (w 1))⁻¹ *
    (4 * log (i6U (w 0) 1 (w 2) (w 3) (w 4) (w 1)) -
      3 * log (i6F (w 0) 1 (w 2) (w 3) (w 4) (w 1)))

private abbrev i6Orth (k : ℕ) := {w : Fin k → ℝ | ∀ i, 0 < w i}

private theorem i6_orth_measurable (k : ℕ) : MeasurableSet (i6Orth k) := by
  simp only [i6Orth, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

private theorem i6_outer_fubini :
    IntegrableOn (fun p : (Fin 4 → ℝ) × ℝ =>
      i6OuterProjectiveLog (@Fin.insertNth 4 (fun _ => ℝ) 3 p.2 p.1))
      (i6Orth 4 ×ˢ Ioi (0 : ℝ)) (volume.prod volume) ∧
      (∫ w in i6Orth 5, i6OuterProjectiveLog w) =
        ∫ p in i6Orth 4 ×ˢ Ioi (0 : ℝ),
          i6OuterProjectiveLog (@Fin.insertNth 4 (fun _ => ℝ) 3 p.2 p.1) ∂(volume.prod volume) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) (3 : Fin 5)
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) (3 : Fin 5)).symm e
  have hw : e.symm ⁻¹' i6Orth 5 = Ioi (0 : ℝ) ×ˢ i6Orth 4 := by
    ext q
    change (∀ i, 0 < @Fin.insertNth 4 (fun _ => ℝ) 3 q.1 q.2 i) ↔
      0 < q.1 ∧ ∀ i, 0 < q.2 i
    rw [(3 : Fin 5).forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hi := (he.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr
    (show IntegrableOn i6OuterProjectiveLog (i6Orth 5) (volume : Measure (Fin 5 → ℝ)) by
      unfold i6OuterProjectiveLog i6Orth
      exact integrableOn_i6_log_projective)
  rw [hw] at hi
  change IntegrableOn (i6OuterProjectiveLog ∘ e.symm)
    (Ioi (0 : ℝ) ×ˢ i6Orth 4) (volume.prod volume) at hi
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  constructor
  · rw [IntegrableOn, ← Measure.prod_restrict]
    exact hi.swap
  · rw [← he.setIntegral_preimage_emb e.symm.measurableEmbedding, hw]
    rw [← setIntegral_prod_swap]
    rfl

private theorem i6_outerFubini_ae_eq :
    (fun w : Fin 4 → ℝ =>
      ∫ l in Ioi (0 : ℝ), i6OuterProjectiveLog (@Fin.insertNth 4 (fun _ => ℝ) 3 l w))
      =ᵐ[volume.restrict (i6Orth 4)] fun w => i6OuterLog (w 0) (w 2) (w 3) (w 1) := by
  apply ae_restrict_of_forall_mem (i6_orth_measurable 4)
  intro w hw
  change ∀ i, 0 < w i at hw
  simpa only [i6OuterProjectiveLog,
    show (0 : Fin 5) = (3 : Fin 5).succAbove (0 : Fin 4) from rfl,
    show (1 : Fin 5) = (3 : Fin 5).succAbove (1 : Fin 4) from rfl,
    show (2 : Fin 5) = (3 : Fin 5).succAbove (2 : Fin 4) from rfl,
    show (4 : Fin 5) = (3 : Fin 5).succAbove (3 : Fin 4) from rfl,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
      i6_integral_outer_log_eq (hw 0) (hw 2) (hw 3) (hw 1)

/-- The logarithmic kernel after the outer photon integration is absolutely integrable. -/
theorem integrableOn_i6_outer_log :
    IntegrableOn (fun w : Fin 4 → ℝ => i6OuterLog (w 0) (w 2) (w 3) (w 1))
      {w : Fin 4 → ℝ | ∀ i, 0 < w i} := by
  have h := i6_outer_fubini.1
  rw [IntegrableOn, ← Measure.prod_restrict] at h
  exact h.integral_prod_left.congr i6_outerFubini_ae_eq

/-- The derivative as a four-dimensional period, integrating line six first. -/
theorem deriv_setEI6F_zero_eq_outer :
    deriv setEI6F 0 = ((∫ w in {w : Fin 4 → ℝ | ∀ i, 0 < w i},
      i6OuterLog (w 0) (w 2) (w 3) (w 1) : ℝ) : ℂ) := by
  rw [deriv_setEI6F_zero_eq_projective]
  congr 1
  change (∫ w in i6Orth 5, i6OuterProjectiveLog w) = _
  rw [i6_outer_fubini.2, setIntegral_prod _ i6_outer_fubini.1]
  exact integral_congr_ae i6_outerFubini_ae_eq

end QED.ThreeLoopE
