/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fubini over blocks of variables

`integral_blocks`: if the variables of the orthant are divided into blocks by a bijection
`e : (Σ b, Fin (k b)) ≃ Fin n`, a product of integrable functions of the blocks is integrable, and
its integral is the product of the integrals.
-/

public section

open MeasureTheory Set QED.DimReg.DilVal

namespace QED.ThreeLoopE.Engine

theorem measurePreserving_curry {m : ℕ} (k : Fin m → ℕ) :
    MeasurePreserving (MeasurableEquiv.piCurry fun (b : Fin m) (_ : Fin (k b)) => ℝ)
      volume volume := by
  refine MeasurePreserving.symm (MeasurableEquiv.piCurry fun (b : Fin m) (_ : Fin (k b)) => ℝ).symm
    ⟨MeasurableEquiv.measurable _, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have : (MeasurableEquiv.piCurry fun (b : Fin m) (_ : Fin (k b)) => ℝ).symm ⁻¹' univ.pi s =
      univ.pi fun b => univ.pi fun j => s ⟨b, j⟩ := by
    ext x
    simp only [mem_preimage, mem_univ_pi, MeasurableEquiv.coe_piCurry_symm]
    exact ⟨fun h b j => h ⟨b, j⟩, fun h p => h p.1 p.2⟩
  rw [this, volume_pi_pi]
  simp only [volume_pi_pi]
  rw [Fintype.prod_sigma]

/-- **Fubini over blocks of variables.** -/
theorem integral_blocks {m n : ℕ} {k : Fin m → ℕ} (e : (Σ b, Fin (k b)) ≃ Fin n)
    {g : ∀ b, (Fin (k b) → ℝ) → ℝ} (hg : ∀ b, IntegrableOn (g b) (orth (Fin (k b)))) :
    IntegrableOn (fun y : Fin n → ℝ => ∏ b, g b fun j => y (e ⟨b, j⟩)) (orth (Fin n)) ∧
      ∫ y in orth (Fin n), ∏ b, g b (fun j => y (e ⟨b, j⟩)) =
        ∏ b, ∫ x in orth (Fin (k b)), g b x := by
  let Φ : (Fin n → ℝ) ≃ᵐ (∀ b, Fin (k b) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm.trans
      (MeasurableEquiv.piCurry fun (b : Fin m) (_ : Fin (k b)) => ℝ)
  have hΦ : MeasurePreserving Φ volume volume :=
    (measurePreserving_curry k).comp
      (MeasurePreserving.symm _ (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e))
  have e1 (y : Fin n → ℝ) (b : Fin m) : Φ y b = fun j => y (e ⟨b, j⟩) := rfl
  have hp : orth (Fin n) = Φ ⁻¹' univ.pi fun b => orth (Fin (k b)) := by
    ext y
    simp only [mem_preimage, mem_univ_pi, mem_orth, e1]
    exact ⟨fun h b j => h _, fun h i => by simpa using h (e.symm i).1 (e.symm i).2⟩
  have hr : (volume : Measure (∀ b, Fin (k b) → ℝ)).restrict (univ.pi fun b => orth (Fin (k b))) =
      Measure.pi fun b => volume.restrict (orth (Fin (k b))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hi : IntegrableOn (fun z : ∀ b, Fin (k b) → ℝ => ∏ b, g b (z b))
      (univ.pi fun b => orth (Fin (k b))) := by
    rw [IntegrableOn, hr]
    exact Integrable.fintype_prod_dep hg
  constructor
  · rw [hp]
    exact (hΦ.integrableOn_comp_preimage Φ.measurableEmbedding).2 hi
  · rw [hp]
    have := hΦ.setIntegral_preimage_emb Φ.measurableEmbedding
      (fun z : ∀ b, Fin (k b) → ℝ => ∏ b, g b (z b)) (univ.pi fun b => orth (Fin (k b)))
    refine this.trans ?_
    rw [hr, integral_fintype_prod_eq_prod]

end QED.ThreeLoopE.Engine
