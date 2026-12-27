/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.TwoLoop.JointEnergyFirstIntegral
public import QED.Frozen.TwoLoop.JointEnergyFirstIntegrable
public import QED.Frozen.OneLoop.EnergyFirstIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FunProp

/-!
# One loop momentum integrated before the others

An energy-first integral over `L + 1` loop momenta does the energies of all loops first. The theorem
`integrate_last` says when the last loop momentum, energy and spatial part, can be integrated before
the energies of the other loops. Besides the integrability of the whole integrand it needs one
condition (`hs`): at fixed spatial momenta of the first `L` loops, the integral over the last energy
is integrable in the other energies and the last spatial momentum together.
-/

@[expose] public section

open MeasureTheory QED.TwoLoop QED.OneLoop

namespace QED.FourLoop.Ring

variable {L : ℕ}

private noncomputable def cut (X : Type) [MeasureSpace X] :
    (Fin (L + 1) → X) ≃ᵐ X × (Fin L → X) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last L)

private theorem cut_symm (X : Type) [MeasureSpace X] (a : X) (f : Fin L → X) :
    (cut X).symm (a, f) = Fin.snoc f a := by
  change (Fin.insertNth (α := fun _ => X) (Fin.last L) a f : Fin (L + 1) → X) = _
  exact Fin.insertNth_last' a f

private theorem cut_preserves (X : Type) [MeasureSpace X] [SigmaFinite (volume : Measure X)] :
    MeasurePreserving (cut (L := L) X).symm volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (L + 1) => X) (Fin.last L)).symm

/-- The loop momenta with the energies `t` and the spatial parts `v`. -/
abbrev joined (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) : Fin L → Fin 4 → ℝ :=
  fun i => Fin.cons (t i) (v i)

theorem joined_snoc (t : Fin L → ℝ) (s : ℝ) (v : Fin L → Fin 3 → ℝ) (w : Fin 3 → ℝ) :
    joined (Fin.snoc t s : Fin (L + 1) → ℝ) (Fin.snoc v w : Fin (L + 1) → Fin 3 → ℝ) =
      Fin.snoc (joined t v) (Fin.cons s w : Fin 4 → ℝ) := by
  funext i
  cases i using Fin.lastCases <;> simp only [joined, Fin.snoc_last, Fin.snoc_castSucc]

variable {F : (Fin (L + 1) → Fin 4 → ℝ) → ℂ}

/-- **The last loop momentum can be integrated first.** -/
theorem integrate_last (hF : jointEnergyFirstIntegrable (L + 1) F)
    (hs : ∀ v : Fin L → Fin 3 → ℝ, Integrable fun x : (Fin L → ℝ) × (Fin 3 → ℝ) =>
      ∫ s : ℝ, F (Fin.snoc (joined x.1 v) (Fin.cons s x.2 : Fin 4 → ℝ))) :
    jointEnergyFirstIntegrable L (fun k => energyFirstIntegral fun q => F (Fin.snoc k q)) ∧
      jointEnergyFirstIntegral (L + 1) F =
        jointEnergyFirstIntegral L fun k => energyFirstIntegral fun q => F (Fin.snoc k q) := by
  obtain ⟨h₁, h₂⟩ := hF
  -- the energies
  have e₁ (v : Fin L → Fin 3 → ℝ) (w : Fin 3 → ℝ) :
      ∫ t : Fin (L + 1) → ℝ, F (joined t (Fin.snoc v w : Fin (L + 1) → Fin 3 → ℝ)) =
        ∫ t : Fin L → ℝ, ∫ s : ℝ, F (Fin.snoc (joined t v) (Fin.cons s w : Fin 4 → ℝ)) := by
    have hp := cut_preserves (L := L) ℝ
    have hi : Integrable fun x : ℝ × (Fin L → ℝ) =>
        F (Fin.snoc (joined x.2 v) (Fin.cons x.1 w : Fin 4 → ℝ)) := by
      refine ((hp.integrable_comp_emb (cut ℝ).symm.measurableEmbedding).mpr
        (h₁ (Fin.snoc v w))).congr (ae_of_all _ fun x => ?_)
      change F (joined ((cut ℝ).symm (x.1, x.2)) _) = _
      rw [cut_symm, joined_snoc]
    rw [← hp.integral_comp (cut ℝ).symm.measurableEmbedding]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      (integral_prod_symm _ hi)
    change F (joined ((cut ℝ).symm (x.1, x.2)) _) = _
    rw [cut_symm, joined_snoc]
  -- the spatial momenta
  have hq := cut_preserves (L := L) (Fin 3 → ℝ)
  have hj : Integrable fun x : (Fin 3 → ℝ) × (Fin L → Fin 3 → ℝ) =>
      ∫ t : Fin L → ℝ, ∫ s : ℝ, F (Fin.snoc (joined t x.2) (Fin.cons s x.1 : Fin 4 → ℝ)) := by
    refine ((hq.integrable_comp_emb (cut (Fin 3 → ℝ)).symm.measurableEmbedding).mpr h₂).congr
      (ae_of_all _ fun x => ?_)
    change ∫ t, F (joined t ((cut (Fin 3 → ℝ)).symm (x.1, x.2))) = _
    rw [cut_symm, e₁]
  have e₂ (v : Fin L → Fin 3 → ℝ) :
      ∫ w : Fin 3 → ℝ, ∫ t : Fin L → ℝ, ∫ s : ℝ,
          F (Fin.snoc (joined t v) (Fin.cons s w : Fin 4 → ℝ)) =
        ∫ t : Fin L → ℝ, ∫ w : Fin 3 → ℝ, ∫ s : ℝ,
          F (Fin.snoc (joined t v) (Fin.cons s w : Fin 4 → ℝ)) :=
    (integral_integral_swap (hs v)).symm
  refine ⟨⟨fun v => (hs v).integral_prod_left, ?_⟩, ?_⟩
  · exact hj.integral_prod_right.congr (ae_of_all _ e₂)
  · change ∫ v, ∫ t, F (joined t v) = _
    rw [← hq.integral_comp (cut (Fin 3 → ℝ)).symm.measurableEmbedding]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      ((integral_prod_symm _ hj).trans (integral_congr_ae (ae_of_all _ e₂)))
    change ∫ t, F (joined t ((cut (Fin 3 → ℝ)).symm (x.1, x.2))) = _
    rw [cut_symm, e₁]

end QED.FourLoop.Ring

end
