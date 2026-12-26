/-
Portions adapted from QED/ChainProof/
SetCRegBndLadderFrame.lean,
SetCRegBndSelfRadial.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisBase
import all QED.ChainProof.SetCRegBndLadderFrame
import all QED.ChainProof.SetCRegBndSelfRadial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Ladder and self-energy pullbacks to radial coordinates
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.ChainProof.SetCUnitM QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitSCGraph QED.TwoLoop.UnitLLink
open QED.Integration.ChengWu QED.Integration.Feynman

theorem ladder_move (P : Params) (h : Ready T R) (ha : 0 < a) (hab : a ≤ b) (outer : Bool) :
    (∫ u, Frame.onSimplex (Frame.ladder outer (a^2) (b^2)) R u ∂Frame.Δ 3) =
      Cubic.lad R a b outer := by
  let F := fun Y A v =>
    ladderDressedTerm R outer (a ^ 2) ![A, Y, v, 1 - Y] -
      ladderDressedTerm R outer (b ^ 2) ![A, Y, v, 1 - Y]
  let G := Frame.ladder outer (a^2) (b^2) R
  have hs : ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ t : ℝ, 0 < t →
      G (t • w) = (t^4)⁻¹ • G w := by
    intro w hw t ht
    rw [smul_eq_mul]
    unfold G Frame.ladder
    rw [ladder_scale hw ht, ladder_scale hw ht,mul_sub]
  obtain ⟨_,hK⟩ := h.decay
  have hI := (integrableOn_simplex_chengWu_iff (1 : Fin 3) G hs).mp
    ((Frame.chartL P (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hab 2) outer).integrate hK)
  have hEq := integral_simplex_chengWu (1 : Fin 3) G hs
  change (∫ y in simplexSet 3, G (simplexPoint y)) = _
  rw [hEq, integral_chengWuSet_one hI]
  change (∫ Y in Ioo (0 : ℝ) 1, ∫ A in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), F Y A v) = _
  have hSplit := measurePreserving_splitOne.symm
  have hInt := (hSplit.integrableOn_comp_preimage splitOne.symm.measurableEmbedding).mpr hI
  rw [preimage_splitOne_symm] at hInt
  have hProd : Integrable (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    refine hInt.congr (ae_of_all _ fun p => ?_)
    rw [Function.comp_apply, splitOne_symm_apply]
    rfl
  refine integral_congr_ae ?_
  filter_upwards [hProd.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with Y hYI hY
  have hR := h.meas
  have hD := measurable_deriv R
  have hF : Measurable (Function.uncurry (F Y)) := by
    unfold Function.uncurry F ladderDressedTerm
    simp only [show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 0 = A from
        fun _ _ => rfl,
      show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 1 = Y from fun _ _ => rfl,
      show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 2 = v from fun _ _ => rfl,
      show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 3 = 1 - Y from fun _ _ => rfl]
    unfold gE gQ gU ga gS gc
    cases outer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  rw [(integral_subst_swap (mul_pos hY.1 (sub_pos.mpr hY.2)) hF hYI).2]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  calc
    _ = substT (fun A v => ladderDressedTerm R outer (a ^ 2) ![A, Y, v, 1 - Y])
          (Y * (1 - Y)) z x -
        substT (fun A v => ladderDressedTerm R outer (b ^ 2) ![A, Y, v, 1 - Y])
          (Y * (1 - Y)) z x := by simp only [substT, F, sub_mul]
    _ = _ := by rw [substT_ladderDressedTerm R outer (a ^ 2) hY hx hz,
      substT_ladderDressedTerm R outer (b ^ 2) hY hx hz]


theorem self_move (P : Params) (h : Ready T R) (ha : 0 < a) (hab : a ≤ b) (outer : Bool) :
    (∫ u, Frame.onSimplex (Frame.self outer (a^2) (b^2)) R u ∂Frame.Δ 3) =
      Cubic.self R a b outer := by
  let F := fun Y A v =>
    selfDressedTerm R outer (a ^ 2) ![A, Y, v, 1 - Y] -
      selfDressedTerm R outer (b ^ 2) ![A, Y, v, 1 - Y]
  let G := Frame.self outer (a^2) (b^2) R
  have hs : ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ t : ℝ, 0 < t →
      G (t • w) = (t^4)⁻¹ • G w := by
    intro w hw t ht
    rw [smul_eq_mul]
    unfold G Frame.self
    rw [self_scale hw ht, self_scale hw ht,mul_sub]
  obtain ⟨_,hK⟩ := h.decay
  have hI := (integrableOn_simplex_chengWu_iff (1 : Fin 3) G hs).mp
    ((Frame.chartS P (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hab 2) outer).integrate hK)
  have hEq := integral_simplex_chengWu (1 : Fin 3) G hs
  change (∫ y in simplexSet 3, G (simplexPoint y)) = _
  rw [hEq, integral_chengWuSet_one hI]
  change (∫ Y in Ioo (0 : ℝ) 1, ∫ A in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), F Y A v) = _
  have hSplit := measurePreserving_splitOne.symm
  have hInt := (hSplit.integrableOn_comp_preimage splitOne.symm.measurableEmbedding).mpr hI
  rw [preimage_splitOne_symm] at hInt
  have hProd : Integrable (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    refine hInt.congr (ae_of_all _ fun p => ?_)
    rw [Function.comp_apply, splitOne_symm_apply]
    rfl
  refine integral_congr_ae ?_
  filter_upwards [hProd.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with Y hYI hY
  have hR := h.meas
  have hD := measurable_deriv R
  have hF : Measurable (Function.uncurry (F Y)) := by
    unfold Function.uncurry F selfDressedTerm
    simp only [show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 0 = A from
        fun _ _ => rfl,
      show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 2 = v from fun _ _ => rfl,
      show ∀ A v : ℝ, (![A, Y, v, 1 - Y] : Fin 4 → ℝ) 3 = 1 - Y from fun _ _ => rfl]
    unfold selfE selfCoef1 selfCoef2 selfN1 selfN2 gE gU ga gS gc
    cases outer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  rw [(integral_subst_swap (mul_pos hY.1 (sub_pos.mpr hY.2)) hF hYI).2]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  calc
    _ = substT (fun A v => selfDressedTerm R outer (a ^ 2) ![A, Y, v, 1 - Y])
          (Y * (1 - Y)) z x -
        substT (fun A v => selfDressedTerm R outer (b ^ 2) ![A, Y, v, 1 - Y])
          (Y * (1 - Y)) z x := by simp only [substT, F, sub_mul]
    _ = _ := by rw [substT_selfDressedTerm R outer (a ^ 2) hY hx hz,
      substT_selfDressedTerm R outer (b ^ 2) hY hx hz]
end
end QED.ChainPilot.Centered
end
