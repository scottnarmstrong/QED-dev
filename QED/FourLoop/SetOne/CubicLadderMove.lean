/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderFrame.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicHostSites
import all QED.ChainProof.SetCRegBndLadderFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ladder placements as divided differences
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.ChainProof.SetCUnitM
open QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.TwoLoop.UnitSCReduce (selfN1 selfN2)
open QED.TwoLoop.UnitLLink
open QED.Integration.ChengWu

theorem ladder_pullback (P : Params) (he : P.e ≠ 0)
    (hm : 0 < P.m) (outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if outer then 0 else 1
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    Sample.extra (a^2) (b^2) T (Sample.single P i p q) =
      ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
        ladderDressedRadial R outer (a ^ 2) Y x z -
          ladderDressedRadial R outer (b ^ 2) Y x z := by
  intro i a b R
  let F := fun Y A v =>
    ladderDressedTerm R outer (a ^ 2) ![A, Y, v, 1 - Y] -
      ladderDressedTerm R outer (b ^ 2) ![A, Y, v, 1 - Y]
  let H := fun r : ℝ → ℝ => fun w : Fin 3 → ℝ =>
    ladderDressedTerm r outer (a ^ 2) (Fin.snoc w (1-w 1)) -
      ladderDressedTerm r outer (b ^ 2) (Fin.snoc w (1-w 1))
  have hs : ∀ᵐ w ∂volume.restrict (chengWuSet (1 : Fin 3)), Sample.Pair fun r => H r w := by
    filter_upwards [ae_restrict_mem (measurableSet_chengWuSet (1 : Fin 3))] with w hw
    have ha : 0 < a := div_pos hp hm
    have hb : 0 < b := div_pos (hp.trans hpq) hm
    exact (ladder_site (frame_pos hw) (sq_pos_of_pos ha) outer).diff
      (ladder_site (frame_pos hw) (sq_pos_of_pos hb) outer)
  obtain ⟨hI,hEq⟩ := Sample.vertex P i hm hp hpq hT hpT hqT (F := H) hs
    (fun _ ht h₁ h₂ => uBDT_ladder_eq_integral_ladderDressedFrame P he hm outer hp hpq
      ht h₁ h₂)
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
  have hR : Measurable R := (measurable_line3 1 a b).comp
    (measurable_const.prodMk measurable_id)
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

end
end QED.ChainPilot.Cubic
end
