/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.BalanceBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Isolate precisely the shell term remaining at fixed regulators
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.OrderNine QED.OrderNine.Campaign QED.OrderNine.Campaign.Soft
open QED.ChainPilot.KS (Physical)
open QFT.Corner (square J)
open QED.ChainPilot.Same.Folded (mass)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
noncomputable section
variable {P X : Params} {D : Ct} {T : ℝ} {v : ℝ × ℝ}

def missing (P : Params) := ∫ v, shell P v ∂square

theorem balance (hp : Physical P) (hd : lower P D)
    (hi : Integrable (Cubic.superposition P P) square) :
    Integrable (shell P) square ∧ rawIIc P + missing P = Cubic.prediction P P := by
  have he : Cubic.superposition P P =ᵐ[square]
      fun v => reading P (Uniform.response P v) + shell P v := by
    filter_upwards [Uniform.regular hp.toRegulated] with v h
    exact split hp (h.spectral.pos hp.toRegulated)
  obtain ⟨hr,hr'⟩ := normalized hp hd
  have hs : Integrable (shell P) square := by
    refine (hi.sub hr).congr ?_
    filter_upwards [he] with v h
    simp only [Pi.sub_apply,h,add_sub_cancel_left]
  refine ⟨hs,?_⟩
  rw [hr',missing,←integral_add hr hs]
  exact integral_congr_ae he.symm

theorem reference (he : P.e ≠ 0) (hm : 0 < P.m) :
    Cutoffs P fun X => Physical X ∧ Cubic.superposition X X = Cubic.superposition P X := by
  refine ⟨P.m,?_⟩
  intro M N c d hM hN _ _ hc hd
  refine ⟨2*P.m,by positivity,2*P.m,?_⟩
  intro m L hg hL ht hu
  exact ⟨⟨⟨he,hm,hg,hL,hM,hN,hc,hd⟩,ht.trans hu,ht⟩,rfl⟩

theorem relation_at (he : P.e ≠ 0) (hm : 0 < P.m) :
    Cutoffs P fun X => Physical X ∧ Integrable (shell X) square ∧
      rawIIc X + missing X = Cubic.prediction P X := by
  apply Cutoffs.zip (reference he hm) (Cubic.predicted he hm zero_lt_one)
  intro X _ _ hx h
  have hi : Integrable (Cubic.superposition X X) square := hx.2.symm ▸ h.1
  obtain ⟨_,hd⟩ := hx.1.lower_exists
  obtain ⟨hs,hs'⟩ := balance hx.1 hd hi
  rw [Cubic.prediction,hx.2] at hs'
  exact ⟨hx.1,hs,hs'⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
end
