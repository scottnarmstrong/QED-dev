/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.BalanceResolve
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute bounds on the value and slope for the dressed photon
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
open QED.ChainProof.SetCRegDisp QED.ChainProof.SetCK
open QED.ChainPilot.Same.Folded (supported)
open Donor (linearForm)
open scoped Real

def cap (P : Params) := photonK P.mγ P.Λ / P.m^2 * π

theorem tail_bound (hp : Physical P) (ht : 1 ≤ T) :
    0 ≤ photonTail (triple P T) 0 ∧ photonTail (triple P T) 0 ≤ cap P := by
  have h := zero_lt_one.trans_le ht
  exact ⟨Cubic.tail3_nonneg hp.hγ hp.hΛ h hp.hm le_rfl,
    (Cubic.tail3_le hp.hγ hp.hΛ h hp.hm le_rfl).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (photonK_nonneg _ _)
        (sq_pos_of_pos hp.hm) (le_mul_of_one_le_left (sq_nonneg _) ht)) Real.pi_pos.le)⟩

theorem bound (hp : Physical P) (ht : 1 ≤ T) :
    ‖derivative P (triple P T)‖ ≤ 8 ∧
      ‖seShellVal (triple P T) P.m‖ ≤ 8 + (3/2)*cap P := by
  have hl : 8 / Real.sqrt T ≤ 8 :=
    div_le_self (by norm_num) (Real.one_le_sqrt.mpr ht)
  have ha := (Cubic.norm_seShellSlope_add_tail_le hp.hm hp.hγ hp.hL.le ht).trans hl
  have hb := (Cubic.norm_seShellVal_sub_tail_le hp.hm hp.hγ hp.hL.le
    (zero_lt_one.trans_le ht)).trans hl
  refine ⟨by simpa only [derivative,triple,div_eq_inv_mul,mul_one] using ha,?_⟩
  obtain ⟨hh,hu⟩ := tail_bound hp ht
  have hw : ‖(3/2:ℝ)*photonTail (triple P T) 0‖ ≤ (3/2)*cap P := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  have hz := add_le_add hb hw
  exact (norm_le_norm_sub_add _ _).trans hz

def slope (P : Params) (T : ℝ) := derivative P (triple P T)
def shift (P : Params) (T : ℝ) := seShellVal (triple P T) P.m
def band (P : Params) (f : ℝ → ℝ) (v : ℝ × ℝ) := Photon.adjusted P v * f (mass v.1)

theorem measurable (P : Params) : Measurable (slope P) ∧ Measurable (shift P) :=
  ⟨(Cubic.measurable_seShellSlope P.m P.mγ P.Λ).add
    (((Cubic.measurable_tail3 P.m P.mγ P.Λ).comp (measurable_id.prodMk measurable_const)).div_const 2),
    Cubic.measurable_seShellVal P.m P.mγ P.Λ⟩

theorem integrable (hp : Physical P) :
    Integrable (band P (slope P)) square ∧ Integrable (band P (shift P)) square := by
  have hr {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ T, 1 ≤ T → ‖f T‖ ≤ B) :
      Integrable (band P f) square := by
    have hm : Measurable (fun v : ℝ × ℝ => mass v.1) := by unfold mass; fun_prop
    have hi := Photon.adjusted_int hp.toRegulated
    refine (hi.norm.mul_const B).mono' (hi.aestronglyMeasurable.mul
      (hf.comp hm).aestronglyMeasurable) ?_
    filter_upwards [QFT.Corner.both] with v hv
    rw [band,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ ((by norm_num : (1:ℝ) ≤ 4).trans
      (Same.Folded.supported hv.1))) (norm_nonneg _)
  exact ⟨hr (measurable P).1 (fun _ h => (bound hp h).1),
    hr (measurable P).2 (fun _ h => (bound hp h).2)⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
end
