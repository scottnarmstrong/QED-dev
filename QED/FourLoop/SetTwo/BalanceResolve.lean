/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.BalanceSites
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Partial fractions move the full shell value including the longitudinal tail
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

abbrev act (P : Params) := Cubic.Sample.extra (Photon.small P) (Photon.large P)

theorem move (hp : Physical P) (ht : Regular P T) :
    act P T (fun t => sites P (single P t)) = sites P (triple P T) := by
  have h := ht.spectral.pos hp.toRegulated
  obtain ⟨hv,hs⟩ := Cubic.shares_move hp.hm hp.hγ hp.hL h ht.lo ht.hi
  have hz := Cubic.tail_move hp.hm hp.hγ hp.hL h ht.lo ht.hi (le_refl 0)
  unfold sites linearForm derivative single triple
  rw [←hv,←hs,←hz]
  simp only [act,Cubic.Sample.extra,Photon.small,Photon.large]
  ring

theorem real_part (hp : Regulated P) (T : ℝ) :
    (extra P T (Local.shell P)).re =
      P.e^2/(4*π^2)*size P * act P T (fun t => sites P (single P t)) := by
  simp only [extra,assemble hp,←ofReal_sub,←ofReal_mul,ofReal_re,act,Cubic.Sample.extra]
  ring

theorem shell_eval (hp : Physical P) (ht : Regular P (mass v.1)) :
    shell P v = Photon.adjusted P v * (sites P (triple P (mass v.1)) / 2) := by
  have he := hp.he
  have hπ := Real.pi_ne_zero
  rw [shell,real_part hp.toRegulated,move hp ht,size]
  field_simp
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
end
