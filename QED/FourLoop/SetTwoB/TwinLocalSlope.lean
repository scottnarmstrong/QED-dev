/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLocalMass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The on-shell slope and twice the charge counterterm
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Site
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainPilot.Centered (val massVal)
variable {U A B X : ℝ}

def slopeRow (a x : ℝ) :=
  2*x*(1+x)*inv a x + (1-x)*log (ladderInnerMass 1 a x)

def boundary (a x : ℝ) := x * (1-x) * log (ladderInnerMass 1 a x)

theorem derivative (h : 0 < ladderInnerMass 1 a x) :
    HasDerivAt (boundary a)
      (slopeRow a x + 2 * ladderCtBracket a x - x) x := by
  have hn := (hasDerivAt_id' x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))
  refine (hn.mul ((poly a x).log h.ne')).congr_deriv ?_
  simp only [slopeRow,inv,ladderCtBracket,Pi.mul_apply,Pi.sub_apply]
  field_simp
  unfold ladderInnerMass
  ring

theorem contLog (ha : 0 < a) : ContinuousOn (fun x => log (ladderInnerMass 1 a x))
    (Icc 0 1) :=
  (show Continuous (ladderInnerMass 1 a) by unfold ladderInnerMass; fun_prop).continuousOn.log
    fun _ hx => (ladderInnerMass_pos one_pos ha hx).ne'

theorem slopeInt (ha : 0 < a) : IntervalIntegrable (slopeRow a) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have he : ContinuousOn (inv a) (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by unfold ladderInnerMass; fun_prop)
      (fun _ hx => (ladderInnerMass_pos one_pos ha hx).ne')
  exact (ContinuousOn.mul (by fun_prop) he).add (ContinuousOn.mul (by fun_prop) (contLog ha))

theorem slopeValue (ha : 0 < a) :
    (∫ x in (0:ℝ)..1, slopeRow a x) =
      (∫ x in (0:ℝ)..1, x) - 2 * ∫ x in (0:ℝ)..1, ladderCtBracket a x := by
  have hc : ContinuousOn (boundary a) (Icc 0 1) :=
    ContinuousOn.mul (by fun_prop) (contLog ha)
  have hb := (intervalIntegrable_ladderCtBracket ha).const_mul (2:ℝ)
  have hi := (slopeInt ha).add hb
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun x hx => derivative (ladderInnerMass_pos one_pos ha (Ioo_subset_Icc_self hx)))
    (hi.sub intervalIntegral.intervalIntegrable_id)
  rw [intervalIntegral.integral_sub hi intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_add (slopeInt ha) hb,intervalIntegral.integral_const_mul] at h
  simp only [boundary,sub_self,zero_mul,mul_zero] at h
  exact eq_sub_of_add_eq (sub_eq_zero.mp h)
end
end QED.ChainPilot.Twin.Site
end
