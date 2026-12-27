/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLocalBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The mass insertion primitive for a single ordinary photon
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

theorem poly (a x : ℝ) : HasDerivAt (ladderInnerMass 1 a) (2*x-a^2) x := by
  unfold ladderInnerMass
  refine (((hasDerivAt_pow 2 x).mul_const ((1:ℝ)^2)).add
    (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).mul_const (a^2))).congr_deriv ?_
  simp
  ring

def W (a x : ℝ) := x * a^2 * (1-x)^2 / ladderInnerMass 1 a x ^ 2
def primitive (a x : ℝ) := x^2 * (1-x)^2 / (2 * ladderInnerMass 1 a x)

theorem massD (a x : ℝ) (h : 0 < ladderInnerMass 1 a x) :
    HasDerivAt (primitive a) (W a x - vmIntegrand a x) x := by
  have hn := (hasDerivAt_pow 2 x).mul (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow 2)
  refine (hn.div ((poly a x).const_mul 2) (by positivity)).congr_deriv ?_
  simp only [W,vmIntegrand,Nat.cast_ofNat,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,id_eq]
  field_simp
  unfold ladderInnerMass
  ring

theorem wInt (ha : 0 < a) : IntervalIntegrable (W a) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  refine ContinuousOn.div (by fun_prop) (by unfold ladderInnerMass; fun_prop) fun x hx => ?_
  exact (sq_pos_of_pos (ladderInnerMass_pos one_pos ha hx)).ne'

theorem wValue (ha : 0 < a) :
    (∫ x in (0:ℝ)..1, W a x) = selfVm a := by
  have hc : ContinuousOn (primitive a) (Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by unfold ladderInnerMass; fun_prop) fun x hx => ?_
    have := ladderInnerMass_pos one_pos ha hx
    positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun x hx => massD _ x (ladderInnerMass_pos one_pos ha (Ioo_subset_Icc_self hx)))
    ((wInt ha).sub (intervalIntegrable_vmIntegrand ha))
  rw [intervalIntegral.integral_sub (wInt ha) (intervalIntegrable_vmIntegrand ha)] at h
  simpa [primitive,sub_eq_zero,selfVm] using h
end
end QED.ChainPilot.Twin.Site
end
