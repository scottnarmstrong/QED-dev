/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeLinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform ratios all the way to the light photon mass
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host.Probe
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical

variable {n r s L : ℕ} {C : Plate n r s}
variable {f g : ℂ → ℂ}

open QED.ChainPilot.KS (Physical)
open Photon.Distinct (id₀ id₁)
variable {b : ℝ}

open QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open Single.Resolvent (floorMass)
variable {d : ℝ}

open Ports.Uniform (Cover)
variable {G H : CVec → ℂ} {c : ℝ}

open Photon (small scale)
variable {a y : ℝ}

abbrev big := Photon.large

theorem positive (hp : Regulated P) : 0 < small P := (Photon.fixed hp).1.pos hp

theorem rising (hp : Physical P) : small P < big P :=
  pow_lt_pow_left₀ (div_lt_div_of_pos_right hp.hL hp.hm)
    (div_nonneg hp.hγ.le hp.hm.le) (by decide : 2 ≠ 0)

theorem transfer (hp : Regulated P) (ha : small P ≤ a) (x : Vec) :
    scale P (shifted P x) + (a:ℂ) ≠ 0 ∧ ‖Photon.pole (scale P (shifted P x)) a‖ ≤ 7 := by
  have hx : Photon.admits P a := (Photon.fixed hp).1.trans
    (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  exact Photon.no_pole (hx.pos hp) (Photon.clearance hp hx x)

theorem continuous_scale (P : Params) : Continuous (fun x => scale P (shifted P x)) :=
  (differentiable_dotC.continuous.comp (Tube.turn_cont _)).div_const _

def fraction (P : Params) (a c : ℝ) (k : CVec) :=
  (scale P k + c) / (scale P k + a)

def price (P : Params) (c : ℝ) := 7 + |c| * (8 / small P)

theorem upper (hp : Regulated P) (ha : small P ≤ a) (x : Vec) :
    ‖(scale P (shifted P x) + (a:ℂ))⁻¹‖ ≤ 8 / small P := by
  obtain ⟨he,ht⟩ := transfer hp ha x
  let q := scale P (shifted P x)
  have h : (a:ℂ) * (q + a)⁻¹ = 1 - Photon.pole q a := by
    rw [Photon.pole,sub_div' he,one_mul,add_sub_cancel_left,div_eq_mul_inv]
  have hh := (norm_sub_le (1:ℂ) (Photon.pole q a)).trans
    (add_le_add (le_refl _) ht)
  rw [← h,norm_one,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ((positive hp).trans_le ha)] at hh
  rw [le_div_iff₀ (positive hp),mul_comm]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hh.trans (by norm_num))

theorem fraction_bound (hp : Regulated P) (ha : small P ≤ a) (c : ℝ) :
    Bounded P (price P c) (fraction P a c) := by
  have h := continuous_scale P
  refine ⟨(h.add continuous_const).div (h.add continuous_const) (fun x => (transfer hp ha x).1),
    fun x => ?_⟩
  rw [fraction,price,add_div]
  refine (norm_add_le _ _).trans (add_le_add (transfer hp ha x).2 ?_)
  rw [div_eq_mul_inv,norm_mul,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (upper hp ha x) (abs_nonneg _)
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
