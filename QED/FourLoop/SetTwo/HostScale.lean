/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Real scalar multiplication and locality for the complete host
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Dispersion.Continuation (exists_expansion)
open QED.ChainProof.SetANestedAt QED.ChainProof.SetAPauli
open QED.GradedProof.RPi4 QED.ChainProof.SetCRegDisp
open scoped Real
open QED.TwoLoop.UnitVPLink
open Set
variable {a b x : ℝ}
variable {R S : ℝ → ℝ} {A H : ℝ}

variable {g : ℂ → ℂ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}

theorem scale_tail (c : ℝ) (R : ℝ → ℝ) (a : ℝ) :
    photonTail (c • R) a = c * photonTail R a := by
  simp only [photonTail,Pi.smul_apply,smul_eq_mul,integral_const_mul]

theorem scale_value (c : ℝ) (R : ℝ → ℝ) (m : ℝ) :
    seShellVal (c • R) m = c * seShellVal R m := by
  simp only [seShellVal,scale_tail,mul_left_comm _ c,intervalIntegral.integral_const_mul]

theorem scale_slope (c : ℝ) (R : ℝ → ℝ) (m : ℝ) :
    seShellSlope (c • R) m = c * seShellSlope R m := by
  unfold seShellSlope
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [scale_tail,Pi.smul_apply,smul_eq_mul]
  ring

theorem scale_sites (c : ℝ) (R : ℝ → ℝ) (P : Params) :
    Balance.sites P (c • R) = c * Balance.sites P R := by
  simp only [Balance.sites,Balance.derivative,scale_tail,scale_value,scale_slope,Donor.linearForm]
  ring

theorem scale (hp : Regulated P) (D : Ct) (hf : Acts P f) (c : ℝ) :
    hostValue P D (fun z => c * f z) = c * hostValue P D f := by
  have re_mul (z : ℂ) : ((c:ℂ) * z).re = c * z.re := by simp [Complex.mul_re]
  have hr : radial P (fun z => c * f z) = c • radial P f := by
    funext x
    simp only [radial,re_mul,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [hostValue,hr,scale_sites,response_scale hp D hf,Soft.reading,
    mul_div_assoc,re_mul]
  ring

end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
