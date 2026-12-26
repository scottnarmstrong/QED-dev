/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkTail
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Explicit common bounds on the shell-value and shell-slope integrands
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

def valRow (R : ℝ → ℝ) (m x : ℝ) := (1+x)*photonTail R (shellArg m x)
def slopeRow (R : ℝ → ℝ) (m x : ℝ) :=
  2*m^2*x*(1+x)*R (shellArg m x) - (1-x)*photonTail R (shellArg m x)

def valCost (A : ℝ) := 2*(A*π)
def slopeCost (m A : ℝ) := 4*m^2*A + A*π

theorem Envelope.val_meas (h : Envelope R A) (m : ℝ) : Measurable (valRow R m) :=
  (measurable_const.add measurable_id).mul (h.measurable_tail.comp (measurable_shellArg m))

theorem Envelope.slope_meas (h : Envelope R A) (m : ℝ) : Measurable (slopeRow R m) :=
  (((measurable_const.mul measurable_id).mul (measurable_const.add measurable_id)).mul
    (h.measurable.comp (measurable_shellArg m))).sub
    ((measurable_const.sub measurable_id).mul (h.measurable_tail.comp (measurable_shellArg m)))

theorem Envelope.val_le (h : Envelope R A) (m : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖valRow R m x‖ ≤ valCost A := by
  rw [valRow,norm_mul,Real.norm_of_nonneg (add_nonneg zero_le_one hx.1)]
  exact mul_le_mul (by linarith [hx.2]) (h.cost (shellArg_nonneg _ hx)) (norm_nonneg _) (by norm_num)

theorem Envelope.slope_le (h : Envelope R A) (m : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖slopeRow R m x‖ ≤ slopeCost m A := by
  have ha := shellArg_nonneg m hx
  have hx0 := hx.1
  have hx1 := hx.2
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*m^2*x*(1+x))]
    refine mul_le_mul ?_ (h.bound ha) (norm_nonneg _) (by positivity)
    have hs : x*(1+x) ≤ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg m)]
  · rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr hx1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (h.cost ha)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
