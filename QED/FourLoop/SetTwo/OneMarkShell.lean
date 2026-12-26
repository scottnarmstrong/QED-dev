/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute convergence of the physical II(a) normalization integrals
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

theorem Envelope.value (h : Envelope R A) (m : ℝ) :
    IntervalIntegrable (valRow R m) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := valCost A) (by simp)
    (h.val_meas m).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact h.val_le m (Ioc_subset_Icc_self hx)

theorem Envelope.slope (h : Envelope R A) (m : ℝ) :
    IntervalIntegrable (slopeRow R m) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := slopeCost m A) (by simp)
    (h.slope_meas m).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact h.slope_le m (Ioc_subset_Icc_self hx)

theorem line_envelope (hp : Physical P) : ∃ A, Envelope (line P) A := by
  obtain ⟨f,h⟩ := exists_valid hp
  obtain ⟨B,hb⟩ := of_expansion hp.toRegulated h.1
  rw [h.line_eq hp.toRegulated]
  exact ⟨_,hb.envelope hp.toRegulated⟩

theorem shell_integrals (hp : Physical P) :
    (∀ a, 0 ≤ a → IntegrableOn (fun u => line P (a+u)) (Ioi 0)) ∧
    IntervalIntegrable (fun x => (1+x) * photonTail (line P) (shellArg P.m x)) volume 0 1 ∧
    IntervalIntegrable (fun x => 2*P.m^2*x*(1+x)*line P (shellArg P.m x) -
      (1-x)*photonTail (line P) (shellArg P.m x)) volume 0 1 := by
  obtain ⟨A,h⟩ := line_envelope hp
  exact ⟨fun _ => h.tail,h.value _,h.slope _⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
