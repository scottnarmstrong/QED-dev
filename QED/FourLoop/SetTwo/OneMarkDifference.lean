/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkFixed
public import QED.FourLoop.SetOne.InsertEuclidean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Compare the moving II(a) host with the Euclidean scalar at unchanged radius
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

open QED.ChainPilot.Insert (readout euclidean_cutoffs)
open QFT.Corner (result enclosure)
variable {g : Scheme} {ρ : ℝ}

/-- Only the host discrepancy remains. Both terms use the same moving polarization. -/
def Difference (ρ : ℝ) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => |full X - readout P X| < η + ρ

theorem difference : ScalarBand full result ρ ↔ Difference ρ := by
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (h P he hm _ (half_pos hη)) (euclidean_cutoffs he hm (half_pos hη))
    intro X _ _ h₁ h₂
    have ht := h₂.2
    rw [abs_sub_comm] at ht
    exact (abs_sub_le (full X) result (readout P X)).trans_lt
      ((add_lt_add h₁ ht).trans_eq (by ring))
  intro h P he hm η hη
  apply Cutoffs.zip (h P he hm _ (half_pos hη)) (euclidean_cutoffs he hm (half_pos hη))
  intro X _ _ h₁ h₂
  exact (abs_sub_le (full X) (readout P X) result).trans_lt
    ((add_lt_add h₁ h₂.2).trans_eq (by ring))

theorem criterion (hg : Sends g) : Band (contribution g) result ρ ↔ Difference ρ :=
  (approximate hg).trans difference

theorem conclusion (hg : Sends g) (h : Difference 0) :
    Block (contribution g) result ∧
    -0.420482262508962276527470333839 < result ∧ result < -0.420482262508962276527470333838 :=
  ⟨(Single.exact hg).mpr (difference.mpr h),enclosure⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
