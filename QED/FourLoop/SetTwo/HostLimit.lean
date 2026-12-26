/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkShell
public import QED.FourLoop.SetTwo.UniformStable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dominated convergence for each host at small transfer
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

structure Converges (P : Params) (B : ℝ) (l : Filter ι) (Y : ι → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  limit : Test P B f
  bounded : ∀ᶠ i in l, Test P B (Y i)
  pointwise : ∀ z ∈ zone P, Tendsto (fun i => Y i z) l (𝓝 (f z))

theorem Test.node (hp : Regulated P) (hc : Drive.Sound C) (D : Ct) (t : Ends)
    (hb : band P p' p) (h : Test P B f) :
    Integrable (test C P D p' p t f) := by
  rw [split hp]
  obtain ⟨hm,hw⟩ := h.probe_ok hp C.j
  have hi := integrable hp hc D t hb
  refine (hi.norm.mul_const (cost P B)).mono'
    (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hw _) (norm_nonneg _)

variable [l.IsCountablyGenerated]

theorem Converges.node (h : Converges P B l Y f) (hp : Regulated P) (hc : Drive.Sound C)
    (D : Ct) (t : Ends) (hb : band P p' p) :
    Tendsto (fun i => value C P D p' p t (Y i)) l (𝓝 (value C P D p' p t f)) := by
  have hi := integrable hp hc D t hb
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖amplified C P D p' p t x‖ * cost P B) ?_ ?_
    (hi.norm.mul_const _) ?_)
  · filter_upwards [h.bounded] with i ha
    exact (ha.node hp hc D t hb).aestronglyMeasurable
  · filter_upwards [h.bounded] with i ha
    rw [split hp]
    exact .of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((ha.probe_ok hp C.j).2 x) (norm_nonneg _)
  · refine .of_forall fun x => ?_
    simp only [split hp,probe]
    exact (((h.pointwise _ (sampled_mem hp C.j x)).div_const _).div_const _).const_mul _
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
