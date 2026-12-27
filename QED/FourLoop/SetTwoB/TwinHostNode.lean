/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuity of each marked metric vertex
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host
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
open Drive
variable {n r s L : ℕ} {C : Plate n r s} {A : Factor (s+1)}
variable {f g : ℂ → ℂ}

open Single (Test Acts Converges bridge sampled sampled_mem probe cost away_ne)
open Ports.Uniform (Cover)

variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}

theorem node (hp : Regulated P) (hc : Drive.Sound C) (D : Ct) (t : Ends)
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

theorem step (h : Converges P B l Y f) (hp : Regulated P) (hc : Drive.Sound C)
    (D : Ct) (t : Ends) (hb : band P p' p) :
    Tendsto (fun i => value C P D p' p t (Y i)) l (𝓝 (value C P D p' p t f)) := by
  have hi := integrable hp hc D t hb
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖amplified C P D p' p t x‖ * cost P B) ?_ ?_
    (hi.norm.mul_const _) ?_)
  · filter_upwards [h.bounded] with i ha
    exact (node hp hc D t hb ha).aestronglyMeasurable
  · filter_upwards [h.bounded] with i ha
    rw [split hp]
    exact .of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((ha.probe_ok hp C.j).2 x) (norm_nonneg _)
  · refine .of_forall fun x => ?_
    simp only [split hp,probe]
    exact (((h.pointwise _ (sampled_mem hp C.j x)).div_const _).div_const _).const_mul _
end
end QED.ChainPilot.Twin.Ward.Host
end
