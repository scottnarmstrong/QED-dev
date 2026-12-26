/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraContinuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Remove the last spatial exceptional point and specialize to the routed host photons
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)

theorem any_energy (hp : Physical P) (hd : QED.OrderNine.lower P D) (a : Duo)
    (hz : z ∈ strip P.m) (y : Space) :
    low (oneLoop P D) (-(mk z y)) a = vp P (mk z y) a := by
  have h (v : Space) (hv : v ≠ 0) : 0 < sq3 v :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hv)) (norm_sq_le_sq3 v)
  by_cases hy : y ≠ 0
  · exact away hp hd a (h y hy) hz
  rw [not_ne_iff.mp hy]
  have hl := (left_cont hp.toRegulated hz a D 0).tendsto.mono_left
    (nhdsWithin_le_nhds (s:={(0:Space)}ᶜ))
  have hr := (right_cont hp.toRegulated hz a 0).tendsto.mono_left
    (nhdsWithin_le_nhds (s:={(0:Space)}ᶜ))
  refine tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards [self_mem_nhdsWithin] with v (hv : v ≠ 0)
  exact away hp hd a (h v hv) hz

theorem routed (hp : Physical P) (hd : QED.OrderNine.lower P D) (a : Duo)
    (x : Vec) :
    low (oneLoop P D) (turn (-delta P) x) a = vp P (turn (-delta P) x) a ∧
    scale P (turn (-delta P) x) ∈ region := by
  obtain ⟨z,y,hz,he⟩ := Tube.photon hp.toRegulated x
  rw [he,vp_neg,scale,dot_neg]
  exact ⟨any_energy hp hd a hz y,valid hp.hm hz y⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
