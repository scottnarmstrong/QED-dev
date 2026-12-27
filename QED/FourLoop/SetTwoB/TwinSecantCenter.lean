/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSecantRecover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The actual centered spectator has the required one-sided derivatives
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Contacts
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Ward.Host
open Nodes (Step Panel Gaps End triple left right center rate approx)
open Difference (Range recover recover_bend)
variable {h k l u v : ℝ}

open QED.ChainPilot.Marked.Coil.Panel
open QED.OrderNine (Regulated)

theorem sample_derivative (d : Probe.Setup P T) (hx : Photon.small P ≤ x) :
    Smooth (Share.sample P T) x := by
  have hp := Probe.positive d.toRegulated
  exact smooth ((Probe.real_derivative d hx).add
    (Share.dsite (Share.weight P T) hp (hp.trans_le hx)))

theorem slope_derivative (d : Probe.Setup P T) (hx : Photon.small P ≤ x) :
    Smooth (Probe.slope (Share.sample P T) x) x := by
  have hp := Probe.positive d.toRegulated
  have hs := hp.trans_le hx
  have hd := Probe.real_derivative d hx
  have h := (Probe.slope_derivative d hx).add (Share.dtwo (Share.weight P T) hs)
  exact smooth (h.congr (fun _ hy => Share.centered_slope _ hp hs (hs.trans hy) hd)
    (Share.centered_slope _ hp hs hs hd))

theorem data (d : Probe.Setup P T) (r : Range (Photon.small P) (Photon.large P)) (hu : 4 ≤ U) :
    Data (Share.sample P T) (Photon.small P) (Photon.large P) U := by
  have hd : Photon.small P ≤ U := by linarith [r.low]
  exact ⟨r,hu,sample_derivative d le_rfl,sample_derivative d r.gap.le,
    sample_derivative d hd,slope_derivative d r.gap.le⟩

theorem gap_read (d : Probe.Setup P T) (hx : Photon.small P ≤ x) (hy : Photon.small P ≤ y) :
    value (Share.weight P T) (Form.atom x y) = (Form.atom x y).read (Share.sample P T) := by
  have h := Height.ready d.toRegulated d.mass
  have hr : Regular (Share.weight P T) := ⟨h.meas,h.decay⟩
  have hp := Probe.positive d.toRegulated
  rw [value_atom hr (hp.trans_le hx) (hp.trans_le hy),Form.read]
  exact (Height.sample_split d.toRegulated d.mass hy hx).symm
end
end QED.ChainPilot.Twin.Line.Contacts
end
