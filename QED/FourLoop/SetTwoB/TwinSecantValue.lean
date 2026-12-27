/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSecantCenter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reading the finite expression on the physical first line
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

theorem triple_read (d : Probe.Setup P T)
    (g : Gaps (Photon.small P) (Photon.large P) U h x y) :
    value (Share.weight P T) (Nodes.triple (Photon.large P) U h x y) =
      (Nodes.triple (Photon.large P) U h x y).read (Share.sample P T) := by
  have hx := ((g.first.bounds g.range).1).trans (Nodes.raised g.step (g.first.pos g.range)).1
  have hy := ((g.last.bounds g.range).1).trans
    ((Nodes.raised g.step (g.last.pos g.range)).1.trans
      (Nodes.raised g.step (g.last.pos g.range)).2.1)
  have ht : Photon.small P ≤ center (Photon.large P) U h :=
    le_trans (by linarith [g.range.low,g.heavy]) (Nodes.center_ge g.step g.heavy _)
  dsimp only [Nodes.triple]
  rw [value_add,value_scale,value_scale,gap_read d hx ht,gap_read d hy ht]
  rfl

theorem approx_read (d : Probe.Setup P T)
    (f : Panel (Photon.small P) (Photon.large P) U h) :
    value (Share.weight P T) (approx (Photon.small P) (Photon.large P) U h) =
      (approx (Photon.small P) (Photon.large P) U h).read (Share.sample P T) := by
  rw [Nodes.approx,value_add,value_sub,value_sub,triple_read d f.hh,triple_read d f.lh,
    triple_read d f.hl,triple_read d f.ll,Form.read,Form.read_sub,Form.read_sub]

theorem continuous_steps (d : Probe.Setup P T) (r : Range (Photon.small P) (Photon.large P))
    (hu : 4 ≤ U) :
    Tendsto (fun h => value (Share.weight P T) (approx (Photon.small P) (Photon.large P) U h))
      (𝓝[>] 0) (𝓝 (Probe.contract (Photon.small P) (Photon.large P) U (Share.sample P T))) := by
  refine (data d r hu).recover.congr' ?_
  filter_upwards [approach] with h hh
  exact (approx_read d ⟨r,hh,hu⟩).symm
end
end QED.ChainPilot.Twin.Line.Contacts
end
