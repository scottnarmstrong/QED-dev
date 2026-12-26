/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayErrorReady
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The crossed host error vanishes in the independent photon limits
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open scoped Real
open QED.Graded QED.GradedProof.RPi4
open QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
noncomputable section

variable {P : Params} {m s x y a b r C : ℝ}
variable {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}

open QED.OrderNine QED.GradedProof QED.ChainProof QED.ChainProof.SetANestedAt
open QED.ChainProof.SetAPauli
open QED.ChainPilot.KS (Physical)

def crossError (P : Params) := crossedValue (lo P) (hi P) (photonError P)

theorem crossed_zero (hp : Fermions P) :
    Tendsto (fun p => crossError (atPair P p)) photons (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : 0 < 1 + |crossCost| := by positivity
  filter_upwards [rate hp (div_pos hε hd)] with p h
  rw [Real.dist_eq,sub_zero]
  refine (crossed_bound h).2.trans_lt ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
  exact mul_lt_mul_of_pos_left (by linarith [le_abs_self crossCost]) hε
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
