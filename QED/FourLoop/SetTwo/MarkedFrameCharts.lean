/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameMaps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Both ladder orientations and both marked self-energy terms
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Cubic (ladder_site self_site corner_site)
open QED.ChainProof.SetCUnitM QED.ChainProof.SetCRegDisp
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop
open QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.Integration.ChengWu
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
noncomputable section
variable {P : Params} {C A B W H E v a b s t r u x y z : ℝ}
variable {R S : ℝ → ℝ} {f g : ℂ → ℂ}
variable {n : ℕ}

open QED.TwoLoop.UnitSCReduce
variable {D K : ℝ}

open QED.TwoLoop.UnitLGraph QED.TwoLoop.UnitSCGraph
variable {w : Fin 4 → ℝ} {q : Fin 5 → ℝ}

theorem chartL (P : Params) (ha : 0 < a) (hab : a ≤ b) (o : Bool) :
    Chart (Δ 3) (onSimplex (ladder o a b)) := by
  refine ⟨?_,fun _ hr => (measL hr _ _ _).aestronglyMeasurable,fun C _ =>
    ⟨_,intL.const_mul (price (margin a) a b C * 28),?_⟩⟩
  · filter_upwards [ae_simplexPoint_pos (by decide : 0 < 3)] with y hy
    exact (ladder_site hy ha o).diff (ladder_site hy (ha.trans_le hab) o)
  filter_upwards [ae_simplexPoint_pos (by decide : 0 < 3)] with y hy
  exact fun _ hr => ladder_bound P ha hab hy (sum_simplexPoint y) o hr

theorem chartS (P : Params) (ha : 0 < a) (hab : a ≤ b) (o : Bool) :
    Chart (Δ 3) (onSimplex (self o a b)) := by
  refine ⟨?_,fun _ hr => (measS hr _ _ _).aestronglyMeasurable,fun C _ =>
    ⟨_,intS.const_mul (price (margin a) a b C * 19),?_⟩⟩
  · filter_upwards [ae_simplexPoint_pos (by decide : 0 < 3)] with y hy
    exact (self_site hy ha o).diff (self_site hy (ha.trans_le hab) o)
  filter_upwards [ae_simplexPoint_pos (by decide : 0 < 3)] with y hy
  exact fun _ hr => self_bound P ha hab hy (sum_simplexPoint y) o hr

theorem lo_pos (hp : Regulated P) : 0 < lo P := div_pos hp.hγ hp.hm
theorem ordered (hp : Physical P) : lo P ^ 2 ≤ hi P ^ 2 :=
  pow_le_pow_left₀ (lo_pos hp.toRegulated).le (div_le_div_of_nonneg_right hp.hL.le hp.hm.le) _

def readL (P : Params) (o : Bool) := read P (Δ 3) (onSimplex (ladder o (lo P^2) (hi P^2)))
def readS (P : Params) (o : Bool) := read P (Δ 3) (onSimplex (self o (lo P^2) (hi P^2)))

theorem ruleL (hp : Physical P) (o : Bool) : Resolvent.Rule P (readL P o) :=
  (chartL P (sq_pos_of_pos (lo_pos hp.toRegulated)) (ordered hp) o).rule hp.toRegulated

theorem ruleS (hp : Physical P) (o : Bool) : Resolvent.Rule P (readS P o) :=
  (chartS P (sq_pos_of_pos (lo_pos hp.toRegulated)) (ordered hp) o).rule hp.toRegulated
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
