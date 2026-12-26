/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameCorner
public import QED.FourLoop.SetTwo.MarkedFrameCharts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two closed tests with corner kinematics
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

theorem chartC (P : Params) (ha : 0 < a) (hab : a ≤ b) (o : Bool) :
    Chart (Δ 4) (onSimplex (corner o a b)) := by
  obtain ⟨K,hK⟩ := traceC
  refine ⟨?_,fun _ hr => (measC hr _ _ _).aestronglyMeasurable,fun C _ =>
    ⟨_,intC.const_mul (price (margin a) a b C * K),?_⟩⟩
  · filter_upwards [ae_simplexPoint_pos (by decide : 0 < 4)] with y hy
    have h := fun {k : ℝ} (hk : 0 < k) => corner_site (hy 0) (hy 1) (hy 2)
      (hy 3) (hy 4) hk.le o
    exact (h ha).diff (h (ha.trans_le hab))
  filter_upwards [ae_simplexPoint_pos (by decide : 0 < 4)] with y hy
  intro R hr
  have hs := sum_simplexPoint y
  have H := (hK _ hy hs).paired (gCE_nonneg (hy 0) (hy 1) (hy 2) (hy 3) (hy 4))
    (hy 3) (hy 4) ha hab (gapC P ha hy hs) o hr (hy 0).le
  change |corner o a b R (simplexPoint y)| ≤
    price (margin a) a b C * K * cornerMerged wC (simplexPoint y)
  rw [corner_span,mergeC]
  exact H.trans_eq (by ring)

def readC (P : Params) (o : Bool) := read P (Δ 4) (onSimplex (corner o (lo P^2) (hi P^2)))

theorem ruleC (hp : Physical P) (o : Bool) : Resolvent.Rule P (readC P o) :=
  (chartC P (sq_pos_of_pos (lo_pos hp.toRegulated)) (ordered hp) o).rule hp.toRegulated
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
