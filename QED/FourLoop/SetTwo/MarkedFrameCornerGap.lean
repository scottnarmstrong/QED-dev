/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameCenter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A lower bound at the midpoint of the corner simplex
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

def eC (q : Fin 5 → ℝ) := gCE (q 0) (q 1) (q 2) (q 3) (q 4)

theorem gapC (P : Params) (ha : 0 < a) (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1) :
    margin a ≤ eC q + cap a * (q 3 + q 4) := by
  have hz := positive_center hq
  have hl := le_cornerV (P := test P a) rfl le_rfl (fun i => (hz i).le)
    (sum_center hs) (cpU_pos hz).ne'
  have he : min (1/4) (cap a) = cap a := min_eq_right (min_le_left _ _)
  rw [left,right,cornerV] at hl
  simp only [test,Real.sq_sqrt (cap_pos ha).le,he] at hl
  simp [midpoint] at hl
  unfold margin eC
  linarith
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
