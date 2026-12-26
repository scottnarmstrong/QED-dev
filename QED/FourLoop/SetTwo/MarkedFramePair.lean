/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameLadder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common absolute estimate in either marking order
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

theorem Trace.paired (h : Trace A B K) (he : 0 ≤ E) (hw : 0 < W) (hh : 0 < H)
    (ha : 0 < a) (hab : a ≤ b) (hv : margin a ≤ E + cap a * (W+H)) (o : Bool)
    (hr : Curve C R) (hD : 0 ≤ D) :
    |D * span A B E (if o then W else H) (if o then H else W) a b R| ≤
      price (margin a) a b C * (D * (W*H)*K) := by
  cases o with
  | true => exact h.major (gap he hw hh ha hab hv) hr hD
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [mul_comm W H]
    exact h.major (gap he hh hw ha hab (by rwa [add_comm H W])) hr hD

theorem ladder_bound (P : Params) (ha : 0 < a) (hab : a ≤ b)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (o : Bool) (hr : Curve C R) :
    |ladder o a b R w| ≤ price (margin a) a b C * 28 * ladderMerged wL w := by
  rw [ladder_span,mergeL]
  have H := (traceL hw hs).paired (gE_nonneg (hw 0) (hw 1) (hw 2) (hw 3))
    (hw 2) (hw 3) ha hab (gapL P ha hw hs) o hr (mul_nonneg (hw 0).le (hw 1).le)
  exact H.trans_eq (by ring)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
