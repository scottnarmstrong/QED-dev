/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFramePair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The self-energy trace and its two marked positions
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

theorem traceS (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    Trace (selfCoef1 w) (selfCoef2 w) (19 * (SL w / UL w ^ 3)) := by
  intro d hd
  rw [Fin.sum_univ_four] at hs
  have h := abs_selfGz_le (hw 0).le (hw 1).le (hw 2).le (hw 3).le hs
    (gU_pos (hw 0) (hw 1) (hw 2) (hw 3)) zero_lt_one hd
  have he (m n u v : ℝ) :
      6*(m/(6*u^6))/v^4 + 2*(n/(2*u^5))/v^3 =
        m/(u^6*v^4) + n/(u^5*v^3) := by ring
  rw [selfCoef1,selfCoef2,he]
  norm_num [selfGz,UL,SL] at h ⊢
  exact h

def self (outer : Bool) (a b : ℝ) (R : ℝ → ℝ) (w : Fin 4 → ℝ) :=
  selfDressedTerm R outer a w - selfDressedTerm R outer b w

theorem self_span (o : Bool) (w : Fin 4 → ℝ) (a b : ℝ) (R : ℝ → ℝ) :
    self o a b R w = w 0 ^ 2 / 2 *
      span (selfCoef1 w) (selfCoef2 w) (eL w) (if o then w 2 else w 3) (if o then w 3 else w 2)
      a b R := by
  rw [self,span,mul_sub]
  rfl

theorem self_bound (P : Params) (ha : 0 < a) (hab : a ≤ b)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (o : Bool) (hr : Curve C R) :
    |self o a b R w| ≤ price (margin a) a b C * 19 * selfMerged wS w := by
  rw [self_span,mergeS]
  have H := (traceS hw hs).paired (gE_nonneg (hw 0) (hw 1) (hw 2) (hw 3))
    (hw 2) (hw 3) ha hab (gapL P ha hw hs) o hr (show 0 ≤ w 0 ^ 2 / 2 by positivity)
  exact H.trans_eq (by ring)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
