/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameGap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recover the two ladder coefficients from the absolute graph bound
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

def L₁ (w : Fin 4 → ℝ) := w 2 * gQ (w 0) (w 1) (w 2) (w 3) / (2 * UL w ^ 5)
def L₂ (w : Fin 4 → ℝ) := w 2 * (9*gc (w 1) (w 3) + ga (w 0) (w 1) (w 3)) / (2 * UL w ^ 4)

theorem traceL (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    Trace (L₁ w) (L₂ w) (28 * (UL w ^ 3)⁻¹) := by
  intro d hd
  rw [Fin.sum_univ_four] at hs
  have h := abs_ladderG_core_le (hw 0).le (hw 1).le (hw 2).le (hw 3).le hs
    (gU_pos (hw 0) (hw 1) (hw 2) (hw 3)) zero_lt_one hd
  have he (m n u v : ℝ) :
      6*(m/(2*u^5))/v^4 + 2*(n/(2*u^4))/v^3 =
        3*m/(u^5*v^4) + n/(u^4*v^3) := by ring
  rw [L₁,L₂,he,← mul_assoc]
  norm_num [UL,div_eq_mul_inv] at h ⊢
  exact h

def ladder (outer : Bool) (a b : ℝ) (R : ℝ → ℝ) (w : Fin 4 → ℝ) :=
  ladderDressedTerm R outer a w - ladderDressedTerm R outer b w

theorem ladder_span (o : Bool) (w : Fin 4 → ℝ) (a b : ℝ) (R : ℝ → ℝ) :
    ladder o a b R w = w 0 * w 1 *
      span (L₁ w) (L₂ w) (eL w) (if o then w 2 else w 3) (if o then w 3 else w 2) a b R := by
  rw [ladder,span,mul_sub]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
