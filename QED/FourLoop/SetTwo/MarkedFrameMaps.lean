/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameSelf
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Measurability and the common simplex weights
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

abbrev Δ (n : ℕ) := volume.restrict (simplexSet n)
def onSimplex (F : (ℝ → ℝ) → (Fin (n+1) → ℝ) → ℝ)
    (R : ℝ → ℝ) (u : Fin n → ℝ) := F R (simplexPoint u)

theorem measL (hr : Measurable R) (a b : ℝ) (o : Bool) :
    Measurable (onSimplex (ladder o a b) R) := by
  have hD := measurable_deriv R
  have h (k : ℝ) : Measurable (ladderDressedTerm R o k) := by
    unfold ladderDressedTerm
    dsimp only
    unfold gE gQ gU ga gS gc
    cases o <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  exact ((h a).sub (h b)).comp (continuous_simplexPoint' (m:=3)).measurable

theorem measS (hr : Measurable R) (a b : ℝ) (o : Bool) :
    Measurable (onSimplex (self o a b) R) := by
  have hD := measurable_deriv R
  have h (k : ℝ) : Measurable (selfDressedTerm R o k) := by
    unfold selfDressedTerm
    dsimp only
    unfold selfE selfCoef1 selfCoef2 selfN1 selfN2 gE gU ga gS gc
    cases o <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  exact ((h a).sub (h b)).comp (continuous_simplexPoint' (m:=3)).measurable

theorem intL : IntegrableOn (fun y => ladderMerged wL (simplexPoint y)) (simplexSet 3) :=
  (integral_simplex_ladderSplit finiteL).1

theorem intS : IntegrableOn (fun y => selfMerged wS (simplexPoint y)) (simplexSet 3) :=
  (integral_simplex_selfSplit finiteS).1

theorem intC : IntegrableOn (fun y => cornerMerged wC (simplexPoint y)) (simplexSet 4) :=
  (integral_simplex_cornerSplit finiteC).1
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
