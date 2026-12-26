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
# The midpoint of all three corner fibers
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

def center (q : Fin 5 → ℝ) := cornerSplit q (q 0 / 2) (q 3 / 2) (q 4 / 2)

theorem midpoint (q : Fin 5 → ℝ) :
    center q = ![q 0/2,q 0/2,q 1,q 2,q 3/2,q 4/2,q 3/2,q 4/2] := by
  simp [center,cornerSplit,sub_half]

theorem positive_center (hq : ∀ i, 0 < q i) : ∀ i, 0 < center q i := by
  rw [midpoint]
  intro i
  fin_cases i <;> simp [hq,fun i => half_pos (hq i)]

theorem sum_center (hs : ∑ i, q i = 1) : ∑ i, center q i = 1 := by
  rw [Fin.sum_univ_five] at hs
  simp [midpoint,Fin.sum_univ_eight]
  linarith

theorem left (q : Fin 5 → ℝ) : spza (center q) = q 3 := by
  simp [spza,midpoint]

theorem right (q : Fin 5 → ℝ) : spzb (center q) = q 4 := by
  simp [spzb,midpoint]

theorem weight (q : Fin 5 → ℝ) :
    cpW (center q) = gCW (q 0) (q 1) (q 2) (q 4) := by
  rw [cpW,right]
  simp [midpoint,gCW]

theorem first (q : Fin 5 → ℝ) :
    cpM1 (center q) = gCM1 (q 0) (q 0/2) (q 1) (q 2) (q 3) (q 4) := by
  rw [cpM1,left,right,gCM1]
  rfl

theorem second (q : Fin 5 → ℝ) :
    cpM2 (center q) = gCM2 (q 0) (q 0/2) (q 1) (q 2) (q 3) (q 4) := by
  rw [cpM2,left,right,gCM2]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
