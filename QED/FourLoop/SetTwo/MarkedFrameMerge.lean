/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact masses of the three simplex fibers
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

def UL (w : Fin 4 → ℝ) := gU (w 0) (w 1) (w 2) (w 3)
def UC (q : Fin 5 → ℝ) := gCU (q 0) (q 1) (q 2) (q 3) (q 4)
def SL (w : Fin 4 → ℝ) := gS (w 1) (w 3)

theorem mergeL (w : Fin 4 → ℝ) :
    ladderMerged wL w = w 0 * w 1 * (w 2 * w 3) * (UL w ^ 3)⁻¹ := by
  simp only [ladderMerged,wL,lU_eq,ladderSplit_lzA,ladderSplit_lzB,ladderSplit_lza,
    ladderSplit_lzb,intervalIntegral.integral_const,sub_zero,smul_eq_mul,UL]
  ring

theorem mergeS (w : Fin 4 → ℝ) :
    selfMerged wS w = w 0 ^ 2 / 2 * (w 2 * w 3) * (SL w / UL w ^ 3) := by
  simp only [selfMerged,wS,spU_eq_gU,spS,selfSplit_spzo,selfSplit_spY,selfSplit_spza,
    selfSplit_spzb,intervalIntegral.integral_const,sub_zero,smul_eq_mul,SL,UL,gS]
  rw [intervalIntegral.integral_mul_const,integral_id]
  ring

theorem corner_eq (q : Fin 5 → ℝ) (t u v : ℝ) :
    cpU (cornerSplit q t u v) = UC q := by
  rw [cpU_eq_gCU,spza,spzb]
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := QED.TwoLoop.UnitSCReduce.cornerSplit_apply (w:=q) t u v
  rw [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,UC]
  congr 1 <;> ring

theorem mergeC (q : Fin 5 → ℝ) :
    cornerMerged wC q = q 0 * (q 3 * q 4) * (UC q ^ 3)⁻¹ := by
  simp only [cornerMerged,wC,corner_eq,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
