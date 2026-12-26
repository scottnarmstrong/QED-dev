/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Three integrable weights on the original eight-parameter simplex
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

def wL (z : Fin 8 → ℝ) := (lU z ^ 3)⁻¹
def wS (z : Fin 8 → ℝ) := spS z / spU z ^ 3
def wC (z : Fin 8 → ℝ) := (cpU z ^ 3)⁻¹

def Finite (F : (Fin 8 → ℝ) → ℝ) :=
  IntegrableOn (fun x => F (simplexPoint x)) (simplexSet 7)

theorem finite {F : (Fin 8 → ℝ) → ℝ} (hf : Measurable F)
    (h : ∀ z, (∀ i, 0 < z i) → ∑ i, z i = 1 →
      |F z| ≤ ∏ i, z i ^ (-(3/4:ℝ))) : Finite F := by
  refine (integrableOn_prod_simplexPoint_rpow Finset.univ (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).mono' (hf.comp continuous_simplexPoint'.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_simplexPoint_pos (by decide : 0 < 7)] with x hx
  rw [Real.norm_eq_abs]
  exact h _ hx (sum_simplexPoint x)

theorem finiteL : Finite wL := by
  refine finite ?_ fun z hz _ => ?_
  · unfold wL
    simp only [lU_eq,gU,lzA,lzB,lza,lzb,ga,gS,gc]
    fun_prop
  have hh := lU_pos hz
  rw [wL,abs_of_pos (by positivity)]
  exact inv_pow_three_le_prod_rpow hz

theorem finiteS : Finite wS := by
  refine finite ?_ fun z hz hs => ?_
  · unfold wS
    simp only [spU_eq_gU,spS,spzo,spY,spza,spzb,gU,ga,gS,gc]
    fun_prop
  have hh := spU_pos hz
  have hp : 0 < spS z := add_pos (hz 2) (add_pos (hz 5) (hz 7))
  rw [wS,abs_of_pos (by positivity)]
  exact self_div_pow_three_le_prod_rpow hz hs

theorem finiteC : Finite wC := by
  refine finite ?_ fun z hz _ => ?_
  · unfold wC
    simp only [cpU_eq_gCU,gCU,spza,spzb]
    fun_prop
  have hh := cpU_pos hz
  rw [wC,abs_of_pos (by positivity)]
  exact inv_cpU_pow_three_le_prod_rpow hz
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
