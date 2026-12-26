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
# Uniform trace control at the midpoint of the corner fibers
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

def C₁ (q : Fin 5 → ℝ) :=
  cpW (center q) * cpM1 (center q) / (2 * UC q ^ 6)
def C₂ (q : Fin 5 → ℝ) :=
  -(cpM2 (center q) / (2 * UC q ^ 5))

theorem traceC :
    ∃ K : ℝ, ∀ q : Fin 5 → ℝ, (∀ i, 0 < q i) → ∑ i, q i = 1 →
      Trace (C₁ q) (C₂ q) (K * (UC q ^ 3)⁻¹) := by
  obtain ⟨A,hA⟩ := exists_bound_cH1
  obtain ⟨B,hB⟩ := exists_bound_cH2
  refine ⟨3*(A/512)+B/1024,fun q hq hs d hd => ?_⟩
  have hz := positive_center hq
  have hh := sum_center hs
  have hu : cpU (center q) = UC q := corner_eq _ _ _ _
  have hc := abs_cornerGz_le zero_lt_one (cpU_pos hz) (cpU_le_one hz hh)
    (abs_cpWM1_le hA hz) (abs_cpM2_le hB hz hh) hd
  rw [hu,one_pow,one_pow,div_one,div_one] at hc
  rw [C₁,C₂,← div_eq_mul_inv]
  refine le_trans (le_of_eq ?_) hc
  rw [cornerGz]
  congr 1
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
