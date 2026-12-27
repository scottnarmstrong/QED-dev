/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinCostCube
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transport the cube estimate to every choice of omitted coordinate
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Price
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}

open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop
open QED.TwoLoop.UnitXClose
open QED.ChainPilot.Cubic (crossMajor integrable_crossMajor)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped (crossCost)

variable {n : ℕ} {q : ℝ}
open QED.Integration.Feynman (simplexSet_subset_Icc simplexPoint_mem_stdSimplex
  measurableSet_simplexSet)

def face (q : ℝ) (j : Fin (n+1)) (x : Fin n → ℝ) :=
  ∏ i ∈ Finset.univ.erase j, simplexPoint x i ^ (-q)

theorem last (q : ℝ) (n : ℕ) : face q (Fin.last n) = chart q := by
  funext x
  rw [face,← Finset.univ_inter (Finset.univ.erase (Fin.last n)),
    ← Finset.prod_ite_mem,Fin.prod_univ_castSucc]
  simp [chart,Fin.castSucc_ne_last,simplexPoint_castSucc]

theorem rotate (q : ℝ) (j : Fin n) (x : Fin n → ℝ) :
    face q j.castSucc x = chart q (simplexSwap j x) := by
  let e := Equiv.swap j.castSucc (Fin.last n)
  have he : (Finset.univ.erase (Fin.last n)).map e.toEmbedding =
      Finset.univ.erase j.castSucc := by simp [e,Finset.map_erase]
  rw [←last q n,face,face,←he,Finset.prod_map]
  simp only [e,simplexPoint_simplexSwap,Equiv.coe_toEmbedding]

theorem face_bound (hq : q < 1) (j : Fin (n+1)) :
    ∫ x in simplexSet n, face q j x ≤ (1/(1-q))^n := by
  induction j using Fin.lastCases with
  | last => rw [last]; exact chart_le hq n
  | cast j =>
    have he := (measurePreserving_simplexSwap j).setIntegral_preimage_emb
      (simplexSwapEquiv j).measurableEmbedding (chart q) (simplexSet n)
    rw [preimage_simplexSwap] at he
    simp only [rotate]
    exact he.trans_le (chart_le hq n)

theorem face_int (hq : q < 1) (j : Fin (n+1)) :
    IntegrableOn (face q j) (simplexSet n) :=
  integrableOn_prod_simplexPoint_rpow_of_ne_univ _
    (fun h => Finset.notMem_erase j _ (h ▸ Finset.mem_univ j)) hq
end
end QED.ChainPilot.Twin.Price
end
