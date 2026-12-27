/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinCostFace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bound the singular density by distributing one over barycentric coordinates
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

def density (q : ℝ) (x : Fin n → ℝ) := ∏ i, simplexPoint x i ^ (-q)

theorem split {x : Fin n → ℝ} (hx : x ∈ simplexSet n) (hq : q < 1) :
    density q x ≤ ∑ i, face q i x := by
  obtain ⟨hp,hs⟩ := simplexPoint_mem_stdSimplex hx
  calc
    density q x = ∑ i, density q x * simplexPoint x i := by
      rw [←Finset.mul_sum,hs,mul_one]
    _ ≤ ∑ i, face q i x := by
      apply Finset.sum_le_sum
      intro i hi
      have hu : simplexPoint x i ≤ 1 := (Finset.single_le_sum (fun j _ => hp j) hi).trans_eq hs
      have hn : 0 ≤ face q i x := Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hp j) _
      have he : density q x = face q i x * simplexPoint x i ^ (-q) :=
        (Finset.prod_erase_mul _ _ hi).symm
      rw [he,mul_assoc,←Real.rpow_add_one' (hp i) (by linarith : -q+1 ≠ 0)]
      exact mul_le_of_le_one_right hn (Real.rpow_le_one (hp i) hu (by linarith))

theorem simplex (hp : 0 ≤ q) (hq : q < 1) (n : ℕ) :
    (∫ x in simplexSet n, density q x) ∈ Icc (0:ℝ) (((n:ℝ)+1)*(1/(1-q))^n) := by
  have hf (j : Fin (n+1)) (_ : j ∈ Finset.univ) := face_int hq j
  have hm : IntegrableOn (density q) (simplexSet n) :=
    integrableOn_prod_simplexPoint_rpow Finset.univ hp hq
  constructor
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_simplexSet n)] with x hx
    exact Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg ((simplexPoint_mem_stdSimplex hx).1 i) _
  refine (integral_mono_ae hm (integrable_finsetSum _ hf) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (measurableSet_simplexSet n)] with x hx
    exact split hx hq
  rw [integral_finsetSum _ hf]
  refine (Finset.sum_le_sum (fun j _ => face_bound hq j)).trans_eq ?_
  simp
end
end QED.ChainPilot.Twin.Price
end
