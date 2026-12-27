/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinCostData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A dimension-explicit power integral bound for a simplex chart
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

def chart (q : ℝ) (x : Fin n → ℝ) := ∏ i, x i ^ (-q)

theorem one_dim (hq : q < 1) : ∫ x in Icc (0:ℝ) 1, x ^ (-q) = 1/(1-q) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (.inl (by linarith)),Real.one_rpow,
    Real.zero_rpow (by linarith : -q+1 ≠ 0),sub_zero]
  ring

theorem cube (hq : q < 1) (n : ℕ) :
    QFT.Corner.Has (volume.restrict (Icc (0 : Fin n → ℝ) 1)) (chart q) ((1/(1-q))^n) := by
  have hp := integrableOn_Icc_rpow_neg hq
  rw [← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
  constructor
  · exact Integrable.fintype_prod (f:=fun (_:Fin n) (x:ℝ) => x^(-q)) fun _ => hp
  rw [show chart (n:=n) q = fun x => ∏ i, x i ^ (-q) from rfl,
    integral_fintype_prod_eq_prod (fun (_:Fin n) (x:ℝ) => x^(-q))]
  simp only [Pi.zero_apply,Pi.one_apply,one_dim hq,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

theorem chart_le (hq : q < 1) (n : ℕ) :
    ∫ x in simplexSet n, chart q x ≤ (1/(1-q))^n := by
  have he := cube hq n
  have hi : 0 ≤ᵐ[volume.restrict (Icc (0:Fin n → ℝ) 1)] chart q := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx.1 i) _
  exact (integral_mono_measure (Measure.restrict_mono (simplexSet_subset_Icc n) le_rfl)
    hi he.1).trans_eq he.2
end
end QED.ChainPilot.Twin.Price
end
