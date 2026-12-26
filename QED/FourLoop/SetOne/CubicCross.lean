/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegXEngine.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicCrossNode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The crossed pair with three adjacent photon propagators
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitXGraph
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.UnitXClose QED.ChainProof.SetCUnitM
open QED.Integration.TwoLoop QED.ChainProof.SetCUnit

/-- The crossed pair has one contribution for each choice of the
spectator photon. After exchanging the simplex coordinates both agree. -/
theorem crossed_eq (P : Params) (he : P.e ≠ 0) (p q T : ℝ) :
    crossed3 P p q T =
      2 * crossHalf (line3 1 (p/P.m) (q/P.m) T) (p/P.m) (q/P.m) := by
  rw [crossed3,kerNorm_add, normalized_placement P he, normalized_placement P he,two_mul]
  rfl

def crossMajor (y : Fin 4 → ℝ) :=
  2 * (((15 * absSum domTerms₁ + 5 * absSum domTerms₂) / 2) *
    mono (simplexPoint y) (fun _ => -(9 / 10 : ℝ)))

theorem integrable_crossMajor : IntegrableOn crossMajor (simplexSet 4) :=
  ((integrableOn_prod_simplexPoint_rpow Finset.univ
    (by norm_num) (by norm_num)).const_mul _).const_mul _

def crossDiff (p q T : ℝ) (y : Fin 4 → ℝ) :=
  crossAt (line3 1 p q T) (p^2) (simplexPoint y) -
    crossAt (line3 1 p q T) (q^2) (simplexPoint y)

theorem measurable_crossDiff {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (ht : 4 ≤ T) :
    Measurable (crossDiff p q T) := by
  have h (μ : ℝ) : Measurable fun y : Fin 4 → ℝ =>
      crossAt (line3 1 p q T) μ (simplexPoint y) := by
    have h₁ := (measurable_crossNode hp hpq μ).comp
      ((measurable_const (a := T)).prodMk ((continuous_simplexPoint' (m := 4)).measurable))
    simpa only [Function.comp_def,max_eq_left ht] using h₁
  exact (h _).sub (h _)

theorem cross_major {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (ht : 0 < T) :
    ∀ᵐ y ∂volume.restrict (simplexSet 4), ‖crossDiff p q T y‖ ≤ crossMajor y / √T := by
  filter_upwards [QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos
    (by decide : 0 < 4)] with y hy
  have hsum := QED.Integration.TwoLoop.sum_simplexPoint y
  have h₁ := cross_bound hp hpq ht (sq_nonneg p) hy hsum
  have h₂ := cross_bound hp hpq ht (sq_nonneg q) hy hsum
  rw [Real.norm_eq_abs,le_div_iff₀ (sqrt_pos.2 ht),mul_comm,crossMajor,two_mul]
  exact (mul_le_mul_of_nonneg_left (abs_sub ..) (sqrt_nonneg T)).trans
    (by rw [mul_add]; exact add_le_add h₁ h₂)

theorem cross_limit {m T : ℝ} (hm : 0 < m) (hT : 4 ≤ T) :
    Tendsto (fun p : ℝ × ℝ =>
      crossHalf (line3 1 (p.1/m) (p.2/m) T) (p.1/m) (p.2/m))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (crossUnit 0 T)) := by
  have ht : 0 < T := lt_of_lt_of_le (by norm_num) hT
  refine tendsto_integral_filter_of_dominated_convergence (F := fun p : ℝ × ℝ =>
    crossDiff (p.1/m) (p.2/m) T) (f := fun y => crossedAt 0 T (simplexPoint y))
    (μ := volume.restrict (simplexSet 4)) _ ?_ ?_ (integrable_crossMajor.div_const (√T)) ?_
  · filter_upwards [eventually_regRange hm m] with p hp
    exact (measurable_crossDiff (div_pos hp.1 hm)
      (div_lt_div_of_pos_right (hp.2.1.trans hp.2.2) hm) hT).aestronglyMeasurable
  · filter_upwards [eventually_regRange hm m] with p hp
    exact cross_major (div_pos hp.1 hm) (div_lt_div_of_pos_right (hp.2.1.trans hp.2.2) hm) ht
  · filter_upwards [QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos
      (by decide : 0 < 4)] with y hy
    exact tendsto_crossNode hm ht hy

theorem crossed_piece (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m) :
    IsRegPieceAE (crossed3 P) (fun T => crossUnit 0 T + crossUnit T 0) where
  meas := by
    filter_upwards [eventually_regRange hm P.m] with p hp
    simp_rw [crossed_eq P he]
    exact (measurable_crossHalf (div_pos hp.1 hm)
      (div_lt_div_of_pos_right (hp.2.1.trans hp.2.2) hm)).const_mul _
  lim := by
    intro T hT
    simp_rw [crossed_eq P he]
    rw [crossUnit_mirror T 0,← two_mul]
    exact (cross_limit hm hT).const_mul _
  bound := by
    refine ⟨2 * ∫ y in simplexSet 4, crossMajor y, P.m,P.m,hm, ?_⟩
    intro p q hp hpm hmq
    filter_upwards [ae_restrict_mem measurableSet_Ici] with T hT
    have ht : 0 < T := lt_of_lt_of_le (by norm_num) hT
    have h := norm_integral_le_of_norm_le (integrable_crossMajor.div_const (√T))
      (cross_major (div_pos hp hm) (div_lt_div_of_pos_right (hpm.trans hmq) hm) ht)
    rw [Real.norm_eq_abs,integral_div] at h
    rw [crossed_eq P he,abs_mul,abs_two,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

end
end QED.ChainPilot.Cubic
end
