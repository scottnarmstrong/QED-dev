/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1ThirdLogs
public import QED.ThreeLoopE.SetEMastersI1ThirdPair

/-!
# Primitive of the last-photon determinant logarithm

The arguments of the determinant logarithm stay positive at the numerator
root. One centered primitive therefore treats every position of the root.
-/

public section

open Real Polynomial Set Filter Topology
open scoped BigOperators

namespace QED.ThreeLoopE

/-- Last-photon slopes of the factors in the determinant ratio. -/
@[expose] def i1LastEdgeSlope (y : Fin 8 → ℝ) (i : Fin 4) : ℝ :=
  (i1LastAffine y (i1LastEdgeIndex i)).2

/-- Last-photon intercepts of the factors in the determinant ratio. -/
@[expose] def i1LastEdgeOffset (y : Fin 8 → ℝ) (i : Fin 4) : ℝ :=
  (i1LastAffine y (i1LastEdgeIndex i)).1

private theorem i1LastEdgeSlope_pos {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) (i : Fin 4) :
    0 < i1LastEdgeSlope y i := by
  apply i1LastAffine_slope_pos h0 h1 h2 h3 h4
  fin_cases i <;> decide

private theorem i1LastEdgeOffset_pos {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) (i : Fin 4) :
    0 < i1LastEdgeOffset y i := by
  apply i1LastAffine_intercept_pos h0 h1 h2 h3 h4
  fin_cases i <;> decide

private theorem i1LastEdgeCenter_pos {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) (i : Fin 4) :
    0 < i1LastEdgeOffset y i + i1LastEdgeSlope y i * i1LastEdgeRoot y 0 := by
  simpa only [i1LastValue, i1AffineAt, i1LastEdgeOffset, i1LastEdgeSlope, add_comm] using
    i1LastEdge_atRoot_pos h0 h1 h2 h3 h4 i

/-- The edge primitive on the closed ray. -/
@[expose] noncomputable def i1LastEdgePrimitive (y : Fin 8 → ℝ) : ℝ → ℝ :=
  let r := i1LastEdgeRoot y
  let P := i1LastEdgePoly y
  let p := i1LastEdgeSlope y
  let s := i1LastEdgeOffset y
  i1ThirdPairPrimitive i1LastEdgeSigns p s (r 0) (r 1)
    (i1SimplePole r P 0) (i1DoublePole r P 0) (i1DoublePole r P 1)

/-- The limit of the edge primitive at infinity. -/
@[expose] noncomputable def i1LastEdgeEndpoint (y : Fin 8 → ℝ) : ℝ :=
  let r := i1LastEdgeRoot y
  let P := i1LastEdgePoly y
  let p := i1LastEdgeSlope y
  let s := i1LastEdgeOffset y
  ∑ i, i1LastEdgeSigns i * (i1SimplePole r P 0 *
      (π^2/6 + log (p i/(s i+p i*r 0))^2/2) +
    i1DoublePole r P 0 * (p i/(s i+p i*r 0) * (1 - log (p i/(s i+p i*r 0)))) +
    i1DoublePole r P 1 * (-(p i/(s i+p i*r 1)*log (p i))))

/-- The edge density with the removable pole filled in. -/
@[expose] noncomputable def i1LastEdgeDensity (y : Fin 8 → ℝ) (x : ℝ) : ℝ :=
  let r := i1LastEdgeRoot y
  let P := i1LastEdgePoly y
  let p := i1LastEdgeSlope y
  let s := i1LastEdgeOffset y
  i1ThirdPairDensity i1LastEdgeSigns p s (r 0) (r 1)
    (i1SimplePole r P 0) (i1DoublePole r P 0) (i1DoublePole r P 1) x

/-- The edge primitive differentiates everywhere on the closed photon ray. -/
theorem hasDerivAt_i1LastEdgePrimitive {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (i1LastEdgePrimitive y) (i1LastEdgeDensity y x) x :=
  hasDerivAt_i1ThirdPairPrimitive (i1LastEdgeSlope_pos h0 h1 h2 h3 h4)
    (i1LastEdgeOffset_pos h0 h1 h2 h3 h4) (i1LastEdgeCenter_pos h0 h1 h2 h3 h4)
    (i1LastEdgeRoot_one_neg h0 h1 h2 h3 h4) hx

/-- The edge primitive tends to its explicit finite endpoint. -/
theorem tendsto_i1LastEdgePrimitive {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    : Tendsto (i1LastEdgePrimitive y) atTop (𝓝 (i1LastEdgeEndpoint y)) := by
  obtain ⟨hz, hl⟩ := i1LastEdgeLog_vanish h0 h1 h2 h3 h4
  exact i1ThirdPair_tendsto (i1LastEdgeSlope_pos h0 h1 h2 h3 h4)
    (i1LastEdgeCenter_pos h0 h1 h2 h3 h4)
    (by simpa only [i1LastValue, i1AffineAt, i1LastEdgeSlope, i1LastEdgeOffset, add_comm] using hz)
    (by simpa only [i1LastValue, i1AffineAt, i1LastEdgeSlope, i1LastEdgeOffset, add_comm] using hl)

/-- The filled-in edge density agrees with the rational weight times the log away from the pole. -/
theorem i1LastEdgeDensity_eq {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastEdgeRoot y)) {x : ℝ} (hx : 0 ≤ x)
    (hxr : x ≠ i1LastEdgeRoot y 0) :
    i1LastEdgeDensity y x =
      (i1LastEdgePoly y).eval x / (∏ i, (x-i1LastEdgeRoot y i)^2) *
      ∑ i, i1LastEdgeSigns i * log (i1LastValue y (i1LastEdgeIndex i) x) := by
  unfold i1LastEdgeDensity
  dsimp only
  have hp := i1LastEdgeSlope_pos h0 h1 h2 h3 h4
  have hs := i1LastEdgeOffset_pos h0 h1 h2 h3 h4
  obtain ⟨hz, hl⟩ := i1LastEdgeLog_vanish h0 h1 h2 h3 h4
  rw [i1ThirdPairDensity_eq hp hs (i1LastEdgeCenter_pos h0 h1 h2 h3 h4)
    (by simpa only [i1LastValue, i1AffineAt, i1LastEdgeSlope, i1LastEdgeOffset, add_comm] using hz)
    (by simpa only [i1LastValue, i1AffineAt, i1LastEdgeSlope, i1LastEdgeOffset, add_comm] using hl)
    hx hxr]
  have hn (i : Fin 2) : x ≠ i1LastEdgeRoot y i := by
    fin_cases i
    · exact hxr
    · exact ((i1LastEdgeRoot_one_neg h0 h1 h2 h3 h4).trans_le hx).ne'
  rw [i1_eval_div_prod_sq_eq_partialFractions hi (i1LastEdgePoly_degree y) hn, Fin.sum_univ_two]
  have hsum := i1_sum_simplePole_eq_zero hi (i1LastEdgePoly_degree y)
  rw [Fin.sum_univ_two] at hsum
  rw [show i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 1 =
    -i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 0 by linarith]
  simp only [neg_div, i1LastValue, i1AffineAt, i1LastEdgeSlope, i1LastEdgeOffset]
  ring

end QED.ThreeLoopE
