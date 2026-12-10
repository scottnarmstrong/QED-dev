/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1ThirdRegroup
public import QED.ThreeLoopE.SetEMastersI1ThirdPhoton

/-!
# Grouped dilogarithmic endpoint for the last photon

Cancel the logarithms that have the same pole coefficients at the root
shared by all weights. Only the leading affine coefficients appear at that root.
-/

public section

open Real Polynomial
open scoped BigOperators

namespace QED.ThreeLoopE

/-- Finite endpoint contribution of one negative root after normalizing the simple pole. -/
@[expose] noncomputable def i1LastPoleMoment (p s r a b : ℝ) : ℝ :=
  if p = 0 then log s * (-a*log (-r) + b/(-r))
  else
    b * -(p/(s+p*r)*log p) -
      (a*i1ThirdReciprocalPrim p (s+p*r) (-r) + b*i1ThirdDoublePrim p (s+p*r) (-r))

/-- Finite contribution of the centered numerator pole. -/
@[expose] noncomputable def i1LastCenteredMoment (p s r a b : ℝ) : ℝ :=
  let k := p/(s+p*r)
  a*(π^2/6 + log k^2/2) + b*(k*(1-log k)) -
    (a*i1ThirdCenteredOne k (-r) + b*i1ThirdCenteredTwo k (-r))

private theorem i1ThirdAffineEndpoint_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (P : ℝ[X]) (p s : ℝ) :
    i1ThirdAffineEndpoint r P p s - i1ThirdAffinePrimitive r P p s 0 =
      ∑ i, i1LastPoleMoment p s (r i) (i1SimplePole r P i) (i1DoublePole r P i) := by
  by_cases hp : p = 0
  · subst p
    rw [i1ThirdAffinePrimitive, ite_eq_left (show (0 : ℝ) = 0 from rfl)]
    simp only [i1ThirdAffineEndpoint, i1ThirdConstantPrimitive, zero_div, zero_mul, neg_zero,
      mul_zero, Finset.sum_const_zero, zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib,
      i1LastPoleMoment, eq_self, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [i1ThirdAffinePrimitive, ite_eq_right hp, i1ThirdAffineEndpoint,
    i1ThirdOutsidePrimitive, i1LastPoleMoment, zero_sub, ← Finset.sum_sub_distrib]

private theorem i1LastEdgeEndpoint_sub_eq {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastEdgeRoot y)) :
    i1LastEdgeEndpoint y - i1LastEdgePrimitive y 0 =
      ∑ i, i1LastEdgeSigns i *
        (i1LastCenteredMoment (i1LastEdgeSlope y i) (i1LastEdgeOffset y i) (i1LastEdgeRoot y 0)
          (i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 0)
          (i1DoublePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 0) +
         i1LastPoleMoment (i1LastEdgeSlope y i) (i1LastEdgeOffset y i) (i1LastEdgeRoot y 1)
          (i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 1)
          (i1DoublePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 1)) := by
  have hp (i : Fin 4) : i1LastEdgeSlope y i ≠ 0 := by
    refine (i1LastAffine_slope_pos h0 h1 h2 h3 h4 _ ?_).ne'
    fin_cases i <;> decide
  have hsum := i1_sum_simplePole_eq_zero hi (i1LastEdgePoly_degree y)
  rw [Fin.sum_univ_two] at hsum
  rw [show i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 1 =
    -i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 0 by linarith]
  simp only [i1LastEdgeEndpoint, i1LastEdgePrimitive, i1ThirdPairPrimitive,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [i1LastCenteredMoment, i1LastPoleMoment, ite_eq_right (hp i)]
  simp only [zero_sub]
  ring

private theorem i1LastMoments_merge (f : Fin 14 → ℝ) :
    (∑ i, i1LastEdgeSigns i * f (i1LastEdgeIndex i)) +
      (∑ j, i1LastTermSigns j * ∑ i, i1LastLogSigns i * f (i1LastLogIndex j i)) =
    ∑ i, i1LastEdgeSigns i * f (i1LastRawIndex i) := by
  simp [i1LastEdgeSigns, i1LastEdgeIndex, i1LastTermSigns, i1LastLogSigns, i1LastLogIndex,
    i1LastRawIndex, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

/-- The density grouped by the centered root, the common root and each pair of other roots. -/
@[expose] noncomputable def i1LastPhotonGrouped (y : Fin 8 → ℝ) : ℝ :=
  let r := i1LastEdgeRoot y
  let P := i1LastEdgePoly y
  let m (i : Fin 14) := i1LastPoleMoment (i1LastAffine y i).2 (i1LastAffine y i).1 (r 1)
    (i1SimplePole r P 1) (i1DoublePole r P 1)
  let c (i : Fin 4) := i1LastCenteredMoment (i1LastEdgeSlope y i) (i1LastEdgeOffset y i) (r 0)
    (i1SimplePole r P 0) (i1DoublePole r P 0)
  let b (j : Fin 4) (k : Fin 3) (i : Fin 3) :=
    let L := i1LastAffine y (i1LastLogIndex j i)
    let w := i1LastWeightRoot y j
    let W := i1LastWeightPoly y j
    i1LastPoleMoment L.2 L.1 (w k) (i1SimplePole w W k) (i1DoublePole w W k)
  (∑ i, i1LastEdgeSigns i * (c i + m (i1LastRawIndex i))) +
    ∑ j, i1LastTermSigns j * ∑ i, i1LastLogSigns i * (b j 1 i + b j 2 i)

/-- The grouped form equals the physical last-photon endpoint away from collisions. -/
theorem i1LastPhotonClosed_eq_grouped {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastRoot y)) :
    i1LastPhotonClosed y = i1LastPhotonGrouped y := by
  let m (i : Fin 14) := i1LastPoleMoment (i1LastAffine y i).2 (i1LastAffine y i).1
    (i1LastEdgeRoot y 1) (i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 1)
    (i1DoublePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 1)
  have he := i1LastEdgeEndpoint_sub_eq h0 h1 h2 h3 h4 (i1LastEdgeRoot_injective hi)
  have hm (j : Fin 4) (i : Fin 3) :
      i1LastPoleMoment (i1LastAffine y (i1LastLogIndex j i)).2
        (i1LastAffine y (i1LastLogIndex j i)).1 (i1LastWeightRoot y j 0)
        (i1SimplePole (i1LastWeightRoot y j) (i1LastWeightPoly y j) 0)
        (i1DoublePole (i1LastWeightRoot y j) (i1LastWeightPoly y j) 0) =
      m (i1LastLogIndex j i) := by
    obtain ⟨hs, hd⟩ := i1Last_commonResidues h0 h1 h2 h3 h4 hi j
    rw [hs, hd]
    rfl
  unfold i1LastPhotonClosed
  rw [show ∀ a b c d : ℝ, a+b-(c+d) = (a-c)+(b-d) by intros; ring, he]
  unfold i1LastTailEndpoint i1LastTailPrimitive i1LastPhotonGrouped
  dsimp only
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub,
    i1ThirdAffineEndpoint_sub_eq, Fin.sum_univ_three, hm]
  simp_rw [mul_add, Finset.sum_add_distrib]
  change _ = _
  have H := i1LastMoments_merge m
  unfold m at H
  unfold i1LastEdgeSlope i1LastEdgeOffset
  rw [← H]
  simp only [Fin.sum_univ_three, mul_add, Finset.sum_add_distrib, ← mul_assoc, m]
  ring

end QED.ThreeLoopE
