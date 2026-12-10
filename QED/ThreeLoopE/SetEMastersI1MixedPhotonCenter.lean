/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdAlphabet

/-!
# A centered photon pole with two outside poles

Split the rational simple terms into two centered pairs. The same
determinant logarithm cancels at the centered pole in both pairs, and
the two simple weights sum to the coefficient at the centered pole.
-/

public section

open Set Real Filter Topology
open scoped BigOperators

namespace QED.ThreeLoopE

variable {ι : Type*} [Fintype ι]

/-- Primitive for one centered double pole and two outside simple poles. -/
@[expose] noncomputable def i1MixedCenteredSum (σ p s : ι → ℝ)
    (r v w b a c x : ℝ) : ℝ :=
  i1ThirdPairPrimitive σ p s r v (-a) b 0 x +
    i1ThirdPairPrimitive σ p s r w (-c) 0 0 x

/-- Its derivative in terms of the two regularized pairs. -/
theorem hasDerivAt_i1MixedCenteredSum {σ p s : ι → ℝ}
    {r v w b a c x : ℝ} (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i)
    (hmid : ∀ i, 0 < s i+p i*r) (hv : v < 0) (hw : w < 0) (hx : 0 ≤ x) :
    HasDerivAt (i1MixedCenteredSum σ p s r v w b a c)
      (i1ThirdPairDensity σ p s r v (-a) b 0 x +
        i1ThirdPairDensity σ p s r w (-c) 0 0 x) x :=
  (hasDerivAt_i1ThirdPairPrimitive hp hs hmid hv hx).add
    (hasDerivAt_i1ThirdPairPrimitive hp hs hmid hw hx)

/-- Away from the removable root, the derivative is the original mixed partial fraction. -/
theorem hasDerivAt_i1MixedCenteredSum_eq {σ p s : ι → ℝ}
    {r v w b a c x : ℝ} (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i)
    (hmid : ∀ i, 0 < s i+p i*r) (hv : v < 0) (hw : w < 0)
    (hz : ∑ i, σ i * log (s i+p i*r) = 0)
    (hl : ∑ i, σ i * (p i/(s i+p i*r)) = 0) (hx : 0 ≤ x) (hxr : x ≠ r) :
    HasDerivAt (i1MixedCenteredSum σ p s r v w b a c)
      ((a/(x-v)+c/(x-w)-(a+c)/(x-r)+b/(x-r)^2) *
        ∑ i, σ i * log (p i*x+s i)) x := by
  refine (hasDerivAt_i1MixedCenteredSum hp hs hmid hv hw hx).congr_deriv ?_
  rw [i1ThirdPairDensity_eq hp hs hmid hz hl hx hxr,
    i1ThirdPairDensity_eq hp hs hmid hz hl hx hxr]
  ring

private theorem tendsto_i1ThirdPair_sub_zero_moments {σ p s : ι → ℝ} {r v a b c : ℝ}
    (hp : ∀ i, 0 < p i) (hmid : ∀ i, 0 < s i+p i*r)
    (hz : ∑ i, σ i * log (s i+p i*r) = 0)
    (hl : ∑ i, σ i * (p i/(s i+p i*r)) = 0) :
    Tendsto (fun x => i1ThirdPairPrimitive σ p s r v a b c x -
      i1ThirdPairPrimitive σ p s r v a b c 0) atTop
      (𝓝 (∑ i, σ i * (i1LastCenteredMoment (p i) (s i) r a b +
        i1LastPoleMoment (p i) (s i) v (-a) c))) := by
  have H := (i1ThirdPair_tendsto hp hmid hz hl
    (a := a) (b := b) (c := c) (v := v)).sub_const (i1ThirdPairPrimitive σ p s r v a b c 0)
  rw [i1ThirdPairPrimitive, ← Finset.sum_sub_distrib] at H
  convert H using 2
  · rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi := (hp i).ne'
    simp only [i1LastCenteredMoment, i1LastPoleMoment, ite_eq_right hi, zero_sub]
    ring

/-- The endpoint of the centered mixed sum, with its primitive normalized to zero at zero. -/
theorem tendsto_i1MixedCenteredSum_sub_zero {σ p s : ι → ℝ} {r v w a b c : ℝ}
    (hp : ∀ i, 0 < p i) (hmid : ∀ i, 0 < s i+p i*r)
    (hz : ∑ i, σ i * log (s i+p i*r) = 0)
    (hl : ∑ i, σ i * (p i/(s i+p i*r)) = 0) :
    Tendsto (fun x => i1MixedCenteredSum σ p s r v w b a c x -
      i1MixedCenteredSum σ p s r v w b a c 0) atTop
      (𝓝 (∑ i, σ i * (i1LastCenteredMoment (p i) (s i) r (-(a+c)) b +
        i1LastPoleMoment (p i) (s i) v a 0 +
        i1LastPoleMoment (p i) (s i) w c 0))) := by
  have H := (tendsto_i1ThirdPair_sub_zero_moments hp hmid hz hl
    (a := -a) (b := b) (c := 0) (v := v)).add
    (tendsto_i1ThirdPair_sub_zero_moments hp hmid hz hl (a := -c) (b := 0) (c := 0) (v := w))
  have H' := H.congr (f₂ := fun x => i1MixedCenteredSum σ p s r v w b a c x -
      i1MixedCenteredSum σ p s r v w b a c 0) (fun x => by
    unfold i1MixedCenteredSum
    ring)
  rw [← Finset.sum_add_distrib] at H'
  convert H' using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [neg_neg, i1LastCenteredMoment]
  ring

end QED.ThreeLoopE
