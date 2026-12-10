/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1ThirdEdge

/-!
# Closed last-photon slice

The fundamental theorem of calculus evaluates the full slice using the
limits of the affine logarithm primitives. The original slice's absolute
integrability suffices even where one partial fraction has a removable pole.
-/

public section

open MeasureTheory Set Filter Topology Polynomial Real
open scoped BigOperators

namespace QED.ThreeLoopE

/-- The sum of the four affine-logarithm primitives. -/
@[expose] noncomputable def i1LastTailPrimitive (y : Fin 8 → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin 4, i1LastTermSigns j * ∑ i : Fin 3,
    i1LastLogSigns i * i1ThirdAffinePrimitive (i1LastWeightRoot y j) (i1LastWeightPoly y j)
      (i1LastAffine y (i1LastLogIndex j i)).2 (i1LastAffine y (i1LastLogIndex j i)).1 x

/-- The value at infinity of the affine-logarithm part of the primitive. -/
@[expose] noncomputable def i1LastTailEndpoint (y : Fin 8 → ℝ) : ℝ :=
  ∑ j : Fin 4, i1LastTermSigns j * ∑ i : Fin 3,
    i1LastLogSigns i * i1ThirdAffineEndpoint (i1LastWeightRoot y j) (i1LastWeightPoly y j)
      (i1LastAffine y (i1LastLogIndex j i)).2 (i1LastAffine y (i1LastLogIndex j i)).1

private noncomputable def i1LastTailDensity (y : Fin 8 → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin 4, i1LastTermSigns j *
    ((i1LastWeightPoly y j).eval x / (∏ i, (x-i1LastWeightRoot y j i)^2) *
      ∑ i : Fin 3, i1LastLogSigns i * log (i1LastValue y (i1LastLogIndex j i) x))

/-- The last-photon integral, given by a finite sum of real logarithms and dilogarithms. -/
@[expose] noncomputable def i1LastPhotonClosed (y : Fin 8 → ℝ) : ℝ :=
  i1LastEdgeEndpoint y + i1LastTailEndpoint y - (i1LastEdgePrimitive y 0 + i1LastTailPrimitive y 0)

private theorem hasDerivAt_i1LastTailPrimitive {y : Fin 8 → ℝ} (h0 : 0 < y 0)
    (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastRoot y)) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (i1LastTailPrimitive y) (i1LastTailDensity y x) x := by
  have H := HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    (HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) => by
      let k := i1LastLogIndex j i
      have hk : k ≠ 8 := by fin_cases i <;> fin_cases j <;> decide
      have h := hasDerivAt_i1ThirdAffinePrimitive (i1LastWeightRoot_neg h0 h1 h2 h3 h4 j)
        (i1LastWeightRoot_injective j hi) (i1LastWeightPoly_degree y j)
        (i1LastAffine_slope_nonneg h0 h1 h2 h3 h4 k)
        (i1LastAffine_intercept_pos h0 h1 h2 h3 h4 k hk) hx
      exact h.const_mul (i1LastLogSigns i)).const_mul (i1LastTermSigns j)
  refine H.congr_deriv ?_
  unfold i1LastTailDensity
  refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    unfold i1LastValue i1AffineAt
    ring

private theorem tendsto_i1LastTailPrimitive {y : Fin 8 → ℝ} (h0 : 0 < y 0)
    (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastRoot y)) :
    Tendsto (i1LastTailPrimitive y) atTop (𝓝 (i1LastTailEndpoint y)) :=
  tendsto_finsetSum Finset.univ fun j _ =>
    (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_i1ThirdAffinePrimitive (i1LastWeightRoot_injective j hi)
        (i1LastWeightPoly_degree y j)
        (i1LastAffine_slope_nonneg h0 h1 h2 h3 h4 (i1LastLogIndex j i))
        (i1LastAffine y (i1LastLogIndex j i)).1).const_mul (i1LastLogSigns i)).const_mul
          (i1LastTermSigns j)

private theorem i1LastTwoPhoton_eq {y : Fin 8 → ℝ} (h0 : 0 < y 0)
    (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastRoot y)) {x : ℝ} (hx : 0 < x)
    (hx' : x ≠ i1LastEdgeRoot y 0) :
    i1TwoPhotonKernel (Function.update y 7 x) = i1LastEdgeDensity y x + i1LastTailDensity y x := by
  let t := Function.update y 7 x
  have H (i : Fin 14) : i1LastOriginal t i = i1LastValue y i x := i1LastOriginal_update y i x
  have h8 := (i1LastAffine_slope_pos h0 h1 h2 h3 h4 8 (by decide)).ne'
  have h9 := (i1LastAffine_slope_pos h0 h1 h2 h3 h4 9 (by decide)).ne'
  have hn : (i1RawQ t).1 ≠ 0 := by
    change i1LastOriginal t 8 ≠ 0
    rw [H]
    intro he
    unfold i1LastValue i1AffineAt at he
    apply hx'
    change x = -(i1LastAffine y 8).1/(i1LastAffine y 8).2
    exact (eq_div_iff h8).mpr (by linarith)
  have he := i1TwoPhotonKernel_eq_lastLog (y := t)
    (by simpa [t, Function.update] using h0) (by simpa [t, Function.update] using h1)
    (by simpa [t, Function.update] using h2) (by simpa [t, Function.update] using h3)
    (by simpa [t, Function.update] using h4) (by simpa [t] using hx) hn
  dsimp only at he
  rw [he, i1LastEdgeDensity_eq h0 h1 h2 h3 h4 (i1LastEdgeRoot_injective hi) hx.le hx',
    i1LastEdgeWeight_eval h8 h9, i1LastEdgeLogSum_eq h0 h1 h2 h3 h4 hx.le]
  have hP (i : Fin 14) (hn' : i ≠ 8) :=
    (i1LastValue_pos h0 h1 h2 h3 h4 i hn' hx.le).ne'
  have hw (j : Fin 4) := i1LastWeightPoly_eval j x h0 h1 h2 h3 h4 hx.le t rfl
  have hA0 : (i1RawA t).1 = i1LastValue y 0 x := H 0
  have hA1 : (i1RawA t).2 = i1LastValue y 1 x := H 1
  have hB0 : (i1RawB t).1 = i1LastValue y 2 x := H 2
  have hB1 : (i1RawB t).2 = i1LastValue y 3 x := H 3
  have hC0 : (i1RawC t).1 = i1LastValue y 4 x := H 4
  have hC1 : (i1RawC t).2 = i1LastValue y 5 x := H 5
  have hD0 : (i1RawD t).1 = i1LastValue y 6 x := H 6
  have hD1 : (i1RawD t).2 = i1LastValue y 7 x := H 7
  have hQ0 : (i1RawQ t).1 = i1LastValue y 8 x := H 8
  have hQ1 : (i1RawQ t).2 = i1LastValue y 9 x := H 9
  have ha : i1RawA t = (i1LastValue y 0 x, i1LastValue y 1 x) := Prod.ext hA0 hA1
  have hq : i1RawQ t = (i1LastValue y 8 x, i1LastValue y 9 x) := Prod.ext hQ0 hQ1
  have hd (i j : Fin 14) (hi : i ≠ 8) (hj : j ≠ 8) :
      log (i1LastValue y i x * i1LastValue y 9 x / i1LastValue y j x) =
        log (i1LastValue y i x) + log (i1LastValue y 9 x) - log (i1LastValue y j x) := by
    rw [log_div (mul_ne_zero (hP i hi) (hP 9 (by decide))) (hP j hj),
      log_mul (hP i hi) (hP 9 (by decide))]
  unfold i1LastTailDensity
  simp only [Fin.sum_univ_four]
  rw [hw 0, hw 1, hw 2, hw 3]
  simp [i1LastExtra, i1LastTermSigns, i1LastLogIndex, i1LastLogSigns, i1LastEdgeIndex,
    i1LastRawIndex, Fin.sum_univ_three]
  rw [show i1LastEdgeWeight (i1RawA t) (i1RawQ t) =
      i1LastEdgeWeight (i1LastValue y 0 x, i1LastValue y 1 x)
        (i1LastValue y 8 x, i1LastValue y 9 x) by rw [← ha, ← hq]]
  simp only [hA0, hA1, hB0, hB1, hC0, hC1, hD0, hD1, hQ1]
  rw [hd 0 1 (by decide) (by decide), hd 2 3 (by decide) (by decide),
    hd 4 5 (by decide) (by decide), hd 6 7 (by decide) (by decide)]
  ring

/-- Exact last-photon integration for an integrable slice away from the collision loci. -/
theorem integral_Ioi_i1LastPhoton {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1)
    (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hA : i1LastCollisionA y ≠ 0) (hB : i1LastCollisionB y ≠ 0)
    (hint : IntegrableOn (fun x => i1TwoPhotonKernel (Function.update y 7 x)) (Ioi (0 : ℝ))) :
    (∫ x in Ioi (0 : ℝ), i1TwoPhotonKernel (Function.update y 7 x)) = i1LastPhotonClosed y := by
  have hi := i1LastRoot_injective h0 h1 h2 h3 h4 hA hB
  have hAE : (fun x => i1TwoPhotonKernel (Function.update y 7 x)) =ᵐ[volume.restrict (Ioi 0)]
      fun x => i1LastEdgeDensity y x + i1LastTailDensity y x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) (i1LastEdgeRoot y 0))] with x hx hx'
    exact i1LastTwoPhoton_eq h0 h1 h2 h3 h4 hi hx hx'
  refine (integral_congr_ae hAE).trans ?_
  rw [i1LastPhotonClosed]
  exact integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hx => (hasDerivAt_i1LastEdgePrimitive h0 h1 h2 h3 h4 hx).add
      (hasDerivAt_i1LastTailPrimitive h0 h1 h2 h3 h4 hi hx))
    (hint.congr hAE) ((tendsto_i1LastEdgePrimitive h0 h1 h2 h3 h4).add
      (tendsto_i1LastTailPrimitive h0 h1 h2 h3 h4 hi))

end QED.ThreeLoopE
