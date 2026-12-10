/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourPhotonRoots
public import QED.ThreeLoopE.SetEMastersI1MixedPhotonMoment
import QED.ThreeLoopE.SetEMastersI1MixedPhotonCenter
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exact last-photon endpoint of the four-term kernel

Combine the centered mixed primitive with the three outside primitives.
Only the whole slice is assumed integrable. The removable centered
root has measure zero and its regularized derivative is defined on the
entire closed ray.
-/

public section

open MeasureTheory Set Real Filter Topology
open scoped BigOperators

namespace QED.ThreeLoopE

private noncomputable def i1FourPhotonCenteredPrim (y : Fin 8 → ℝ) : ℝ → ℝ :=
  i1MixedCenteredSum i1LastEdgeSigns (i1LastEdgeSlope y) (i1LastEdgeOffset y)
    (i1FourPhotonRoot y 8) (i1FourPhotonRoot y 10) (i1FourPhotonRoot y 11)
    (i1FourDeterminantDouble y 0 8 10 11)
    (i1FourDeterminantSimple y 0 8 10 11) (i1FourDeterminantSimple y 0 8 11 10)

private noncomputable def i1FourPhotonCenteredDensity (y : Fin 8 → ℝ) (x : ℝ) : ℝ :=
  i1ThirdPairDensity i1LastEdgeSigns (i1LastEdgeSlope y) (i1LastEdgeOffset y)
    (i1FourPhotonRoot y 8) (i1FourPhotonRoot y 10)
    (-(i1FourDeterminantSimple y 0 8 10 11)) (i1FourDeterminantDouble y 0 8 10 11) 0 x +
  i1ThirdPairDensity i1LastEdgeSigns (i1LastEdgeSlope y) (i1LastEdgeOffset y)
    (i1FourPhotonRoot y 8) (i1FourPhotonRoot y 11) (-(i1FourDeterminantSimple y 0 8 11 10)) 0 0 x

/-- Finite contribution of the centered determinant log row. -/
@[expose] noncomputable def i1FourPhotonCenteredEndpoint (y : Fin 8 → ℝ) : ℝ :=
  let a := i1FourDeterminantSimple y 0 8 10 11
  let c := i1FourDeterminantSimple y 0 8 11 10
  ∑ i, i1LastEdgeSigns i *
    (i1LastCenteredMoment (i1LastEdgeSlope y i) (i1LastEdgeOffset y i) (i1FourPhotonRoot y 8)
      (-(a+c)) (i1FourDeterminantDouble y 0 8 10 11) +
     i1LastPoleMoment (i1LastEdgeSlope y i) (i1LastEdgeOffset y i) (i1FourPhotonRoot y 10) a 0 +
     i1LastPoleMoment (i1LastEdgeSlope y i) (i1LastEdgeOffset y i) (i1FourPhotonRoot y 11) c 0)

private theorem i1FourPhoton_centerData {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) :
    let r := i1FourPhotonRoot y 8
    (∀ i, 0 < i1LastEdgeSlope y i) ∧ (∀ i, 0 < i1LastEdgeOffset y i) ∧
    (∀ i, 0 < i1LastEdgeOffset y i+i1LastEdgeSlope y i*r) ∧
    (∑ i, i1LastEdgeSigns i*log (i1LastEdgeOffset y i+i1LastEdgeSlope y i*r)) = 0 ∧
    (∑ i, i1LastEdgeSigns i*(i1LastEdgeSlope y i/(i1LastEdgeOffset y i+i1LastEdgeSlope y i*r))) =
      0 := by
  let r := i1FourPhotonRoot y 8
  have he : r = i1LastEdgeRoot y 0 := rfl
  have H (i : Fin 4) : i1LastEdgeOffset y i+i1LastEdgeSlope y i*r =
      i1LastValue y (i1LastEdgeIndex i) (i1LastEdgeRoot y 0) := by
    rw [he]
    simp only [i1LastEdgeOffset, i1LastEdgeSlope, i1LastValue, i1AffineAt, add_comm]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    apply i1LastAffine_slope_pos h0 h1 h2 h3 h4
    fin_cases i <;> decide
  · intro i
    apply i1LastAffine_intercept_pos h0 h1 h2 h3 h4
    fin_cases i <;> decide
  · intro i
    rw [H]
    exact i1LastEdge_atRoot_pos h0 h1 h2 h3 h4 i
  · simpa only [← H] using (i1LastEdgeLog_vanish h0 h1 h2 h3 h4).1
  · simpa only [← H, i1LastEdgeSlope] using (i1LastEdgeLog_vanish h0 h1 h2 h3 h4).2

private theorem i1FourPhoton_center_eq {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastRoot y)) {x : ℝ} (hx : 0 ≤ x)
    (hr : x ≠ i1FourPhotonRoot y 8) :
    i1FourPhotonCenteredDensity y x = i1FourPhotonRational y 0 x*i1FourPhotonLog y 0 x := by
  obtain ⟨hp,hs,hm,hz,hl⟩ := i1FourPhoton_centerData h0 h1 h2 h3 h4
  have hv := i1FourPhotonRoot_neg h0 h1 h2 h3 h4 (i := 10) (by decide) (by decide)
  have hw := i1FourPhotonRoot_neg h0 h1 h2 h3 h4 (i := 11) (by decide) (by decide)
  have H : (∑ i, i1LastEdgeSigns i*log (i1LastEdgeSlope y i*x+i1LastEdgeOffset y i)) =
      i1FourPhotonLog y 0 x := by
    simp [i1FourPhotonLog, Fin.sum_univ_four, i1LastEdgeSigns, i1LastEdgeIndex,
      i1LastEdgeSlope, i1LastEdgeOffset, i1FourPhotonLogSign, i1FourPhotonLogIndex,
      i1LastValue, i1AffineAt]
    ring
  exact ((hasDerivAt_i1MixedCenteredSum hp hs hm hv hw hx :
    HasDerivAt (i1FourPhotonCenteredPrim y) (i1FourPhotonCenteredDensity y x) x).unique
      (hasDerivAt_i1MixedCenteredSum_eq hp hs hm hv hw hz hl hx hr)).trans (by
        rw [H, i1FourPhotonRational_center h0 h1 h2 h3 h4 hi hx hr])

private noncomputable def i1FourPhotonOutsidePrim (y : Fin 8 → ℝ) (x : ℝ) : ℝ :=
  ∑ row : Fin 3, ∑ i : Fin 4,
    let L := i1LastAffine y (i1FourPhotonLogIndex row.succ i)
    i1FourPhotonLogSign i *
      i1MixedOutsideSum L.2 L.1 (fun k => i1FourPhotonRoot y (i1FourOutsideRootIndex row k))
        (i1FourOutsideSimple y row) (i1FourOutsideDouble y row) x

/-- Finite contribution of the three outside terms, each with a zero simple residue sum. -/
@[expose] noncomputable def i1FourPhotonOutsideEndpoint (y : Fin 8 → ℝ) : ℝ :=
  ∑ row : Fin 3, ∑ i : Fin 4,
    let L := i1LastAffine y (i1FourPhotonLogIndex row.succ i)
    i1FourPhotonLogSign i * ∑ k : Fin 3,
      i1LastPoleMoment L.2 L.1 (i1FourPhotonRoot y (i1FourOutsideRootIndex row k))
        (i1FourOutsideSimple y row k) (i1FourOutsideDouble y row k)

private theorem hasDerivAt_i1FourPhotonOutsidePrim {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastRoot y)) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (i1FourPhotonOutsidePrim y)
      (∑ row : Fin 3, i1FourPhotonRational y row.succ x * i1FourPhotonLog y row.succ x) x := by
  have H := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun row _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun i _ =>
      ((hasDerivAt_i1MixedOutsideSum (i1FourOutsideSimple y row) (i1FourOutsideDouble y row)
        (i1FourPhotonLogCoeff_pos h0 h1 h2 h3 h4 row.succ i).2
        (i1FourPhotonLogCoeff_pos h0 h1 h2 h3 h4 row.succ i).1
        (r := fun k => i1FourPhotonRoot y (i1FourOutsideRootIndex row k))
        (fun k => i1FourPhotonRoot_neg h0 h1 h2 h3 h4
          (by fin_cases row <;> fin_cases k <;> decide)
          (by fin_cases row <;> fin_cases k <;> decide)) hx).const_mul (i1FourPhotonLogSign i))
  refine H.congr_deriv ?_
  refine Finset.sum_congr rfl fun row _ => ?_
  rw [i1FourPhotonRational_outside h0 h1 h2 h3 h4 hi hx, i1FourPhotonLog, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold i1LastValue i1AffineAt
  ring

private theorem tendsto_i1FourPhotonOutside_zero {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4) :
    Tendsto (fun x => i1FourPhotonOutsidePrim y x - i1FourPhotonOutsidePrim y 0) atTop
      (𝓝 (i1FourPhotonOutsideEndpoint y)) := by
  have H := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun row _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun i _ =>
      (tendsto_i1MixedOutsideSum_sub_zero
        (i1LastAffine y (i1FourPhotonLogIndex row.succ i)).1
        (fun k => i1FourPhotonRoot y (i1FourOutsideRootIndex row k))
        (i1FourOutsideSimple y row) (i1FourOutsideDouble y row)
        (i1FourPhotonLogCoeff_pos h0 h1 h2 h3 h4 row.succ i).2
        (i1FourOutsideSimple_sum y row)).const_mul (i1FourPhotonLogSign i)
  apply H.congr
  intro x
  simp only [i1FourPhotonOutsidePrim, Finset.sum_sub_distrib, mul_sub]

/-- The four-term expression for the last-photon boundary. -/
@[expose] noncomputable def i1FourPhotonClosed (y : Fin 8 → ℝ) : ℝ :=
  i1FourPhotonCenteredEndpoint y+i1FourPhotonOutsideEndpoint y

/-- The last-photon slice is exactly the finite endpoint of the four-term formula. -/
theorem integral_Ioi_i1FourPhoton {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastRoot y))
    (hf : IntegrableOn (fun x => i1TwoPhotonKernel (Function.update y 7 x)) (Ioi (0 : ℝ))) :
    (∫ x in Ioi (0 : ℝ), i1TwoPhotonKernel (Function.update y 7 x)) = i1FourPhotonClosed y := by
  let G (x : ℝ) := i1FourPhotonCenteredDensity y x+
    ∑ row : Fin 3, i1FourPhotonRational y row.succ x*i1FourPhotonLog y row.succ x
  let F (x : ℝ) := (i1FourPhotonCenteredPrim y x - i1FourPhotonCenteredPrim y 0) +
    (i1FourPhotonOutsidePrim y x - i1FourPhotonOutsidePrim y 0)
  have hAE : (fun x => i1TwoPhotonKernel (Function.update y 7 x))
      =ᵐ[volume.restrict (Ioi 0)] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) (i1FourPhotonRoot y 8))] with x hx h'
    have hN : i1LastValue y 8 x ≠ 0 := by
      rw [i1FourPhotonFactor y 8 x (i1LastAffine_slope_pos h0 h1 h2 h3 h4 8 (by decide)).ne']
      exact mul_ne_zero (i1LastAffine_slope_pos h0 h1 h2 h3 h4 8 (by decide)).ne'
        (sub_ne_zero.mpr h')
    rw [i1TwoPhotonKernel_eq_fourAffine h0 h1 h2 h3 h4 hx hN, Fin.sum_univ_succ,
      ← i1FourPhoton_center_eq h0 h1 h2 h3 h4 hi (show 0 < x from hx).le h']
  obtain ⟨hp,hs,hm,hz,hl⟩ := i1FourPhoton_centerData h0 h1 h2 h3 h4
  have hv := i1FourPhotonRoot_neg h0 h1 h2 h3 h4 (i := 10) (by decide) (by decide)
  have hw := i1FourPhotonRoot_neg h0 h1 h2 h3 h4 (i := 11) (by decide) (by decide)
  have hD (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : HasDerivAt F (G x) x :=
    ((hasDerivAt_i1MixedCenteredSum hp hs hm hv hw hx).sub_const _).add
      ((hasDerivAt_i1FourPhotonOutsidePrim h0 h1 h2 h3 h4 hi hx).sub_const _)
  have ht : Tendsto F atTop (𝓝 (i1FourPhotonClosed y)) :=
    (tendsto_i1MixedCenteredSum_sub_zero hp hm hz hl).add
      (tendsto_i1FourPhotonOutside_zero h0 h1 h2 h3 h4)
  refine (integral_congr_ae hAE).trans ?_
  simpa only [F, sub_self, zero_add, sub_zero] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hD (hf.congr hAE) ht

end QED.ThreeLoopE
