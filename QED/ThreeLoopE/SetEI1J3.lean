/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1J3Def
public import QED.ThreeLoopE.SetEMastersI1UnitElectronPeriod
public import QED.ThreeLoopE.SetEMastersI1FourPhysical
import QED.ThreeLoopE.SetEI1J3Coeff
import QED.ThreeLoopE.SetEI1J3Moments

/-!
# The first set (e) master as an integral of the closed density J₃

The four-term photon endpoint equals `i1J3` at every point of the positive orthant off the two
collision loci `δ = 0` and `y₀y₄ = y₁y₃`. Both loci are null sets, so `J₃` is integrable on the
orthant in the gauge `y₂ = 1` and `i1PInt 0 = -∫ J₃`.
-/

public section

open MeasureTheory Set Real
open QED.TwoLoop.UnitXClose (dilogI)
open scoped BigOperators

namespace QED.ThreeLoopE

private noncomputable def i1J3M (y : Fin 8 → ℝ) (P i : Fin 14) : ℝ :=
  i1J3SimpleMoment (i1LastAffine y i).2 (i1LastAffine y i).1 (i1J3Ratio y P)

private theorem i1J3T_eq (y : Fin 8 → ℝ) {P Q : Fin 14} (hP : i1J3Ratio y P ≠ 0)
    (hQ : i1J3Ratio y Q ≠ 0) (i : Fin 14) : i1J3T y P Q i = i1J3M y P i - i1J3M y Q i := by
  rw [i1J3T, log_div hQ hP]
  simp only [i1J3M, i1J3SimpleMoment, i1J3Ratio]
  ring

private theorem i1J3_root (y : Fin 8 → ℝ) (i : Fin 14) :
    i1FourPhotonRoot y i = -i1J3Ratio y i := by
  rw [i1FourPhotonRoot, i1J3Ratio, neg_div]

private theorem i1J3Ratio_pos {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    {i : Fin 14} (h8 : i ≠ 8) (h5 : i ≠ 5) : 0 < i1J3Ratio y i :=
  div_pos (i1LastAffine_intercept_pos h0 h1 h2 h3 h4 i h8)
    (i1LastAffine_slope_pos h0 h1 h2 h3 h4 i h5)

private theorem i1J3_outsideMoment {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    {P i : Fin 14} (h8 : P ≠ 8) (h5 : P ≠ 5) (hi : i ≠ 8) (a b : ℝ)
    (hb : b ≠ 0 → i1FourPhotonCross y P i ≠ 0) :
    i1LastPoleMoment (i1LastAffine y i).2 (i1LastAffine y i).1 (i1FourPhotonRoot y P) a b =
      a * (i1J3M y P i - i1J3Baseline (i1LastAffine y i).2 (i1LastAffine y i).1) +
        b * i1J3N y P i := by
  have hs := (i1LastAffine_slope_pos h0 h1 h2 h3 h4 P h5).ne'
  rw [i1J3_root]
  refine i1LastPoleMoment_eq_i1J3 (i1LastAffine_slope_nonneg h0 h1 h2 h3 h4 i)
    (i1LastAffine_intercept_pos h0 h1 h2 h3 h4 i hi) (i1J3Ratio_pos h0 h1 h2 h3 h4 h8 h5)
    a b fun hb' he => hb hb' ?_
  unfold i1J3Ratio at he
  unfold i1FourPhotonCross
  field_simp at he
  linarith

private theorem i1J3_centered {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (h8 : i1J3Ratio y 8 ≠ 0) :
    let a := i1FourDeterminantSimple y 0 8 10 11
    let c := i1FourDeterminantSimple y 0 8 11 10
    i1FourPhotonCenteredEndpoint y = ∑ i, i1LastEdgeSigns i *
      (-(a + c) * i1J3M y 8 (i1LastEdgeIndex i) + a * i1J3M y 10 (i1LastEdgeIndex i) +
        c * i1J3M y 11 (i1LastEdgeIndex i) +
        i1FourDeterminantDouble y 0 8 10 11 * i1J3N y 8 (i1LastEdgeIndex i)) := by
  dsimp only
  set a := i1FourDeterminantSimple y 0 8 10 11
  set c := i1FourDeterminantSimple y 0 8 11 10
  set b := i1FourDeterminantDouble y 0 8 10 11
  set R := i1J3Ratio y 8
  let q (i : Fin 4) := i1LastEdgeOffset y i + i1LastEdgeSlope y i * -R
  have hr : i1LastEdgeRoot y 0 = -R := i1J3_root y 8
  have hv (i : Fin 4) : i1LastValue y (i1LastEdgeIndex i) (i1LastEdgeRoot y 0) = q i := by
    rw [hr]
    exact add_comm _ _
  have hq (i : Fin 4) : 0 < q i := hv i ▸ i1LastEdge_atRoot_pos h0 h1 h2 h3 h4 i
  obtain ⟨hz, hl⟩ := i1LastEdgeLog_vanish h0 h1 h2 h3 h4
  simp only [hv] at hz hl
  have hi8 (i : Fin 4) : i1LastEdgeIndex i ≠ 8 := by fin_cases i <;> decide
  have hi5 (i : Fin 4) : i1LastEdgeIndex i ≠ 5 := by fin_cases i <;> decide
  have H (i : Fin 4) :
      i1LastCenteredMoment (i1LastEdgeSlope y i) (i1LastEdgeOffset y i) (i1FourPhotonRoot y 8)
          (-(a + c)) b +
        i1LastPoleMoment (i1LastEdgeSlope y i) (i1LastEdgeOffset y i) (i1FourPhotonRoot y 10) a 0 +
        i1LastPoleMoment (i1LastEdgeSlope y i) (i1LastEdgeOffset y i) (i1FourPhotonRoot y 11) c 0 =
      (-(a + c) * i1J3M y 8 (i1LastEdgeIndex i) + a * i1J3M y 10 (i1LastEdgeIndex i) +
        c * i1J3M y 11 (i1LastEdgeIndex i) + b * i1J3N y 8 (i1LastEdgeIndex i)) +
      (-(a + c) * log R - b / R) * log (q i) +
        b * log R * ((i1LastAffine y (i1LastEdgeIndex i)).2 / q i) := by
    have H8 := i1LastCenteredMoment_eq_i1J3 (i1LastAffine_slope_pos h0 h1 h2 h3 h4 _ (hi5 i))
      (i1LastAffine_intercept_pos h0 h1 h2 h3 h4 _ (hi8 i)) h8 (hq i) (-(a + c)) b
    have H10 := i1J3_outsideMoment h0 h1 h2 h3 h4 (P := 10) (by decide) (by decide) (hi8 i) a 0
      (fun h => (h rfl).elim)
    have H11 := i1J3_outsideMoment h0 h1 h2 h3 h4 (P := 11) (by decide) (by decide) (hi8 i) c 0
      (fun h => (h rfl).elim)
    rw [i1J3_root y 8]
    unfold i1LastEdgeSlope i1LastEdgeOffset
    rw [H8, H10, H11]
    simp only [i1J3M, i1J3N, i1J3DoubleMoment, i1J3Ratio, q, R, i1LastEdgeOffset, i1LastEdgeSlope]
    ring
  refine (Finset.sum_congr rfl fun i _ => congrArg (i1LastEdgeSigns i * ·) (H i)).trans ?_
  have h1' : ∑ i, i1LastEdgeSigns i * ((-(a + c) * log R - b / R) * log (q i)) = 0 := by
    simp_rw [mul_left_comm (i1LastEdgeSigns _), ← Finset.mul_sum, hz, mul_zero]
  have h2' : ∑ i, i1LastEdgeSigns i *
      (b * log R * ((i1LastAffine y (i1LastEdgeIndex i)).2 / q i)) = 0 := by
    simp_rw [mul_left_comm (i1LastEdgeSigns _), ← Finset.mul_sum, hl, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib] at h1' h2' ⊢
  rw [h1', h2', add_zero, add_zero]

private theorem i1J3_outside {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hB : i1LastCollisionB y ≠ 0) :
    i1FourPhotonOutsideEndpoint y = ∑ row : Fin 3, ∑ i : Fin 4, i1FourPhotonLogSign i *
      ((∑ k, i1FourOutsideSimple y row k *
        i1J3M y (i1FourOutsideRootIndex row k) (i1FourPhotonLogIndex row.succ i)) +
        i1FourOutsideDouble y row 0 *
          i1J3N y (i1J3Pole row.succ) (i1FourPhotonLogIndex row.succ i)) := by
  unfold i1FourPhotonOutsideEndpoint
  refine Finset.sum_congr rfl fun row _ => Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  congr 1
  have hP : i1FourOutsideRootIndex row 0 = i1J3Pole row.succ := by fin_cases row <;> rfl
  have hd (k : Fin 3) (hk : k ≠ 0) : i1FourOutsideDouble y row k = 0 := by
    fin_cases k
    · exact (hk rfl).elim
    all_goals fin_cases row <;> rfl
  have H (k : Fin 3) := i1J3_outsideMoment h0 h1 h2 h3 h4
    (P := i1FourOutsideRootIndex row k) (i := i1FourPhotonLogIndex row.succ i)
    (by fin_cases row <;> fin_cases k <;> decide) (by fin_cases row <;> fin_cases k <;> decide)
    (by fin_cases row <;> fin_cases i <;> decide)
    (i1FourOutsideSimple y row k) (i1FourOutsideDouble y row k) (fun hb => by
      have hk : k = 0 := by_contra fun hk => hb (hd k hk)
      rw [hk, hP]
      exact i1J3_cross_ne_zero h0 h1 h2 h3 h4 hB row i)
  simp_rw [H]
  have hs := i1FourOutsideSimple_sum y row
  rw [Fin.sum_univ_three] at hs
  simp only [Fin.sum_univ_three, hd 1 (by decide), hd 2 (by decide), hP]
  linear_combination -(i1J3Baseline (i1LastAffine y (i1FourPhotonLogIndex row.succ i)).2
    (i1LastAffine y (i1FourPhotonLogIndex row.succ i)).1) * hs

/-- The four-term photon endpoint is `J₃` at every point off the two collision loci. -/
theorem i1FourPhotonClosed_eq_i1J3 {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hA : i1LastCollisionA y ≠ 0) (hB : i1LastCollisionB y ≠ 0) :
    i1FourPhotonClosed y = i1J3 y := by
  have h8 : i1J3Ratio y 8 ≠ 0 := by
    refine div_ne_zero ?_ (i1LastAffine_slope_pos h0 h1 h2 h3 h4 8 (by decide)).ne'
    rw [i1J3_intercept_eight]
    exact neg_ne_zero.mpr (mul_ne_zero h2.ne' hB)
  have hr {i : Fin 14} (h : i ≠ 8) (h' : i ≠ 5) := (i1J3Ratio_pos h0 h1 h2 h3 h4 h h').ne'
  have h9 := hr (i := 9) (by decide) (by decide)
  have h10 := hr (i := 10) (by decide) (by decide)
  have h11 := hr (i := 11) (by decide) (by decide)
  have h12 := hr (i := 12) (by decide) (by decide)
  have h13 := hr (i := 13) (by decide) (by decide)
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := i1J3_simple h0 h1 h2 h3 h4 hA
  obtain ⟨d0, d1, d2, d3⟩ := i1J3_double h0 h1 h2 h3 h4 hA
  rw [i1FourPhotonClosed, i1J3_centered h0 h1 h2 h3 h4 h8, i1J3_outside h0 h1 h2 h3 h4 hB, i1J3,
    i1J3GBeta, i1J3GAlpha]
  simp only [i1J3T_eq y h10 h8, i1J3T_eq y h8 h13, i1J3T_eq y h9 h10, i1J3T_eq y h9 h13,
    i1J3T_eq y h8 h11, i1J3T_eq y h8 h12, i1J3T_eq y h11 h9, i1J3T_eq y h12 h9]
  simp only [i1FourOutsideSimple, i1FourOutsideDouble, s1, s2, s3, s4, s5, s6, d0, d1, d2, d3]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, i1LastEdgeSigns, i1LastEdgeIndex,
    i1FourPhotonLogSign, i1FourPhotonLogIndex, i1FourOutsideRootIndex, i1J3Pole,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl, Matrix.cons_val]
  generalize i1J3Alpha y - i1J3Beta y = δ
  ring

/-- The grouped last-photon density is `J₃` almost everywhere in the gauge `y₂ = 1`. -/
theorem ae_i1LastPhotonGrouped_eq_i1J3 :
    (fun z => i1LastPhotonGrouped (i1UnitElectronSection z)) =ᵐ[
      volume.restrict (i1PositiveOrthant 4)] fun z => i1J3 (i1UnitElectronSection z) := by
  filter_upwards [ae_i1UnitFourPhoton_eq_grouped, ae_i1UnitPhotonSlice,
    ae_restrict_mem (measurableSet_i1PositiveOrthant 4)] with z he h hz
  exact he.symm.trans (i1FourPhotonClosed_eq_i1J3 (hz 0) (hz 1) zero_lt_one (hz 2) (hz 3)
    h.2.1 h.2.2)

/-- The closed density `J₃` is integrable on the positive orthant in the gauge `y₂ = 1`. -/
theorem integrableOn_i1J3 :
    IntegrableOn (fun z => i1J3 (i1UnitElectronSection z)) (i1PositiveOrthant 4) :=
  integrableOn_i1UnitElectronPeriod.congr ae_i1LastPhotonGrouped_eq_i1J3

/-- The first set (e) master at zero regulator is `-∫ J₃`, the integral over
`y₀, y₁, y₃, y₄ > 0` with `y₂ = 1`, where, with `α = y₀y₂+y₀y₃+y₁y₃`, `β = y₁y₃+y₁y₄+y₂y₄`,

`J₃ = y₂/(2(α-β)) (G_β/β² + G_α/α²) + ∑_row d_row ∑_i ± [log a_i/r_P + log |r_P/r_i|/(r_P-r_i)]`.

The terms `G_β`, `G_α` are signed sums of eight
`T(P,Q;i) = log a_i log |r_Q/r_P| + Re Li₂(1-r_P/r_i) - Re Li₂(1-r_Q/r_i)` each; see `i1J3`. -/
theorem i1PInt_zero_eq_neg_integral_i1J3 :
    i1PInt 0 =
      -((∫ z in i1PositiveOrthant 4, i1J3 (i1UnitElectronSection z) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_unitElectronPeriod, integral_congr_ae ae_i1LastPhotonGrouped_eq_i1J3]

end QED.ThreeLoopE
