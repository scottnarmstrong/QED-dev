/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1Bounds
import QED.DimReg.CubeMellin
import QED.Integration.ChengWu
import QED.Integration.SymanzikIntegrability

/-!
# Analyticity of the triple-cross period

The chart bounds at zero and the lower bounds for the Symanzik polynomials give
an integrable product of simplex coordinate powers on a disk about zero regulator.
The boundary of the simplex is null.
-/

public section

open MeasureTheory Set Complex Filter Topology
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.ChengWu (openSimplex simplexSet_ae_eq_openSimplex)

namespace QED.ThreeLoopE

private noncomputable def i1Integrand (ε : ℂ) (x : Fin 7 → ℝ) : ℂ :=
  -(i1Q (simplexPoint x) : ℂ) * (i1U (simplexPoint x) : ℂ) ^ (-1 + 4 * ε) *
    (i1F (simplexPoint x) : ℂ) ^ (-2 - 3 * ε)

private theorem measurable_i1Integrand (ε : ℂ) : Measurable (i1Integrand ε) := by
  have h (i : Fin 8) : Measurable fun x : Fin 7 → ℝ => simplexPoint x i :=
    (QED.Integration.TwoLoop.continuous_simplexPoint i).measurable
  unfold i1Integrand i1U i1F i1Q
  fun_prop

private theorem i1Simplex_coordinates {x : Fin 7 → ℝ} (hx : x ∈ openSimplex 7) :
    (∀ i, 0 < simplexPoint x i) ∧ (∑ i, simplexPoint x i) = 1 := by
  obtain ⟨hx0, hxs⟩ := QED.Integration.ChengWu.mem_openSimplex.mp hx
  have hx' : x ∈ simplexSet 7 :=
    (QED.Integration.SimplexMerge.mem_simplexSet_iff_le (by decide : 0 < 7) x).mpr
      ⟨fun i => (hx0 i).le, hxs.le⟩
  refine ⟨fun i => ?_, (simplexPoint_mem_stdSimplex hx').2⟩
  induction i using Fin.lastCases with
  | last => simpa only [QED.Integration.TwoLoop.simplexPoint_last] using sub_pos.mpr hxs
  | cast i => simpa only [QED.Integration.TwoLoop.simplexPoint_castSucc] using hx0 i

private theorem i1UF_le_twoHundred {y : Fin 8 → ℝ} (hy : ∀ i, 0 < y i)
    (hy1 : ∀ i, y i ≤ 1) : i1U y ≤ 200 ∧ i1F y ≤ 200 := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have h3 := hy 3
  have h4 := hy 4
  have h5 := hy 5
  have h6 := hy 6
  have h7 := hy 7
  constructor
  · calc
      _ ≤ i1U (fun _ => 1) := by unfold i1U; gcongr <;> apply hy1
      _ ≤ _ := by norm_num [i1U]
  · calc
      _ ≤ i1F (fun _ => 1) := by unfold i1F; gcongr <;> apply hy1
      _ ≤ _ := by norm_num [i1F]

private theorem i1Regulator_rpow_le {p w a : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hw : p ^ 2 ≤ w) (hw200 : w ≤ 200) (ha : |a| ≤ 1 / 1000) :
    w ^ a ≤ 200 * p ^ (-(1 / 500) : ℝ) := by
  have hw0 : 0 < w := (pow_pos hp _).trans_le hw
  have hr : 1 ≤ p ^ (-(1 / 500) : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hp hp1
      (show -(1 / 500 : ℝ) ≤ 0 by norm_num)
  by_cases h : 0 ≤ a
  · have h1 : a ≤ 1 := (abs_le.mp ha).2.trans (by norm_num)
    calc
      _ ≤ (200 : ℝ) ^ a := Real.rpow_le_rpow hw0.le hw200 h
      _ ≤ (200 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ ≤ _ := by rw [Real.rpow_one]; exact le_mul_of_one_le_right (by norm_num) hr
  · calc
      _ ≤ (p ^ 2) ^ a := Real.rpow_le_rpow_of_nonpos (pow_pos hp _) hw (le_of_not_ge h)
      _ = p ^ (2 * a) := by rw [← Real.rpow_natCast_mul hp.le]; norm_num
      _ ≤ p ^ (-(1 / 500) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hp hp1
        (by linarith [(abs_le.mp ha).1])
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

private theorem i1Prod_rpow (y : Fin 8 → ℝ) (hy : ∀ i, 0 < y i)
    (s : Finset (Fin 8)) (r : ℝ) : (∏ i ∈ s, y i) ^ r = ∏ i ∈ s, y i ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hy i).le (Finset.prod_nonneg fun j _ => (hy j).le), ih]

private noncomputable def i1Majorant (x : Fin 7 → ℝ) : ℝ :=
  (11 * 8 ^ (11 : ℕ) * 200 ^ (2 : ℕ)) *
    ∏ i : Fin 8, simplexPoint x i ^ (-(19 / 20) : ℝ)

private theorem integrableOn_i1Majorant : IntegrableOn i1Majorant (simplexSet 7) :=
  (QED.Integration.TwoLoop.integrableOn_prod_simplexPoint_rpow (m := 7) Finset.univ
    (s := 19 / 20) (by norm_num) (by norm_num)).const_mul _

private theorem norm_i1Integrand_eq (ε : ℂ) {x : Fin 7 → ℝ} (hx : x ∈ openSimplex 7) :
    ‖i1Integrand ε x‖ =
      (|i1Q (simplexPoint x)| / (i1U (simplexPoint x) * i1F (simplexPoint x) ^ 2)) *
        i1U (simplexPoint x) ^ (4 * ε.re) * i1F (simplexPoint x) ^ (-3 * ε.re) := by
  obtain ⟨hu, hf⟩ := i1UF_pos (i1Simplex_coordinates hx).1
  rw [i1Integrand, norm_mul, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
    norm_cpow_eq_rpow_re_of_pos hu, norm_cpow_eq_rpow_re_of_pos hf]
  have hU : (-1 + 4 * ε).re = -1 + 4 * ε.re := by simp
  have hF : (-2 - 3 * ε).re = -2 + -3 * ε.re := by simp [sub_eq_add_neg]
  rw [hU, hF, Real.rpow_add hu, Real.rpow_add hf, Real.rpow_neg_one,
    show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hf.le, Real.rpow_natCast,
    div_eq_mul_inv, mul_inv]
  ring

private theorem norm_i1Integrand_le {ε : ℂ} (hε : ‖ε‖ < 1 / 10000)
    {x : Fin 7 → ℝ} (hx : x ∈ openSimplex 7) : ‖i1Integrand ε x‖ ≤ i1Majorant x := by
  let y := simplexPoint x
  let p := ∏ i, y i
  obtain ⟨hy, hs⟩ := i1Simplex_coordinates hx
  have hy1 (i : Fin 8) : y i ≤ 1 := hs ▸
    Finset.single_le_sum (f := y) (fun j _ => (hy j).le) (Finset.mem_univ _)
  have hp : 0 < p := Finset.prod_pos fun i _ => hy i
  have hp1 : p ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hy i).le) fun i _ => hy1 i
  obtain ⟨hu, hf⟩ := i1UF_pos hy
  obtain ⟨hpu, hpf⟩ := i1Product_sq_le_UF hy hy1
  obtain ⟨hui, hfi⟩ := i1UF_le_twoHundred hy hy1
  have hb := abs_i1Q_div_le hy hs
  have hre := abs_le.mp ((abs_re_le_norm ε).trans hε.le)
  have hreU : |4 * ε.re| ≤ 1 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hreF : |-3 * ε.re| ≤ 1 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [norm_i1Integrand_eq ε hx]
  calc
    _ ≤ ((11 * 8 ^ (11 : ℕ)) * p ^ (-(15 / 16) : ℝ)) *
        (200 * p ^ (-(1 / 500) : ℝ)) * (200 * p ^ (-(1 / 500) : ℝ)) := by
      exact mul_le_mul
        (mul_le_mul hb (i1Regulator_rpow_le hp hp1 hpu hui hreU)
          (Real.rpow_nonneg hu.le _) (by positivity))
        (i1Regulator_rpow_le hp hp1 hpf hfi hreF) (Real.rpow_nonneg hf.le _) (by positivity)
    _ = (11 * 8 ^ (11 : ℕ) * 200 ^ (2 : ℕ)) * p ^ (-(1883 / 2000) : ℝ) := by
      rw [show -(1883 / 2000 : ℝ) = (-(15 / 16) + -(1 / 500)) + -(1 / 500) by norm_num,
        Real.rpow_add hp, Real.rpow_add hp]
      ring
    _ ≤ (11 * 8 ^ (11 : ℕ) * 200 ^ (2 : ℕ)) * p ^ (-(19 / 20) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hp1 (by norm_num))
        (by norm_num)
    _ = i1Majorant x := by rw [i1Majorant, i1Prod_rpow y hy Finset.univ]

private theorem ae_i1OpenSimplex : ∀ᵐ x ∂volume.restrict (simplexSet 7), x ∈ openSimplex 7 := by
  rw [Measure.restrict_congr_set (simplexSet_ae_eq_openSimplex (0 : Fin 7))]
  apply ae_restrict_mem
  have hopen : openSimplex 7 =
      {x : Fin 7 → ℝ | ∀ i, 0 < x i} ∩ {x | ∑ i, x i < 1} := by
    ext x
    exact QED.Integration.ChengWu.mem_openSimplex
  rw [hopen]
  have hpos : {x : Fin 7 → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin 7, {x | 0 < x i} := by
    ext x
    simp
  rw [hpos]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
    |>.inter (measurableSet_lt (by fun_prop) measurable_const)

/-- The regulator integrand is absolutely integrable throughout a disk about zero. -/
theorem integrableOn_i1PIntIntegrand {ε : ℂ} (hε : ‖ε‖ < 1 / 10000) :
    IntegrableOn (fun x : Fin 7 → ℝ =>
      -(i1Q (simplexPoint x) : ℂ) * (i1U (simplexPoint x) : ℂ) ^ (-1 + 4 * ε) *
        (i1F (simplexPoint x) : ℂ) ^ (-2 - 3 * ε)) (simplexSet 7) :=
  integrableOn_i1Majorant.mono' (measurable_i1Integrand ε).aestronglyMeasurable
    (ae_i1OpenSimplex.mono fun _ hx => norm_i1Integrand_le hε hx)

private theorem differentiableAt_i1PInt {ε₀ : ℂ} (h0 : ‖ε₀‖ < 1 / 20000) :
    DifferentiableAt ℂ i1PInt ε₀ := by
  change DifferentiableAt ℂ (fun ε => ∫ x in simplexSet 7, i1Integrand ε x) ε₀
  refine QED.DimReg.differentiableAt_integral_of_holomorphic (by norm_num : (0 : ℝ) < 1 / 20000)
    integrableOn_i1Majorant (fun ε _ => (measurable_i1Integrand ε).aestronglyMeasurable) ?_ ?_
  · refine ae_i1OpenSimplex.mono fun x hx ε hε => norm_i1Integrand_le ?_ hx
    have h := norm_sub_norm_le ε ε₀
    rw [Metric.mem_ball, dist_eq_norm] at hε
    linarith
  · refine ae_i1OpenSimplex.mono fun x hx ε _ => DifferentiableAt.differentiableWithinAt ?_
    obtain ⟨hu, hf⟩ := i1UF_pos (i1Simplex_coordinates hx).1
    unfold i1Integrand
    exact (((by fun_prop : DifferentiableAt ℂ (fun ε : ℂ => -1 + 4 * ε) ε).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hu.ne'))).const_mul _).mul
      ((by fun_prop : DifferentiableAt ℂ (fun ε : ℂ => -2 - 3 * ε) ε).const_cpow
        (Or.inl (ofReal_ne_zero.mpr hf.ne')))

/-- The projective integral of the triple cross is analytic at zero regulator. -/
theorem analyticAt_i1PInt : AnalyticAt ℂ i1PInt 0 := by
  refine DifferentiableOn.analyticAt (s := Metric.ball 0 (1 / 20000)) ?_
    (Metric.ball_mem_nhds _ (by norm_num))
  exact fun _ hε => (differentiableAt_i1PInt (by simpa using hε)).differentiableWithinAt

end QED.ThreeLoopE
