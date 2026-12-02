/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7Wire
import QED.ThreeLoopE.SetEMastersI7Bounds
import QED.ThreeLoopD.SetDMastersI12Gamma
import QED.TwoLoop.UnitXGraphChengWuSet

/-!
# Analyticity of the finite dotted master I7

A polynomial estimate on the positive simplex supplies an integrable uniform
majorant. Holomorphic differentiation under the integral then gives analyticity.
-/

public section

open MeasureTheory Set Complex Filter Topology Real QED.ThreeLoopD QED.Polylog

namespace QED.ThreeLoopE

private def i7CoordsEquiv : (Fin 5 → ℝ) ≃ᵐ I4Coords :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
            ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ)))))))

private theorem measurePreserving_i7CoordsEquiv : MeasurePreserving i7CoordsEquiv := by
  unfold i7CoordsEquiv
  exact ((((MeasurePreserving.id volume).prod
    ((((MeasurePreserving.id volume).prod
      ((((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ => ℝ)))).comp
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)))).comp
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)))).comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0))

private theorem i7CoordsEquiv_apply (x : Fin 5 → ℝ) :
    i7CoordsEquiv x = (x 0, x 1, x 2, x 3, x 4) := by
  rfl

private theorem preimage_i4Dom :
    i7CoordsEquiv ⁻¹' i4Dom = QED.Integration.ChengWu.openSimplex 5 := by
  ext x
  simp [i7CoordsEquiv_apply, i4Dom, QED.Integration.ChengWu.mem_openSimplex,
    Fin.forall_fin_succ, Fin.sum_univ_succ, add_assoc, and_assoc]

private theorem measurableSet_i4Dom : MeasurableSet i4Dom := by
  unfold i4Dom
  simp only [Set.ofPred_and]
  exact (measurableSet_lt measurable_const (by fun_prop)).inter
    ((measurableSet_lt measurable_const (by fun_prop)).inter
      ((measurableSet_lt measurable_const (by fun_prop)).inter
        ((measurableSet_lt measurable_const (by fun_prop)).inter
          ((measurableSet_lt measurable_const (by fun_prop)).inter
            (measurableSet_lt (by fun_prop) measurable_const)))))

/-- The sixth coordinate obtained from the simplex constraint. -/
private def i7Last (x : I4Coords) : ℝ :=
  1 - (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2)

/-- The first Symanzik polynomial evaluated in the simplex chart. -/
private def i7SimplexU (x : I4Coords) : ℝ :=
  i7U x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i7Last x)

/-- The second Symanzik polynomial evaluated in the simplex chart. -/
private def i7SimplexF (x : I4Coords) : ℝ :=
  i7F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i7Last x)

private def i7Product (x : I4Coords) : ℝ :=
  x.1 * x.2.1 * x.2.2.1 * x.2.2.2.1 * x.2.2.2.2 * i7Last x



private theorem integrableOn_i7Product :
    IntegrableOn (fun x => i7Product x ^ (-(19 / 20) : ℝ)) i4Dom := by
  open QED.Integration Feynman TwoLoop ChengWu in
  have h := integrableOn_prod_simplexPoint_rpow (m := 5) Finset.univ
    (s := 19 / 20) (by norm_num) (by norm_num)
  have hset : QED.Integration.Feynman.simplexSet 5 =ᵐ[volume]
      QED.Integration.ChengWu.openSimplex 5 :=
    QED.Integration.ChengWu.simplexSet_ae_eq_openSimplex (0 : Fin 5)
  rw [IntegrableOn, Measure.restrict_congr_set hset] at h
  rw [← measurePreserving_i7CoordsEquiv.integrableOn_comp_preimage
    i7CoordsEquiv.measurableEmbedding, preimage_i4Dom]
  change IntegrableOn _ (QED.Integration.ChengWu.openSimplex 5) at h
  refine h.congr_fun (fun x hx => ?_) (preimage_i4Dom ▸
    i7CoordsEquiv.measurable measurableSet_i4Dom)
  open QED.Integration Feynman TwoLoop ChengWu in
  obtain ⟨hx, hs⟩ := mem_openSimplex.mp hx
  dsimp only [Function.comp_apply]
  rw [Fin.prod_univ_castSucc]
  simp only [simplexPoint_castSucc, simplexPoint_last, Fin.prod_univ_succ,
    Fin.sum_univ_succ, i7Product, i7Last, i7CoordsEquiv_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
  change x 0 + (x 1 + (x 2 + (x 3 + x 4))) < 1 at hs
  have hlast : 0 ≤ 1 - (x 0 + x 1 + x 2 + x 3 + x 4) := by linarith
  simp only [add_assoc] at hlast ⊢
  have h0 := (hx 0).le
  have h1 := (hx 1).le
  have h2 := (hx 2).le
  have h3 := (hx 3).le
  have h4 := (hx 4).le
  rw [Real.mul_rpow (by positivity) hlast, Real.mul_rpow (by positivity) h4,
    Real.mul_rpow (by positivity) h3, Real.mul_rpow (by positivity) h2,
    Real.mul_rpow h0 h1]
  ring_nf; rfl

private theorem i7_coordinates_pos {x : I4Coords} (hx : x ∈ i4Dom) :
    0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2 ∧
      0 < i7Last x := by
  obtain ⟨ha, hb, hc, hl, hm, hs⟩ := hx
  exact ⟨ha, hb, hc, hl, hm, sub_pos.mpr hs⟩

private theorem i7UF_pos {x : I4Coords} (hx : x ∈ i4Dom) :
    0 < i7SimplexU x ∧ 0 < i7SimplexF x := by
  obtain ⟨ha, hb, hc, hl, hm, hn⟩ := i7_coordinates_pos hx
  unfold i7SimplexU i7SimplexF i7U i7F
  exact ⟨by positivity, by positivity⟩

private noncomputable def i7Integrand (ε : ℂ) (x : I4Coords) : ℂ :=
  (x.1 : ℂ) * (i7SimplexU x : ℂ) ^ (-1 + 4 * ε) *
    (i7SimplexF x : ℂ) ^ (-1 - 3 * ε)

private theorem measurable_i7Integrand (ε : ℂ) : Measurable (i7Integrand ε) := by
  unfold i7Integrand i7SimplexU i7SimplexF i7Last i7U i7F
  fun_prop

private noncomputable def i7Majorant (x : I4Coords) : ℝ :=
  ((10000 : ℝ) * 6 ^ 7) * i7Product x ^ (-(19 / 20) : ℝ)

private theorem integrableOn_i7Majorant : IntegrableOn i7Majorant i4Dom :=
  integrableOn_i7Product.const_mul _

private theorem rpow_le_hundred_mul {u r s : ℝ} (hu : 0 < u) (hu' : u ≤ 100)
    (hlo : r ≤ s) (hhi : s - r ≤ 1) : u ^ s ≤ 100 * u ^ r := by
  have h : u ^ (s - r) ≤ 100 := by
    by_cases h1 : u ≤ 1
    · exact (Real.rpow_le_one hu.le h1 (by linarith)).trans (by norm_num)
    · calc
        _ ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hhi
        _ ≤ 100 := by simpa
  rw [show s = r + (s - r) by ring, Real.rpow_add hu, mul_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem i7_product_bounds {a b c l m n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : a + b + c + l + m + n = 1) :
    let p := a * b * c * l * m * n
    p ≤ 1 ∧ p ^ 2 ≤ i7U a b c l m n ∧ p ^ 2 ≤ i7F a b c l m n ∧
      i7U a b c l m n ≤ 100 ∧ i7F a b c l m n ≤ 100 := by
  dsimp only
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hl1 : l ≤ 1 := by linarith
  have hm1 : m ≤ 1 := by linarith
  have hn1 : n ≤ 1 := by linarith
  have hr : a * b * c * l ^ 2 * m ^ 2 * n ^ 2 ≤ 1 := calc
    _ ≤ (1 : ℝ) * 1 * 1 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 := by gcongr
    _ = _ := by norm_num
  have hU : a * b * c ≤ i7U a b c l m n := by
    unfold i7U
    have h : 0 ≤ a * b * l + a * b * m + a * b * n + a * c * l + a * c * m +
        a * l * n + a * m * n + b * c * l + b * l * m + b * l * n + c * l * m +
        l * m * n := by positivity
    linarith only [h]
  have hF : a ^ 2 * b * c ≤ i7F a b c l m n := by
    have h : 0 ≤ a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^ 2 * c * m + a ^
      2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n + a
      * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l + a *
      c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c * l * m
      + c ^ 2 * l * m := by positivity
    unfold i7F
    linarith only [h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ (1 : ℝ) * 1 * 1 * 1 * 1 * 1 := by gcongr
      _ = _ := by norm_num
  · calc
      _ = (a * b * c) * (a * b * c * l ^ 2 * m ^ 2 * n ^ 2) := by ring
      _ ≤ (a * b * c) * 1 := by gcongr
      _ ≤ _ := by simpa using hU
  · calc
      _ = (a ^ 2 * b * c) * (b * c * l ^ 2 * m ^ 2 * n ^ 2) := by ring
      _ ≤ (a ^ 2 * b * c) * 1 := by
        gcongr
        calc
          _ ≤ (1 : ℝ) * 1 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 := by gcongr
          _ = _ := by norm_num
      _ ≤ _ := by simpa using hF
  · calc
      _ ≤ i7U 1 1 1 1 1 1 := by unfold i7U; gcongr
      _ ≤ _ := by norm_num [i7U]
  · calc
      _ ≤ i7F 1 1 1 1 1 1 := by unfold i7F; gcongr
      _ ≤ _ := by norm_num [i7F]

private theorem i7_norm_integrand_le {ε : ℂ} (hε : ‖ε‖ < 1 / 1000)
    {x : I4Coords} (hx : x ∈ i4Dom) : ‖i7Integrand ε x‖ ≤ i7Majorant x := by
  obtain ⟨hu, hf⟩ := i7UF_pos hx
  obtain ⟨ha, hb, hc, hl, hm, hn⟩ := i7_coordinates_pos hx
  have hs : x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 + i7Last x = 1 := by
    unfold i7Last
    ring
  have hp : 0 < i7Product x := by unfold i7Product; positivity
  obtain ⟨hp1, hpu, hpf, hu1, hf1⟩ := i7_product_bounds ha hb hc hl hm hn hs
  change i7Product x ≤ 1 at hp1
  change i7Product x ^ 2 ≤ i7SimplexU x at hpu
  change i7Product x ^ 2 ≤ i7SimplexF x at hpf
  change i7SimplexU x ≤ 100 at hu1
  change i7SimplexF x ≤ 100 at hf1
  have hUF : (1 / 6 : ℝ) ^ 7 * x.1 * i7Product x ^ (9 / 10 : ℝ) ≤
      i7SimplexU x * i7SimplexF x := by
    apply le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity)
    rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (i7Product x ^ (9 / 10 : ℝ)),
      ← Real.rpow_mul hp.le]
    rw [← pow_mul, show 7 * 10 = 70 by decide,
      show (9 / 10 : ℝ) * (10 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
    exact i7UF_lower_pow ha hb hc hl hm hn hs
  have hbase : x.1 / (i7SimplexU x * i7SimplexF x) ≤
      6 ^ 7 * i7Product x ^ (-(9 / 10) : ℝ) := by
    rw [Real.rpow_neg hp.le]
    apply (div_le_iff₀ (mul_pos hu hf)).2
    have h := mul_le_mul_of_nonneg_left hUF
      (show 0 ≤ (6 : ℝ) ^ 7 * (i7Product x ^ (9 / 10 : ℝ))⁻¹ by positivity)
    convert h using 1
    field_simp [Real.rpow_ne_zero hp.le hp.ne']
  have hre := abs_le.mp ((abs_re_le_norm ε).trans hε.le)
  have hU := rpow_le_hundred_mul hu hu1 (r := -(4 / 1000)) (s := 4 * ε.re)
    (by linarith [hre.1]) (by linarith [hre.2])
  have hF := rpow_le_hundred_mul hf hf1 (r := -(3 / 1000)) (s := -3 * ε.re)
    (by linarith [hre.2]) (by linarith [hre.1])
  have hU' := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < i7Product x ^ 2) hpu
    (by norm_num : -(4 / 1000 : ℝ) ≤ 0)
  have hF' := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < i7Product x ^ 2) hpf
    (by norm_num : -(3 / 1000 : ℝ) ≤ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le] at hU' hF'
  have huB := hU.trans (mul_le_mul_of_nonneg_left hU' (by norm_num))
  have hfB := hF.trans (mul_le_mul_of_nonneg_left hF' (by norm_num))
  rw [i7Integrand, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    norm_cpow_eq_rpow_re_of_pos hu, norm_cpow_eq_rpow_re_of_pos hf]
  simp only [add_re, sub_re, mul_re, neg_re, one_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  rw [show -(1 : ℝ) - 3 * ε.re = -1 + -(3 * ε.re) by ring,
    Real.rpow_add hu, Real.rpow_add hf, Real.rpow_neg_one, Real.rpow_neg_one]
  calc
    _ = x.1 / (i7SimplexU x * i7SimplexF x) *
        (i7SimplexU x ^ (4 * ε.re) * i7SimplexF x ^ (-(3 * ε.re))) := by
      rw [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ (6 ^ 7 * i7Product x ^ (-(9 / 10) : ℝ)) *
        ((100 * i7Product x ^ ((2 : ℝ) * -(4 / 1000))) *
        (100 * i7Product x ^ ((2 : ℝ) * -(3 / 1000)))) := by
      apply mul_le_mul hbase (mul_le_mul ?_ ?_ (by positivity) (by positivity))
        (by positivity) (by positivity)
      · exact_mod_cast huB
      · simpa only [Nat.cast_ofNat, neg_mul] using hfB
    _ = (10000 * 6 ^ 7) * i7Product x ^ (-(457 / 500) : ℝ) := by
      rw [show -(457 / 500 : ℝ) = -(9 / 10) + ((2 : ℝ) * -(4 / 1000)) +
        ((2 : ℝ) * -(3 / 1000)) by norm_num, Real.rpow_add hp, Real.rpow_add hp]
      ring
    _ ≤ i7Majorant x := by
      unfold i7Majorant
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hp hp1 (by norm_num)) (by positivity)

private theorem i7_differentiableAt_integral {ε₀ : ℂ} (h0 : ‖ε₀‖ < 1 / 2000) :
    DifferentiableAt ℂ i7DotInt ε₀ := by
  change DifferentiableAt ℂ (fun ε => ∫ x in i4Dom, i7Integrand ε x) ε₀
  refine QED.DimReg.differentiableAt_integral_of_holomorphic (by norm_num : (0 : ℝ) < 1 / 2000)
    integrableOn_i7Majorant (fun ε _ => (measurable_i7Integrand ε).aestronglyMeasurable) ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_i4Dom fun x hx ε hε => ?_
    apply i7_norm_integrand_le _ hx
    have h := norm_sub_norm_le ε ε₀
    rw [Metric.mem_ball, dist_eq_norm] at hε
    linarith
  · refine ae_restrict_of_forall_mem measurableSet_i4Dom fun x hx ε _ => ?_
    obtain ⟨hu, hf⟩ := i7UF_pos hx
    apply DifferentiableAt.differentiableWithinAt
    unfold i7Integrand
    exact (((by fun_prop : DifferentiableAt ℂ (fun ε : ℂ => -1 + 4 * ε) ε).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hu.ne'))).const_mul _).mul
      ((by fun_prop : DifferentiableAt ℂ (fun ε : ℂ => -1 - 3 * ε) ε).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hf.ne')))

private theorem analyticAt_i7DotInt : AnalyticAt ℂ i7DotInt 0 := by
  refine DifferentiableOn.analyticAt (s := Metric.ball 0 (1 / 2000)) ?_
    (Metric.ball_mem_nhds _ (by norm_num))
  exact fun _ hε => (i7_differentiableAt_integral (by simpa using hε)).differentiableWithinAt

/-- Cancellation of the LR96 loop factors near zero. -/
theorem setEI7F_eq {ε : ℂ} (hε : ‖ε‖ < 1 / 8) :
    setEI7F ε = QED.ThreeLoopD.i12K0 ε * i7DotInt ε := by
  open QED.ThreeLoopD in
  have hG1 := Gamma_one_add_ne_zero (setDGamma_norm_mul_lt_one hε 1 (by norm_num))
  have hpi : (π : ℂ) ^ ε ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
  simp only [setEI7F, lr96I7Dot, QED.ThreeLoopD.lr96C, QED.DimReg.lr96LoopFactor_four_sub,
    QED.ThreeLoopD.i12K0, one_mul]
  field_simp

private noncomputable def i7GammaExponent (ε : ℂ) : ℂ :=
  ε ^ 2 * (i12PolyX0 (π : ℂ) (zeta3 : ℂ) (zeta5 : ℂ) ε + ε ^ 4 * i12V0 ε)

private theorem analyticAt_i7GammaExponent : AnalyticAt ℂ i7GammaExponent 0 := by
  have h3 := analyticAt_i12_logGammaRem 3
  have h1 := analyticAt_i12_logGammaRem 1
  unfold i7GammaExponent i12PolyX0 i12V0
  fun_prop

private theorem i7_eventually_gamma :
    QED.ThreeLoopD.i12K0 =ᶠ[𝓝 0] fun ε => exp (i7GammaExponent ε) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : 0 < (1 / 8 : ℝ))]
    with ε hε using i12K0_eq (by simpa using hε)

private theorem analyticAt_i7Gamma : AnalyticAt ℂ i12K0 0 :=
  (analyticAt_i7GammaExponent.cexp).congr i7_eventually_gamma.symm

/-- The finite dotted master is analytic at zero regulator. -/
theorem analyticAt_setEI7F : AnalyticAt ℂ setEI7F 0 := by
  refine (analyticAt_i7Gamma.mul analyticAt_i7DotInt).congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : 0 < (1 / 8 : ℝ))]
    with ε hε using (setEI7F_eq (by simpa using hε)).symm

private theorem i7_gamma_zero : i12K0 0 = 1 := by
  simp [i12K0, Complex.Gamma_one]

private theorem i7_gamma_deriv : HasDerivAt i12K0 0 0 := by
  apply i7_eventually_gamma.hasDerivAt_iff.mpr
  have h : HasDerivAt i7GammaExponent 0 0 := by
    have hq : AnalyticAt ℂ (fun ε : ℂ =>
        i12PolyX0 (π : ℂ) (zeta3 : ℂ) (zeta5 : ℂ) ε + ε ^ 4 * i12V0 ε) 0 := by
      have h3 := analyticAt_i12_logGammaRem 3
      have h1 := analyticAt_i12_logGammaRem 1
      unfold i12PolyX0 i12V0
      fun_prop
    have hid := hasDerivAt_id (0 : ℂ)
    change HasDerivAt (id ^ 2 * (fun ε : ℂ =>
      i12PolyX0 (π : ℂ) (zeta3 : ℂ) (zeta5 : ℂ) ε + ε ^ 4 * i12V0 ε)) 0 0
    simpa using (hid.pow 2).mul hq.differentiableAt.hasDerivAt
  simpa using h.cexp

/-- At zero the normalization factor is one. -/
theorem setEI7F_at_zero_eq_integral : setEI7F 0 = i7DotInt 0 := by
  rw [setEI7F_eq (by norm_num), i7_gamma_zero, one_mul]

/-- At first order the normalization factor contributes no derivative. -/
theorem deriv_setEI7F_at_zero_eq_integral : deriv setEI7F 0 = deriv i7DotInt 0 := by
  have h : setEI7F =ᶠ[𝓝 0] fun ε => i12K0 ε * i7DotInt ε := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : 0 < (1 / 8 : ℝ))]
      with ε hε using setEI7F_eq (by simpa using hε)
  rw [h.deriv_eq]
  change deriv (i12K0 * i7DotInt) 0 = _
  simpa [i7_gamma_zero] using
    (i7_gamma_deriv.mul analyticAt_i7DotInt.differentiableAt.hasDerivAt).deriv

/-- The regulator derivative of the logarithm of the dotted I7 density. -/
@[expose] noncomputable def i7LogWeight (x : I4Coords) : ℝ :=
  4 * Real.log (i7U x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x)) -
    3 * Real.log (i7F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x))

/-- The rational density at zero regulator. -/
@[expose] noncomputable def i7Density (x : I4Coords) : ℝ :=
  x.1 / (i7U x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x) *
    i7F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x))

private noncomputable def i7DerivIntegrand (k : ℕ) (ε : ℂ) (x : I4Coords) : ℂ :=
  i9KExp k (Real.log x.1 - Real.log (i7SimplexU x) - Real.log (i7SimplexF x))
    (i7LogWeight x) ε

private theorem i7_exp_log_density {x : I4Coords} (hx : x ∈ i4Dom) :
    Real.exp (Real.log x.1 - Real.log (i7SimplexU x) - Real.log (i7SimplexF x)) =
      i7Density x := by
  obtain ⟨hu, hf⟩ := i7UF_pos hx
  have ha := (i7_coordinates_pos hx).1
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hu, Real.exp_log hf]
  rw [div_div]
  rfl

private theorem i7DerivIntegrand_zero {x : I4Coords} (hx : x ∈ i4Dom) (ε : ℂ) :
    i7DerivIntegrand 0 ε x = i7Integrand ε x := by
  obtain ⟨hu, hf⟩ := i7UF_pos hx
  have ha := (i7_coordinates_pos hx).1
  unfold i7DerivIntegrand i9KExp i7Integrand i7LogWeight
  change _ = (x.1 : ℂ) * _ * _
  have hexp : (x.1 : ℂ) = exp (Real.log x.1 : ℂ) := by
    rw [← ofReal_exp, Real.exp_log ha]
  rw [i9_cpow_eq_exp hu, i9_cpow_eq_exp hf, pow_zero, one_mul,
    hexp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold i7SimplexU i7SimplexF i7Last i4Last
  push_cast
  ring

private theorem i7DerivIntegrand_at_zero {x : I4Coords} (hx : x ∈ i4Dom) (k : ℕ) :
    i7DerivIntegrand k 0 x = ((i7LogWeight x ^ k * i7Density x : ℝ) : ℂ) := by
  unfold i7DerivIntegrand i9KExp
  rw [zero_mul, add_zero, ← ofReal_exp, i7_exp_log_density hx]
  push_cast
  rfl

/-- The rational density and its product with one logarithmic weight are integrable. -/
theorem integrableOn_i7_moment {k : ℕ} (hk : k ≤ 1) :
    IntegrableOn (fun x => i7LogWeight x ^ k * i7Density x) i4Dom := by
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  apply (integrableOn_i7Majorant.div_const ((1 / 3000 : ℝ) ^ k)).mono'
  · have hm : Measurable (fun x => i7LogWeight x ^ k * i7Density x) := by
      unfold i7Density i7LogWeight i4Last i7U i7F
      fun_prop
    exact hm.aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_i4Dom fun x hx => ?_
    have h := norm_le_of_hasDerivAt_chain (D := fun k e => i7DerivIntegrand k e x)
      (R := 1 / 1000) (ρ := 1 / 3000) (C := i7Majorant x) (by norm_num)
      (fun k ε => hasDerivAt_i9KExp k _ _ ε)
      (fun ε hε => by rw [i7DerivIntegrand_zero hx]; exact i7_norm_integrand_le hε hx)
      k 0 (by simp; linarith)
    simpa only [i7DerivIntegrand_at_zero hx, Complex.norm_real] using h

/-- Regulator derivatives are integrals of powers of the logarithmic weight against the
zero-regulator density. -/
theorem iteratedDeriv_i7DotInt {k : ℕ} (hk : k ≤ 1) :
    iteratedDeriv k i7DotInt 0 =
      ((∫ x in i4Dom, i7LogWeight x ^ k * i7Density x : ℝ) : ℂ) := by
  have e : i7DotInt = fun ε => ∫ x in i4Dom, i7DerivIntegrand 0 ε x := funext fun ε =>
    setIntegral_congr_fun measurableSet_i4Dom fun x hx => (i7DerivIntegrand_zero hx ε).symm
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  rw [e, iteratedDeriv_integral_of_chain
    (D := i7DerivIntegrand) (R := 1 / 1000) (ρ := 1 / 3000) (b := i7Majorant)
    (by norm_num) (Filter.Eventually.of_forall fun x k ε => hasDerivAt_i9KExp k _ _ ε)
    (ae_restrict_of_forall_mem measurableSet_i4Dom fun x hx ε hε => by
      rw [i7DerivIntegrand_zero hx]; exact i7_norm_integrand_le hε hx)
    integrableOn_i7Majorant (fun k ε => by
      have hm : Measurable (i7DerivIntegrand k ε) := by
        unfold i7DerivIntegrand i9KExp i7LogWeight i7SimplexU i7SimplexF i7Last i4Last i7U i7F
        fun_prop
      exact hm.aestronglyMeasurable) k 0 (by simp; linarith),
    ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_i4Dom fun x hx => i7DerivIntegrand_at_zero hx k

end QED.ThreeLoopE
