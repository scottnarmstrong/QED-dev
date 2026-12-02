/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6Bounds
import Mathlib.Analysis.Complex.Liouville
import QED.Integration.ChengWu
import QED.ThreeLoopD.SetDMastersI3FAnalytic
import QED.TwoLoop.UnitXGraphChengWuSet

/-!
# Analyticity of the dotted set (e) master

The simplex weight is dominated on a disk by a negative power of the
product of the six simplex coordinates.
-/

public section

open MeasureTheory Set Complex Filter Topology Real

namespace QED.ThreeLoopE

open QED.ThreeLoopD

private def i6CoordsEquiv : (Fin 5 → ℝ) ≃ᵐ I4Coords :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
            ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ)))))))

private theorem measurePreserving_i6CoordsEquiv : MeasurePreserving i6CoordsEquiv := by
  unfold i6CoordsEquiv
  exact ((((MeasurePreserving.id volume).prod
    ((((MeasurePreserving.id volume).prod
      ((((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ => ℝ)))).comp
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)))).comp
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)))).comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0))

private theorem i6CoordsEquiv_apply (x : Fin 5 → ℝ) :
    i6CoordsEquiv x = (x 0, x 1, x 2, x 3, x 4) := by
  rfl

private theorem i6_preimage_dom :
    i6CoordsEquiv ⁻¹' i4Dom = QED.Integration.ChengWu.openSimplex 5 := by
  ext x
  simp [i6CoordsEquiv_apply, i4Dom, QED.Integration.ChengWu.mem_openSimplex,
    Fin.forall_fin_succ, Fin.sum_univ_succ, add_assoc, and_assoc]

private theorem i6_measurableSet_dom : MeasurableSet i4Dom := by
  unfold i4Dom
  simp only [Set.ofPred_and]
  exact (measurableSet_lt measurable_const (by fun_prop)).inter
    ((measurableSet_lt measurable_const (by fun_prop)).inter
      ((measurableSet_lt measurable_const (by fun_prop)).inter
        ((measurableSet_lt measurable_const (by fun_prop)).inter
          ((measurableSet_lt measurable_const (by fun_prop)).inter
            (measurableSet_lt (by fun_prop) measurable_const)))))

private def i6Product (x : I4Coords) : ℝ :=
  x.1 * x.2.1 * x.2.2.1 * x.2.2.2.1 * x.2.2.2.2 * i4Last x


private theorem integrableOn_i6Product :
    IntegrableOn (fun x => i6Product x ^ (-(49 / 50) : ℝ)) i4Dom := by
  open QED.Integration Feynman TwoLoop ChengWu in
  have h := integrableOn_prod_simplexPoint_rpow (m := 5) Finset.univ
    (s := 49 / 50) (by norm_num) (by norm_num)
  have hset : QED.Integration.Feynman.simplexSet 5 =ᵐ[volume]
      QED.Integration.ChengWu.openSimplex 5 :=
    QED.Integration.ChengWu.simplexSet_ae_eq_openSimplex (0 : Fin 5)
  rw [IntegrableOn, Measure.restrict_congr_set hset] at h
  rw [← measurePreserving_i6CoordsEquiv.integrableOn_comp_preimage
    i6CoordsEquiv.measurableEmbedding, i6_preimage_dom]
  change IntegrableOn _ (QED.Integration.ChengWu.openSimplex 5) at h
  refine h.congr_fun (fun x hx => ?_) (i6_preimage_dom ▸
    i6CoordsEquiv.measurable i6_measurableSet_dom)
  open QED.Integration Feynman TwoLoop ChengWu in
  obtain ⟨hx, hs⟩ := mem_openSimplex.mp hx
  dsimp only [Function.comp_apply]
  rw [Fin.prod_univ_castSucc]
  simp only [simplexPoint_castSucc, simplexPoint_last, Fin.prod_univ_succ,
    Fin.sum_univ_succ, i6Product, i4Last, i6CoordsEquiv_apply]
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

private theorem i6_rpow_le_hundred_mul {u r s : ℝ} (hu : 0 < u) (hu' : u ≤ 100)
    (hlo : r ≤ s) (hhi : s - r ≤ 1) : u ^ s ≤ 100 * u ^ r := by
  have h : u ^ (s - r) ≤ 100 := by
    by_cases h1 : u ≤ 1
    · exact (Real.rpow_le_one hu.le h1 (by linarith)).trans (by norm_num)
    · calc
        _ ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hhi
        _ ≤ 100 := by simpa
  rw [show s = r + (s - r) by ring, Real.rpow_add hu, mul_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem i6_norm_bound_aux {a b c l m n r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : a + b + c + l + m + n = 1) (hr : |r| ≤ 1 / 200) :
    b * i6U a b c l m n ^ (-1 + 4 * r) * i6F a b c l m n ^ (-1 - 3 * r) ≤
      2160000 * (a * b * c * l * m * n) ^ (-(49 / 50) : ℝ) := by
  let P := a * b * c * l * m * n
  let U := i6U a b c l m n
  let F := i6F a b c l m n
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hl1 : l ≤ 1 := by linarith
  have hm1 : m ≤ 1 := by linarith
  have hn1 : n ≤ 1 := by linarith
  have hP : 0 < P := by dsimp [P]; positivity
  have hP1 : P ≤ 1 := by
    calc
      P ≤ (1 : ℝ) * 1 * 1 * 1 * 1 * 1 := by dsimp [P]; gcongr
      _ = 1 := by norm_num
  have hPabc : P ≤ a * b * c := by
    calc
      P ≤ a * b * c * 1 * 1 * 1 := by dsimp [P]; gcongr
      _ = a * b * c := by simp
  have hPa : P ≤ a := by
    calc
      P ≤ a * 1 * 1 * 1 * 1 * 1 := by dsimp [P]; gcongr
      _ = a := by simp
  have hUlow : P ^ 2 ≤ U := by
    calc
      P ^ 2 = P * P := sq P
      _ ≤ a * b * c * 1 := mul_le_mul hPabc hP1 hP.le (by positivity)
      _ = a * b * c := mul_one _
      _ ≤ U := by
        unfold U i6U
        apply sub_nonneg.mp
        ring_nf
        positivity
  have hFlow : P ^ 2 ≤ F := by
    calc
      P ^ 2 = P * P := sq P
      _ ≤ a ^ 2 * b * c := by
        simpa only [sq, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul hPa hPabc hP.le ha.le
      _ ≤ F := by
        unfold F i6F
        apply sub_nonneg.mp
        ring_nf
        positivity
  have hU : 0 < U := lt_of_lt_of_le (by positivity) hUlow
  have hF : 0 < F := lt_of_lt_of_le (by positivity) hFlow
  have hUhi : U ≤ 100 := by
    calc
      _ ≤ i6U 1 1 1 1 1 1 := by unfold U i6U; gcongr
      _ ≤ _ := by norm_num [i6U]
  have hFhi : F ≤ 100 := by
    calc
      _ ≤ i6F 1 1 1 1 1 1 := by unfold F i6F; gcongr
      _ ≤ _ := by norm_num [i6F]
  have hbase : b / (U * F) ≤ 216 * P ^ (-(8 / 9) : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 9) (by norm_num) (by positivity)
    rw [div_pow, mul_pow (216 : ℝ), ← Real.rpow_natCast (P ^ (-(8 / 9) : ℝ)),
      ← Real.rpow_mul hP.le]
    norm_num
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [show (6 : ℝ) ^ 27 = 1023490369077469249536 by norm_num] using
      i6_pow_product_bound ha hb hc hl hm hn hs
  obtain ⟨hrl, hru⟩ := abs_le.mp hr
  have hUb : U ^ (4 * r) ≤ 100 * P ^ (-(1 / 25) : ℝ) := by
    refine (i6_rpow_le_hundred_mul hU hUhi (r := -(1 / 50)) (by linarith)
      (by linarith)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ (P ^ 2) ^ (-(1 / 50) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hUlow (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]; norm_num
  have hFb : F ^ (-3 * r) ≤ 100 * P ^ (-(3 / 100) : ℝ) := by
    refine (i6_rpow_le_hundred_mul hF hFhi (r := -(3 / 200)) (by linarith)
      (by linarith)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ (P ^ 2) ^ (-(3 / 200) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hFlow (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]; norm_num
  change b * U ^ (-1 + 4 * r) * F ^ (-1 - 3 * r) ≤ _
  rw [Real.rpow_add hU, show -1 - 3 * r = -1 + (-3 * r) by ring, Real.rpow_add hF,
    Real.rpow_neg_one, Real.rpow_neg_one]
  calc
    _ = b / (U * F) * U ^ (4 * r) * F ^ (-3 * r) := by
      rw [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ (216 * P ^ (-(8 / 9) : ℝ)) * (100 * P ^ (-(1 / 25) : ℝ)) *
        (100 * P ^ (-(3 / 100) : ℝ)) :=
      mul_le_mul (mul_le_mul hbase hUb (by positivity) (by positivity)) hFb
        (by positivity) (by positivity)
    _ = 2160000 * P ^ (-(863 / 900) : ℝ) := by
      rw [show -(863 / 900 : ℝ) = -(8 / 9) + -(1 / 25) + -(3 / 100) by norm_num,
        Real.rpow_add hP, Real.rpow_add hP]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hP hP1 (by norm_num)) (by norm_num)

private def i6SimplexU (x : I4Coords) : ℝ :=
  i6U x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x)

private def i6SimplexF (x : I4Coords) : ℝ :=
  i6F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x)

private theorem i6_coords_pos {x : I4Coords} (hx : x ∈ i4Dom) :
    0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2 ∧
      0 < i4Last x := by
  obtain ⟨ha, hb, hc, hl, hm, hs⟩ := hx
  exact ⟨ha, hb, hc, hl, hm, sub_pos.mpr hs⟩

private noncomputable def i6Integrand (ε : ℂ) (x : I4Coords) : ℂ :=
  (x.2.1 : ℂ) * (i6SimplexU x : ℂ) ^ (-1 + 4 * ε) * (i6SimplexF x : ℂ) ^ (-1 - 3 * ε)

private theorem i6_integrand_measurable (ε : ℂ) : Measurable (i6Integrand ε) := by
  unfold i6Integrand i6SimplexU i6SimplexF i4Last i6U i6F
  fun_prop

private theorem i6_uf_pos {x : I4Coords} (hx : x ∈ i4Dom) :
    0 < i6SimplexU x ∧ 0 < i6SimplexF x := by
  obtain ⟨ha, hb, hc, hl, hm, hn⟩ := i6_coords_pos hx
  unfold i6SimplexU i6SimplexF i6U i6F
  exact ⟨by positivity, by positivity⟩

private noncomputable def i6Majorant (x : I4Coords) : ℝ :=
  2160000 * i6Product x ^ (-(49 / 50) : ℝ)

private theorem i6_integrand_bound {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 200) {x : I4Coords} (hx : x ∈ i4Dom) :
    ‖i6Integrand ε x‖ ≤ i6Majorant x := by
  obtain ⟨ha, hb, hc, hl, hm, hn⟩ := i6_coords_pos hx
  obtain ⟨hU, hF⟩ := i6_uf_pos hx
  rw [i6Integrand, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hb,
    norm_cpow_eq_rpow_re_of_pos hU, norm_cpow_eq_rpow_re_of_pos hF]
  simp only [add_re, sub_re, mul_re, neg_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
  exact i6_norm_bound_aux ha hb hc hl hm hn (by unfold i4Last; ring)
    ((abs_re_le_norm ε).trans hε)

private theorem i6_integrand_differentiable {x : I4Coords} (hx : x ∈ i4Dom) (ε : ℂ) :
    DifferentiableAt ℂ (fun δ => i6Integrand δ x) ε := by
  obtain ⟨hU, hF⟩ := i6_uf_pos hx
  unfold i6Integrand
  exact (((by fun_prop : DifferentiableAt ℂ (fun δ : ℂ => -1 + 4 * δ) ε).const_cpow
    (Or.inl (ofReal_ne_zero.mpr hU.ne'))).const_mul _).mul
    ((by fun_prop : DifferentiableAt ℂ (fun δ : ℂ => -1 - 3 * δ) ε).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hF.ne')))

private theorem differentiableAt_i6DotInt {ε : ℂ} (hε : ‖ε‖ < 1 / 400) :
    DifferentiableAt ℂ i6DotInt ε := by
  change DifferentiableAt ℂ (fun δ => ∫ x in i4Dom, i6Integrand δ x) ε
  have hi : IntegrableOn i6Majorant i4Dom := integrableOn_i6Product.const_mul _
  refine QED.DimReg.differentiableAt_integral_of_holomorphic (by norm_num : (0 : ℝ) < 1 / 400)
    hi (fun δ _ => (i6_integrand_measurable δ).aestronglyMeasurable) ?_ ?_
  · refine ae_restrict_of_forall_mem i6_measurableSet_dom fun x hx δ hδ => ?_
    apply i6_integrand_bound _ hx
    have h := norm_sub_norm_le δ ε
    rw [Metric.mem_ball, dist_eq_norm] at hδ
    linarith
  · exact ae_restrict_of_forall_mem i6_measurableSet_dom fun x hx δ _ =>
      (i6_integrand_differentiable hx δ).differentiableWithinAt

/-- The projective dotted integral is analytic at zero regulator. -/
theorem analyticAt_i6DotInt : AnalyticAt ℂ i6DotInt 0 := by
  refine DifferentiableOn.analyticAt (s := Metric.ball 0 (1 / 400)) ?_
    (Metric.ball_mem_nhds _ (by norm_num))
  exact fun _ hε => (differentiableAt_i6DotInt (by simpa using hε)).differentiableWithinAt

/-- The loop factor cancels between the dotted integral and the LR normalization. -/
theorem setEI6F_eq_gamma (ε : ℂ) :
    setEI6F ε = Gamma (1 + 3 * ε) * i6DotInt ε / Gamma (1 + ε) ^ 3 := by
  rw [setEI6F, lr96I6Dot, lr96C, QED.DimReg.lr96LoopFactor_four_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

/-- The dotted master in the LR normalization is analytic at zero regulator. -/
theorem analyticAt_setEI6F : AnalyticAt ℂ setEI6F 0 := by
  rw [show setEI6F = fun ε =>
    Complex.Gamma (1 + 3 * ε) * i6DotInt ε / Complex.Gamma (1 + ε) ^ 3 from
    funext setEI6F_eq_gamma]
  refine DifferentiableOn.analyticAt (s := Metric.ball 0 (1 / 400)) ?_
    (Metric.ball_mem_nhds _ (by norm_num))
  intro ε hε
  have hε' : ‖ε‖ < 1 / 400 := by simpa using hε
  have hr := abs_le.mp ((abs_re_le_norm ε).trans hε'.le)
  have h1 : 0 < (1 + 3 * ε).re := by simp; linarith
  have h2 : 0 < (1 + ε).re := by simp; linarith
  have hG1 : DifferentiableAt ℂ (fun δ : ℂ => Gamma (1 + 3 * δ)) ε :=
    (differentiableAt_Gamma_of_re_pos h1).comp ε (by fun_prop)
  have hG2 : DifferentiableAt ℂ (fun δ : ℂ => Gamma (1 + δ)) ε :=
    (differentiableAt_Gamma_of_re_pos h2).comp ε (by fun_prop)
  exact ((hG1.mul (differentiableAt_i6DotInt hε')).div (hG2.pow _)
    (pow_ne_zero _ (Gamma_ne_zero_of_re_pos h2))).differentiableWithinAt

/-- The regulator derivative of the positive simplex weight is its logarithmic moment. -/
@[expose] noncomputable def i6LogWeight (x : I4Coords) : ℝ :=
  4 * Real.log (i6U x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x)) -
    3 * Real.log (i6F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x))

/-- The real weight at zero regulator on the simplex. -/
@[expose] noncomputable def i6ZeroWeight (x : I4Coords) : ℝ :=
  x.2.1 / (i6U x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x) *
    i6F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x))

private theorem i6_integrand_zero (x : I4Coords) : i6Integrand 0 x = (i6ZeroWeight x : ℂ) := by
  simp only [i6Integrand, mul_zero, add_zero, sub_zero, cpow_neg_one, i6ZeroWeight,
    ofReal_inv, ofReal_mul, div_eq_mul_inv, mul_inv, i6SimplexU, i6SimplexF]
  ring

private theorem i6_integrand_exp (ε : ℂ) {x : I4Coords} (hx : x ∈ i4Dom) :
    i6Integrand ε x = i6Integrand 0 x * Complex.exp (ε * (i6LogWeight x : ℂ)) := by
  obtain ⟨hU, hF⟩ := i6_uf_pos hx
  have hnU := ofReal_ne_zero.mpr hU.ne'
  have hnF := ofReal_ne_zero.mpr hF.ne'
  unfold i6Integrand
  simp only [mul_zero, add_zero, sub_zero]
  rw [cpow_add _ _ hnU, sub_eq_add_neg, cpow_add _ _ hnF, cpow_def_of_ne_zero hnU (4 * ε),
    cpow_def_of_ne_zero hnF (-(3 * ε)), ← ofReal_log hU.le, ← ofReal_log hF.le]
  unfold i6LogWeight
  change _ = _ * Complex.exp (ε * ((4 * Real.log (i6SimplexU x) -
    3 * Real.log (i6SimplexF x) : ℝ) : ℂ))
  push_cast
  rw [show ε * (4 * (Real.log (i6SimplexU x) : ℂ) - 3 * (Real.log (i6SimplexF x) : ℂ)) =
    (Real.log (i6SimplexU x) : ℂ) * (4 * ε) +
      (Real.log (i6SimplexF x) : ℂ) * (-(3 * ε)) by ring, Complex.exp_add]
  ring

private theorem i6_integrand_hasDerivAt {x : I4Coords} (hx : x ∈ i4Dom) (ε : ℂ) :
    HasDerivAt (fun δ => i6Integrand δ x) (i6Integrand ε x * (i6LogWeight x : ℂ)) ε := by
  have he : (fun δ => i6Integrand δ x) =
      fun δ => i6Integrand 0 x * Complex.exp (δ * (i6LogWeight x : ℂ)) :=
    funext fun δ => i6_integrand_exp δ hx
  rw [he, i6_integrand_exp ε hx]
  have h := ((hasDerivAt_id' ε).mul_const (i6LogWeight x : ℂ)).cexp.const_mul (i6Integrand 0 x)
  convert h using 1
  ring

private theorem i6_dotInt_zero_jet :
    IntegrableOn (fun x => i6Integrand 0 x * (i6LogWeight x : ℂ)) i4Dom ∧
    HasDerivAt i6DotInt (∫ x in i4Dom, i6Integrand 0 x * (i6LogWeight x : ℂ)) 0 := by
  change _ ∧ HasDerivAt (fun ε => ∫ x in i4Dom, i6Integrand ε x) _ 0
  have hi : IntegrableOn i6Majorant i4Dom := integrableOn_i6Product.const_mul _
  have hdom : MeasurableSet i4Dom := i6_measurableSet_dom
  have hD (x : I4Coords) (hx : x ∈ i4Dom) (ε : ℂ) (hε : ε ∈ Metric.ball 0 (1 / 400)) :
      ‖i6Integrand ε x * (i6LogWeight x : ℂ)‖ ≤ i6Majorant x / (1 / 400) := by
    rw [← (i6_integrand_hasDerivAt hx ε).deriv]
    have hdiff : Differentiable ℂ (fun δ => i6Integrand δ x) :=
      fun δ => i6_integrand_differentiable hx δ
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (R := 1 / 400) (by norm_num)
      ⟨hdiff.differentiableOn, hdiff.continuous.continuousOn⟩ fun z hz => ?_
    have h := norm_add_le (z - ε) ε
    rw [sub_add_cancel] at h
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right] at hε
    exact i6_integrand_bound (by linarith) hx
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball 0 (1 / 400))
    (F := i6Integrand) (F' := fun ε x => i6Integrand ε x * (i6LogWeight x : ℂ))
    (bound := fun x => i6Majorant x / (1 / 400)) (Metric.ball_mem_nhds _ (by norm_num))
    (Eventually.of_forall fun ε => (i6_integrand_measurable ε).aestronglyMeasurable)
    (hi.mono' (i6_integrand_measurable 0).aestronglyMeasurable
      (ae_restrict_of_forall_mem hdom fun x hx => i6_integrand_bound (by simp) hx))
    ?_ (ae_restrict_of_forall_mem hdom hD) (hi.div_const _)
    (ae_restrict_of_forall_mem hdom fun _ hx ε _ => i6_integrand_hasDerivAt hx ε)
  apply Measurable.aestronglyMeasurable
  refine (i6_integrand_measurable 0).mul (measurable_ofReal.comp ?_)
  unfold i6LogWeight i6U i6F i4Last
  fun_prop

private theorem i6_gamma_ratio_hasDerivAt :
    HasDerivAt (fun ε : ℂ => Complex.Gamma (1 + 3 * ε) / Complex.Gamma (1 + ε) ^ 3) 0 0 := by
  have hG := (differentiableAt_Gamma_of_re_pos (by simp : 0 < (1 : ℂ).re)).hasDerivAt
  have h1 : HasDerivAt (fun ε : ℂ => 1 + 3 * ε) 3 0 := by
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id (0 : ℂ)).const_mul 3).const_add 1)
  have h2 : HasDerivAt (fun ε : ℂ => 1 + ε) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).const_add 1
  have hG1 := (show HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) (1 + 3 * (0 : ℂ)) by
    simpa only [mul_zero, add_zero] using hG).comp 0 h1
  have hG2 := (show HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) (1 + (0 : ℂ)) by
    simpa only [add_zero] using hG).comp 0 h2
  convert hG1.div (hG2.pow 3) (by simp [Function.comp_def]) using 1
  · rfl
  · simp [Function.comp_def, Pi.pow_apply]
    ring

/-- At zero regulator only the real projective weight contributes. -/
theorem setEI6F_zero_eq_integral :
    setEI6F 0 = ((∫ x in i4Dom, i6ZeroWeight x : ℝ) : ℂ) := by
  rw [setEI6F_eq_gamma]
  simp only [mul_zero, add_zero, Complex.Gamma_one, one_mul, one_pow, div_one]
  change (∫ x in i4Dom, i6Integrand 0 x) = _
  rw [← integral_complex_ofReal (μ := volume.restrict i4Dom) (f := i6ZeroWeight)]
  exact setIntegral_congr_fun i6_measurableSet_dom fun x _ => i6_integrand_zero x

/-- At zero regulator the gamma ratio has derivative zero, leaving the logarithmic moment. -/
theorem deriv_setEI6F_zero_eq_integral :
    deriv setEI6F 0 = ((∫ x in i4Dom, i6ZeroWeight x * i6LogWeight x : ℝ) : ℂ) := by
  have hs : setEI6F =
      (fun ε => Complex.Gamma (1 + 3 * ε) / Complex.Gamma (1 + ε) ^ 3) * i6DotInt := by
    funext ε
    simp only [setEI6F_eq_gamma, Pi.mul_apply]
    ring
  rw [hs, (i6_gamma_ratio_hasDerivAt.mul i6_dotInt_zero_jet.2).deriv]
  simp only [mul_zero, add_zero, Complex.Gamma_one, one_pow, div_one, one_mul, zero_mul, zero_add]
  rw [← integral_complex_ofReal (μ := volume.restrict i4Dom)
    (f := fun x => i6ZeroWeight x * i6LogWeight x)]
  exact setIntegral_congr_fun i6_measurableSet_dom fun x _ => by
    rw [i6_integrand_zero, ofReal_mul]

/-! ### Projective chart with the dotted parameter fixed to one -/

open QED.Integration.Feynman (simplexSet simplexPoint measurableSet_simplexSet)
open QED.Integration.TwoLoop (simplexPoint_castSucc simplexPoint_last)
open QED.TwoLoop.UnitXGraph (cwSet integral_simplex_chengWuSet)

private theorem i6_chengWu_b (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hg : ∀ a b c l m n t : ℝ, 0 < a → 0 < b → 0 < c → 0 < l → 0 < m → 0 < n → 0 < t →
      g (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) = (t ^ 6)⁻¹ * g a b c l m n) :
    let f := fun x : I4Coords => g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x)
    let k := fun w : Fin 5 → ℝ => g (w 0) 1 (w 2) (w 3) (w 4) (w 1)
    let D := {w : Fin 5 → ℝ | ∀ i, 0 < w i}
    ((∫ x in i4Dom, f x) = ∫ w in D, k w) ∧ (IntegrableOn f i4Dom ↔ IntegrableOn k D) := by
  dsimp only
  let G (z : Fin 6 → ℝ) := g (z 0) (z 5) (z 2) (z 3) (z 4) (z 1)
  have hG (z : Fin 6 → ℝ) (hz : ∀ i, 0 < z i) (t : ℝ) (ht : 0 < t) :
      G (t • z) = (t ^ 6)⁻¹ • G z := by
    exact hg _ _ _ _ _ _ t (hz 0) (hz 5) (hz 2) (hz 3) (hz 4) (hz 1) ht
  have hc : cwSet (∅ : Finset (Fin 5)) = {w : Fin 5 → ℝ | ∀ i, 0 < w i} := by
    ext w
    simp [QED.TwoLoop.UnitXGraph.mem_cwSet]
  have hw := integral_simplex_chengWuSet (m := 5) (by decide) ∅ G hG
  rw [hc] at hw
  let j : Fin 5 := 1
  let e := i6CoordsEquiv
  let swap := QED.Integration.TwoLoop.simplexSwapEquiv j
  let f := fun x : I4Coords => g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (i4Last x)
  let k := fun w : Fin 5 → ℝ => g (w 0) 1 (w 2) (w 3) (w 4) (w 1)
  have he := measurePreserving_i6CoordsEquiv
  have hs := QED.Integration.TwoLoop.measurePreserving_simplexSwap j
  have hf (x : Fin 5 → ℝ) : f (e (swap x)) = G (simplexPoint x) := by
    have hsum : ∑ i, x i = x 0 + (x 1 + (x 2 + (x 3 + x 4))) := by
      simp [Fin.sum_univ_succ]
    simp only [f, e, i6CoordsEquiv_apply, i4Last, G,
      show (0 : Fin 6) = (0 : Fin 5).castSucc from rfl,
      show (1 : Fin 6) = (1 : Fin 5).castSucc from rfl,
      show (2 : Fin 6) = (2 : Fin 5).castSucc from rfl,
      show (3 : Fin 6) = (3 : Fin 5).castSucc from rfl,
      show (4 : Fin 6) = (4 : Fin 5).castSucc from rfl,
      show (5 : Fin 6) = Fin.last 5 from rfl,
      simplexPoint_castSucc, simplexPoint_last, hsum, add_assoc]
    simp [swap, j, QED.Integration.TwoLoop.simplexSwapEquiv,
      QED.Integration.TwoLoop.simplexSwap, hsum]
    congr 1
    ring
  have hk (x : Fin 5 → ℝ) : G (Fin.snoc x (1 - ∑ i ∈ (∅ : Finset (Fin 5)), x i)) = k x := by
    simp only [G, k, Finset.sum_empty, sub_zero, show (5 : Fin 6) = Fin.last 5 from rfl,
      show (0 : Fin 6) = (0 : Fin 5).castSucc from rfl,
      show (1 : Fin 6) = (1 : Fin 5).castSucc from rfl,
      show (2 : Fin 6) = (2 : Fin 5).castSucc from rfl,
      show (3 : Fin 6) = (3 : Fin 5).castSucc from rfl,
      show (4 : Fin 6) = (4 : Fin 5).castSucc from rfl, Fin.snoc_last, Fin.snoc_castSucc]
  have hae := QED.Integration.ChengWu.simplexSet_ae_eq_openSimplex (0 : Fin 5)
  constructor
  · change (∫ x in i4Dom, f x) = _
    rw [← he.setIntegral_preimage_emb e.measurableEmbedding, i6_preimage_dom,
      ← setIntegral_congr_set hae, ← hs.setIntegral_preimage_emb swap.measurableEmbedding,
      QED.Integration.TwoLoop.preimage_simplexSwap]
    change (∫ x in simplexSet 5, f (e (swap x))) = _
    simp_rw [hf, hw, hk]
    rfl
  · change IntegrableOn f i4Dom ↔ _
    rw [← he.integrableOn_comp_preimage e.measurableEmbedding, i6_preimage_dom]
    have hr : volume.restrict (QED.Integration.ChengWu.openSimplex 5) =
        volume.restrict (simplexSet 5) := Measure.restrict_congr_set hae.symm
    rw [IntegrableOn, hr, ← IntegrableOn, ← hs.integrableOn_comp_preimage swap.measurableEmbedding,
      QED.Integration.TwoLoop.preimage_simplexSwap]
    change IntegrableOn (fun x => f (e (swap x))) (simplexSet 5) ↔ _
    simp_rw [hf]
    rw [QED.TwoLoop.UnitXGraph.integrableOn_simplex_chengWuSet_iff (by decide) ∅ G hG, hc]
    simp_rw [hk]
    rfl

private theorem i6U_scale (a b c l m n t : ℝ) :
    i6U (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) =
      t ^ 3 * i6U a b c l m n := by
  unfold i6U
  ring

private theorem i6F_scale (a b c l m n t : ℝ) :
    i6F (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) =
      t ^ 4 * i6F a b c l m n := by
  unfold i6F
  ring

private theorem i6_zeroWeight_scale (a b c l m n t : ℝ) (ht : 0 < t) :
    t * b / (i6U (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) *
      i6F (t * a) (t * b) (t * c) (t * l) (t * m) (t * n)) =
      (t ^ 6)⁻¹ * (b / (i6U a b c l m n * i6F a b c l m n)) := by
  rw [i6U_scale, i6F_scale]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp [ht.ne']

private theorem i6_logWeight_scale (a b c l m n t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (ht : 0 < t) :
    4 * Real.log (i6U (t * a) (t * b) (t * c) (t * l) (t * m) (t * n)) -
      3 * Real.log (i6F (t * a) (t * b) (t * c) (t * l) (t * m) (t * n)) =
      4 * Real.log (i6U a b c l m n) - 3 * Real.log (i6F a b c l m n) := by
  have hU : 0 < i6U a b c l m n := by unfold i6U; positivity
  have hF : 0 < i6F a b c l m n := by unfold i6F; positivity
  rw [i6U_scale, i6F_scale, Real.log_mul (by positivity) hU.ne',
    Real.log_mul (by positivity) hF.ne', Real.log_pow, Real.log_pow]
  push_cast
  ring

private noncomputable def i6BaryZero (a b c l m n : ℝ) : ℝ :=
  b / (i6U a b c l m n * i6F a b c l m n)

private noncomputable def i6BaryLog (a b c l m n : ℝ) : ℝ :=
  i6BaryZero a b c l m n * (4 * Real.log (i6U a b c l m n) - 3 * Real.log (i6F a b c l m n))

private theorem i6BaryZero_scale (a b c l m n t : ℝ) (ht : 0 < t) :
    i6BaryZero (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) =
      (t ^ 6)⁻¹ * i6BaryZero a b c l m n :=
  i6_zeroWeight_scale a b c l m n t ht

private theorem i6BaryLog_scale (a b c l m n t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (ht : 0 < t) :
    i6BaryLog (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) =
      (t ^ 6)⁻¹ * i6BaryLog a b c l m n := by
  unfold i6BaryLog
  rw [i6BaryZero_scale a b c l m n t ht, i6_logWeight_scale a b c l m n t ha hb hc hl hm hn ht,
    mul_assoc]

/-- The projective zero-regulator weight is absolutely integrable. -/
theorem integrableOn_i6_zero_projective :
    IntegrableOn (fun w : Fin 5 → ℝ =>
      (i6U (w 0) 1 (w 2) (w 3) (w 4) (w 1) * i6F (w 0) 1 (w 2) (w 3) (w 4) (w 1))⁻¹)
        {w : Fin 5 → ℝ | ∀ i, 0 < w i} := by
  have habs : IntegrableOn (i6Integrand 0) i4Dom :=
    (integrableOn_i6Product.const_mul 2160000).mono'
      (i6_integrand_measurable 0).aestronglyMeasurable
      (ae_restrict_of_forall_mem i6_measurableSet_dom fun _ hx => i6_integrand_bound (by simp) hx)
  have h : IntegrableOn i6ZeroWeight i4Dom := by
    have hre := habs.re
    change IntegrableOn (fun x => (i6Integrand 0 x).re) i4Dom at hre
    simpa only [i6_integrand_zero, ofReal_re] using hre
  simpa only [i6BaryZero, one_div] using
    (i6_chengWu_b i6BaryZero
      (fun a b c l m n t _ _ _ _ _ _ => i6BaryZero_scale a b c l m n t)).2.mp h

/-- The projective logarithmic weight is absolutely integrable. -/
theorem integrableOn_i6_log_projective :
    IntegrableOn (fun w : Fin 5 → ℝ =>
      (i6U (w 0) 1 (w 2) (w 3) (w 4) (w 1) * i6F (w 0) 1 (w 2) (w 3) (w 4) (w 1))⁻¹ *
        (4 * Real.log (i6U (w 0) 1 (w 2) (w 3) (w 4) (w 1)) -
          3 * Real.log (i6F (w 0) 1 (w 2) (w 3) (w 4) (w 1))))
        {w : Fin 5 → ℝ | ∀ i, 0 < w i} := by
  have h : IntegrableOn (fun x => i6ZeroWeight x * i6LogWeight x) i4Dom := by
    have hre := i6_dotInt_zero_jet.1.re
    change IntegrableOn (fun x => (i6Integrand 0 x * (i6LogWeight x : ℂ)).re) i4Dom at hre
    simpa only [i6_integrand_zero, ← ofReal_mul, ofReal_re] using hre
  simpa only [i6BaryLog, i6BaryZero, one_div] using
    (i6_chengWu_b i6BaryLog i6BaryLog_scale).2.mp h

/-- The constant coefficient in the projective chart with the dotted parameter fixed. -/
theorem setEI6F_zero_eq_projective :
    setEI6F 0 =
      ((∫ w in {w : Fin 5 → ℝ | ∀ i, 0 < w i},
        (i6U (w 0) 1 (w 2) (w 3) (w 4) (w 1) *
          i6F (w 0) 1 (w 2) (w 3) (w 4) (w 1))⁻¹ : ℝ) : ℂ) := by
  rw [setEI6F_zero_eq_integral]
  congr 1
  unfold i6ZeroWeight
  simpa only [i6BaryZero, one_div] using
    (i6_chengWu_b i6BaryZero
      (fun a b c l m n t _ _ _ _ _ _ => i6BaryZero_scale a b c l m n t)).1

/-- The logarithmic moment in the projective chart with the dotted parameter fixed. -/
theorem deriv_setEI6F_zero_eq_projective :
    deriv setEI6F 0 =
      ((∫ w in {w : Fin 5 → ℝ | ∀ i, 0 < w i},
        (i6U (w 0) 1 (w 2) (w 3) (w 4) (w 1) * i6F (w 0) 1 (w 2) (w 3) (w 4) (w 1))⁻¹ *
        (4 * Real.log (i6U (w 0) 1 (w 2) (w 3) (w 4) (w 1)) -
          3 * Real.log (i6F (w 0) 1 (w 2) (w 3) (w 4) (w 1))) : ℝ) : ℂ) := by
  rw [deriv_setEI6F_zero_eq_integral]
  congr 1
  unfold i6ZeroWeight i6LogWeight
  simpa only [i6BaryLog, i6BaryZero, one_div] using (i6_chengWu_b i6BaryLog i6BaryLog_scale).1

end QED.ThreeLoopE
