/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1SL
import QED.Polylog.ParamHPL
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Set (e), master I₄: the second logarithmic moment

The second regulator derivative is the square of the log weight integrated against
the period density. Integrability follows from the period integrals at two real
regulators of opposite signs. The electron-line gauge and the photon substitutions
reduce the five-parameter moment to a triangle integral with the scaled variable
`τ` integrated at each fixed triangle point.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.ThreeLoopD

namespace QED.ThreeLoopE

private theorem i4Dom_pos {x : I4Coords} (hx : x ∈ i4Dom) :
    0 < i4SimplexU x ∧ 0 < i4SimplexF x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  have hl : 0 < i4Last x := by unfold i4Last; linarith
  exact ⟨i4U_pos h1 h2 h3 h4 h5 hl, i4F_pos h1 h2 h3 h4 h5 hl⟩

private theorem norm_i4Integrand_real {U F : ℝ} (hU : 0 < U) (hF : 0 < F) (t : ℝ) :
    ‖(U : ℂ) ^ (-2 + 4 * (t : ℂ)) * (F : ℂ) ^ (-3 * (t : ℂ))‖ =
      Real.exp (t * (4 * Real.log U - 3 * Real.log F)) / U ^ 2 := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hU, Complex.norm_cpow_eq_rpow_re_of_pos hF,
    Real.rpow_def_of_pos hU, Real.rpow_def_of_pos hF, ← Real.exp_add,
    show U ^ 2 = Real.exp (Real.log U * 2) by
      rw [← Real.rpow_def_of_pos hU]; norm_cast, ← Real.exp_sub]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private theorem sq_le_exp_add_exp (u δ : ℝ) (hδ : 0 < δ) :
    u ^ 2 ≤ (Real.exp (δ * u) + Real.exp (-δ * u)) / (δ / 2) ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  rcases le_total 0 u with hu | hu
  · have h1 := Real.add_one_le_exp (δ * u / 2)
    have h2 : 0 ≤ δ * u / 2 := by positivity
    have h3 := pow_le_pow_left₀ h2 (show δ * u / 2 ≤ Real.exp (δ * u / 2) by linarith) 2
    rw [← Real.exp_nat_mul] at h3
    push_cast at h3
    rw [show 2 * (δ * u / 2) = δ * u by ring] at h3
    nlinarith only [h3, Real.exp_pos (-δ * u)]
  · have h1 := Real.add_one_le_exp (-δ * u / 2)
    have h2 : 0 ≤ -δ * u / 2 := by
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hδ.le) hu) (by norm_num)
    have h3 := pow_le_pow_left₀ h2 (show -δ * u / 2 ≤ Real.exp (-δ * u / 2) by linarith) 2
    rw [← Real.exp_nat_mul] at h3
    push_cast at h3
    rw [show 2 * (-δ * u / 2) = -δ * u by ring] at h3
    nlinarith only [h3, Real.exp_pos (δ * u)]

/-- The second derivative at zero and absolute integrability of its moment. -/
theorem i4P2_moment :
    IntegrableOn (fun x => i4LogWeight x ^ 2 / i4SimplexU x ^ 2) i4Dom ∧
      iteratedDeriv 2 i4PInt 0 =
        ((∫ x in i4Dom, i4LogWeight x ^ 2 / i4SimplexU x ^ 2 : ℝ) : ℂ) := by
  refine ⟨?_, iteratedDeriv_i4PInt (by norm_num)⟩
  have hS : MeasurableSet i4Dom := by
    unfold i4Dom
    simp only [Set.ofPred_and]
    exact (measurableSet_lt measurable_const (by fun_prop)).inter
      ((measurableSet_lt measurable_const (by fun_prop)).inter
        ((measurableSet_lt measurable_const (by fun_prop)).inter
          ((measurableSet_lt measurable_const (by fun_prop)).inter
            ((measurableSet_lt measurable_const (by fun_prop)).inter
              (measurableSet_lt (by fun_prop) measurable_const)))))
  set δ : ℝ := 1 / 200
  have hδ : (0 : ℝ) < δ := by norm_num
  have hp := integrableOn_i4Integrand (ε := ((δ : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num [δ])
  have hn := integrableOn_i4Integrand (ε := ((-δ : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num [δ])
  refine Integrable.mono' ((hp.norm.add hn.norm).div_const ((δ / 2) ^ 2)) ?_
    (ae_restrict_of_forall_mem hS fun x hx => ?_)
  · have hm : Measurable fun x => i4LogWeight x ^ 2 / i4SimplexU x ^ 2 := by
      unfold i4LogWeight i4SimplexU i4SimplexF i4Last i4U i4F
      fun_prop
    exact hm.aestronglyMeasurable
  · obtain ⟨hU, hF⟩ := i4Dom_pos hx
    simp only [Pi.add_apply, norm_i4Integrand_real hU hF,
      Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    unfold i4LogWeight
    rw [← add_div, div_right_comm]
    exact div_le_div_of_nonneg_right (sq_le_exp_add_exp _ _ hδ) (sq_nonneg _)

/-- The weight-at-most-five zeta expression for the target coefficient. -/
theorem i4P2_eq :
    i4P2 = -5 * (Real.pi : ℂ) ^ 2 * (QED.Polylog.zeta3 : ℂ) -
      41 / 30 * (Real.pi : ℂ) ^ 4 + 132 * (QED.Polylog.zeta5 : ℂ) -
      36 * (QED.Polylog.zeta3 : ℂ) + 14 * (Real.pi : ℂ) ^ 2 := by
  unfold i4P2 laportaC1 laportaC2
  ring

/-- The squared logarithmic density `(4 log U - 3 log F)^2 / U²` in the six parameters. -/
noncomputable def i4QuadForm (a b c l m n : ℝ) : ℝ :=
  (4 * Real.log (i4U a b c l m n) - 3 * Real.log (i4F a b c l m n)) ^ 2 / i4U a b c l m n ^ 2

theorem i4QuadForm_smul (a b c l m n t : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (ht : 0 < t) :
    i4QuadForm (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) =
      (t ^ 6)⁻¹ * i4QuadForm a b c l m n := by
  have hU := i4U_pos ha hb hc hl hm hn
  have hF := i4F_pos ha hb hc hl hm hn
  have eU : i4U (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) = t ^ 3 * i4U a b c l m n := by
    unfold i4U; ring
  have eF : i4F (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) = t ^ 4 * i4F a b c l m n := by
    unfold i4F; ring
  unfold i4QuadForm
  rw [eU, eF, Real.log_mul (by positivity) hU.ne', Real.log_mul (by positivity) hF.ne',
    Real.log_pow, Real.log_pow]
  push_cast
  have hLog : 4 * (3 * Real.log t + Real.log (i4U a b c l m n)) -
      3 * (4 * Real.log t + Real.log (i4F a b c l m n)) =
      4 * Real.log (i4U a b c l m n) - 3 * Real.log (i4F a b c l m n) := by ring
  rw [hLog]
  field_simp

theorem i4SimplexIntegrand_quadForm (x : I4Coords) :
    i4SimplexIntegrand i4QuadForm x = i4LogWeight x ^ 2 / i4SimplexU x ^ 2 := by
  rfl

/-- The second derivative in the electron-line gauge, with its integrable density. -/
theorem i4P2_gauge :
    IntegrableOn (i4SIntegrand i4QuadForm) i4SDom ∧
      iteratedDeriv 2 i4PInt 0 =
        ((∫ x in i4SDom, i4SIntegrand i4QuadForm x : ℝ) : ℂ) := by
  have hg : ∀ a b c l m n t : ℝ, 0 < a → 0 < b → 0 < c → 0 < l → 0 < m → 0 < n → 0 < t →
      i4QuadForm (t * a) (t * b) (t * c) (t * l) (t * m) (t * n) =
        (t ^ 6)⁻¹ * i4QuadForm a b c l m n := i4QuadForm_smul
  have e : (fun x => i4LogWeight x ^ 2 / i4SimplexU x ^ 2) = i4SimplexIntegrand i4QuadForm :=
    funext fun x => (i4SimplexIntegrand_quadForm x).symm
  obtain ⟨hi, hv⟩ := i4P2_moment
  rw [e, i4SGauge_integrableOn_iff hg] at hi
  rw [e, i4SGauge_integral hg] at hv
  exact ⟨hi, hv⟩

/-! ### Integration along the photon parameter -/

/-- The squared log density at fixed values of the other parameters. -/
noncomputable def i4P2MIntegrand (K Q m : ℝ) : ℝ :=
  (4 * log (K * m + Q) - 3 * log ((K - Q) * m + Q)) ^ 2 / (K * m + Q) ^ 2

/-- The squared log in the coordinate `x = Q / (K m + Q)`. -/
noncomputable def i4P2UnitIntegrand (A r x : ℝ) : ℝ :=
  (A - log x - 3 * log (1 - r + r * x)) ^ 2

/-- The squared log is integrable whenever the affine log is bounded on the unit interval. -/
theorem integrableOn_i4P2UnitIntegrand (A : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IntegrableOn (i4P2UnitIntegrand A r) (Ioo 0 1) := by
  have hc : IntegrableOn (fun _ : ℝ => 3 * A ^ 2 + 27 * log (1 - r) ^ 2) (Ioo 0 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hl := (QED.Polylog.ParamHPL.integrableOn_abs_log_pow_Ioo 2).const_mul 3
  refine (hc.add hl).mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
  · exact (by unfold i4P2UnitIntegrand; fun_prop :
      Measurable (i4P2UnitIntegrand A r)).aestronglyMeasurable
  · have hlo : log (1 - r) ≤ log (1 - r + r * x) :=
      log_le_log (sub_pos.mpr hr1) (le_add_of_nonneg_right (mul_nonneg hr.le hx.1.le))
    have hhi : log (1 - r + r * x) ≤ 0 :=
      log_nonpos (le_add_of_nonneg_right (mul_nonneg hr.le hx.1.le) |>.trans'
        (sub_pos.mpr hr1).le)
        (by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hx.2.le)])
    have hsq := pow_le_pow_left₀ (abs_nonneg (log (1 - r + r * x)))
      (show |log (1 - r + r * x)| ≤ |log (1 - r)| by
        rw [abs_of_nonpos hhi, abs_of_nonpos (hlo.trans hhi)]
        exact neg_le_neg hlo) 2
    simp only [sq_abs] at hsq
    simp only [Pi.add_apply, i4P2UnitIntegrand, Real.norm_of_nonneg (sq_nonneg _), sq_abs]
    nlinarith only [hsq, sq_nonneg (A + log x), sq_nonneg (A + 3 * log (1 - r + r * x)),
      sq_nonneg (log x - 3 * log (1 - r + r * x))]

/-- The reciprocal substitution in the innermost integral. -/
theorem i4P2_m_subst {K Q : ℝ} (hK : 0 < K) (hQ : 0 < Q) (hQK : Q < K) :
    (IntegrableOn (i4P2MIntegrand K Q) (Ioi 0) ↔
      IntegrableOn (i4P2UnitIntegrand (log Q) (Q / K)) (Ioo 0 1)) ∧
    (∫ m in Ioi 0, i4P2MIntegrand K Q m) =
      (∫ x in Ioo 0 1, i4P2UnitIntegrand (log Q) (Q / K) x) / (K * Q) := by
  let m (x : ℝ) := (Q / x - Q) / K
  let j (x : ℝ) := -(Q / x ^ 2) / K
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt m (j x) (Ioo 0 1) x := by
    intro x hx
    have h := ((((hasDerivAt_id x).inv hx.1.ne').const_mul Q).sub_const Q).div_const K
    exact (by simpa [m, j, div_eq_mul_inv] using h : HasDerivAt m (j x) x).hasDerivWithinAt
  have hi : InjOn m (Ioo 0 1) := by
    intro x hx y hy e
    dsimp [m] at e
    rw [div_left_inj' hK.ne', sub_left_inj, div_eq_div_iff hx.1.ne' hy.1.ne'] at e
    exact (mul_left_cancel₀ hQ.ne' e).symm
  have himage : m '' Ioo 0 1 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      apply div_pos _ hK
      rw [sub_pos, lt_div_iff₀ hx.1]
      simpa using mul_lt_mul_of_pos_left hx.2 hQ
    · intro hy
      have hy0 : 0 < y := hy
      have hD : 0 < K * y + Q := by positivity
      have hQ' : Q < K * y + Q := lt_add_of_pos_left _ (mul_pos hK hy0)
      refine ⟨Q / (K * y + Q), ⟨by positivity, (div_lt_one hD).2 hQ'⟩, ?_⟩
      dsimp [m]
      field_simp
      ring
  have he : EqOn (fun x => |j x| • i4P2MIntegrand K Q (m x))
      (fun x => (K * Q)⁻¹ * i4P2UnitIntegrand (log Q) (Q / K) x) (Ioo 0 1) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hα : 0 < 1 - Q / K := sub_pos.mpr ((div_lt_one hK).2 hQK)
    have hv : 0 < 1 - Q / K + Q / K * x := by positivity
    have eU : K * m x + Q = Q / x := by
      dsimp [m]
      field_simp
      ring
    have eF : (K - Q) * m x + Q = Q / x * (1 - Q / K + Q / K * x) := by
      dsimp [m]
      field_simp
      ring
    simp only [smul_eq_mul, i4P2MIntegrand, i4P2UnitIntegrand, eU, eF,
      log_mul (div_pos hQ hx0).ne' hv.ne', log_div hQ.ne' hx0.ne']
    rw [show |j x| = Q / x ^ 2 / K by
      dsimp [j]
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]]
    rw [show 4 * (log Q - log x) - 3 * (log Q - log x + log (1 - Q / K + Q / K * x)) =
      log Q - log x - 3 * log (1 - Q / K + Q / K * x) by ring]
    field_simp
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi
    (i4P2MIntegrand K Q)
  have v := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi
    (i4P2MIntegrand K Q)
  rw [himage] at h v
  rw [integrableOn_congr_fun he measurableSet_Ioo] at h
  refine ⟨h.trans ?_, ?_⟩
  · constructor
    · intro hf
      have hf' := hf.const_mul (K * Q)
      change Integrable (fun x => i4P2UnitIntegrand (log Q) (Q / K) x)
        (volume.restrict (Ioo 0 1))
      simpa only [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hK.ne' hQ.ne'), one_mul] using hf'
    · intro hf
      exact hf.const_mul _
  · rw [v, setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul, mul_comm (K * Q)⁻¹]
    exact (div_eq_mul_inv _ _).symm

/-- The value of the photon-parameter integral. -/
noncomputable def i4P2SMVal (K Q : ℝ) : ℝ :=
  (∫ x in Ioo 0 1, i4P2UnitIntegrand (log Q) (Q / K) x) / (K * Q)

/-- Integrability and the value of the photon-parameter integral. -/
theorem i4P2_m_integral {K Q : ℝ} (hK : 0 < K) (hQ : 0 < Q) (hQK : Q < K) :
    IntegrableOn (i4P2MIntegrand K Q) (Ioi 0) ∧
      (∫ m in Ioi 0, i4P2MIntegrand K Q m) = i4P2SMVal K Q := by
  obtain ⟨hi, hv⟩ := i4P2_m_subst hK hQ hQK
  exact ⟨hi.mpr (integrableOn_i4P2UnitIntegrand _ (div_pos hQ hK) ((div_lt_one hK).2 hQK)), hv⟩

/-- The `m`-integrated density on `i4SDom4`. -/
noncomputable def i4P2SMDens (y : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  i4P2SMVal (i4SU1 y.1 y.2.1 (1 - y.1 - y.2.1) y.2.2.1 y.2.2.2)
    (i4SU2 y.1 y.2.1 (1 - y.1 - y.2.1) y.2.2.1 y.2.2.2)

private def sEquiv : I4Coords ≃ᵐ (ℝ × ℝ × ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.refl ℝ).prodCongr ((MeasurableEquiv.refl ℝ).prodCongr
    MeasurableEquiv.prodAssoc.symm)).trans
    (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc.symm).trans
      MeasurableEquiv.prodAssoc.symm)

private theorem sEquiv_apply (x : I4Coords) :
    sEquiv x = ((x.1, x.2.1, x.2.2.1, x.2.2.2.1), x.2.2.2.2) := rfl

private theorem measurePreserving_sEquiv : MeasurePreserving sEquiv := by
  unfold sEquiv
  exact ((MeasurePreserving.symm _ volume_preserving_prodAssoc).comp
    ((MeasurePreserving.id volume).prod
      (MeasurePreserving.symm _ volume_preserving_prodAssoc))).comp
    ((MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod
      (MeasurePreserving.symm _ volume_preserving_prodAssoc)))

private theorem preimage_sEquiv : sEquiv ⁻¹' (i4SDom4 ×ˢ Ioi 0) = i4SDom := by
  ext x
  simp only [mem_preimage, sEquiv_apply, mem_prod, i4SDom4, i4SDom, mem_ofPred_eq, mem_Ioi]
  tauto

private theorem measurableSet_i4SDom4 : MeasurableSet i4SDom4 := by
  unfold i4SDom4
  simp only [Set.ofPred_and]
  exact (measurableSet_lt measurable_const (by fun_prop)).inter
    ((measurableSet_lt measurable_const (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) measurable_const).inter
        ((measurableSet_lt measurable_const (by fun_prop)).inter
          (measurableSet_lt measurable_const (by fun_prop)))))

/-- On the domain, the slice of the squared logarithmic density at fixed `(a, b, l, n)`. -/
private theorem slice_eq (y : ℝ × ℝ × ℝ × ℝ) (m : ℝ) :
    i4SIntegrand i4QuadForm (y.1, y.2.1, y.2.2.1, y.2.2.2, m) =
      i4P2MIntegrand (i4SU1 y.1 y.2.1 (1 - y.1 - y.2.1) y.2.2.1 y.2.2.2)
        (i4SU2 y.1 y.2.1 (1 - y.1 - y.2.1) y.2.2.1 y.2.2.2) m := by
  simp only [i4SIntegrand, i4QuadForm, i4P2MIntegrand, i4U_eq_m, i4F_eq_m,
    show y.1 + y.2.1 + (1 - y.1 - y.2.1) = 1 by ring, one_mul]

private theorem slice_integral {y : ℝ × ℝ × ℝ × ℝ} (hy : y ∈ i4SDom4) :
    ∫ m in Ioi 0, i4SIntegrand i4QuadForm (y.1, y.2.1, y.2.2.1, y.2.2.2, m) = i4P2SMDens y := by
  obtain ⟨ha, hb, hab, hl, hn⟩ := hy
  have hc : 0 < 1 - y.1 - y.2.1 := by linarith
  obtain ⟨h1, h2, h3⟩ := i4SU_pos ha hb hc hl hn
  rw [show y.1 + y.2.1 + (1 - y.1 - y.2.1) = 1 by ring, one_mul] at h3
  rw [setIntegral_congr_fun measurableSet_Ioi fun m _ => slice_eq y m]
  exact (i4P2_m_integral h1 h2 h3).2

/-- **`P''(0)` after the `m`-integral**: an integral of `i4P2SMDens` over `i4SDom4`, with the
density integrable there. -/
theorem i4P2_SM :
    IntegrableOn i4P2SMDens i4SDom4 ∧
      iteratedDeriv 2 i4PInt 0 = ((∫ y in i4SDom4, i4P2SMDens y : ℝ) : ℂ) := by
  obtain ⟨hI, hValue⟩ := i4P2_gauge
  set G : (ℝ × ℝ × ℝ × ℝ) × ℝ → ℝ := fun z =>
    i4SIntegrand i4QuadForm (z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2, z.2) with hG
  have hGI : IntegrableOn G (i4SDom4 ×ˢ Ioi 0) := by
    rw [← measurePreserving_sEquiv.integrableOn_comp_preimage sEquiv.measurableEmbedding,
      preimage_sEquiv]
    exact hI
  have hInt : ∫ x in i4SDom, i4SIntegrand i4QuadForm x = ∫ z in i4SDom4 ×ˢ Ioi 0, G z := by
    rw [← measurePreserving_sEquiv.setIntegral_preimage_emb sEquiv.measurableEmbedding G,
      preimage_sEquiv]
    rfl
  have hslice : EqOn (fun y => ∫ m in Ioi 0, G (y, m)) i4P2SMDens i4SDom4 :=
    fun y hy => slice_integral hy
  refine ⟨?_, ?_⟩
  · have h := hGI
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    exact (show IntegrableOn (fun y => ∫ m in Ioi 0, G (y, m)) i4SDom4 volume from
      h.integral_prod_left).congr_fun hslice measurableSet_i4SDom4
  · rw [hValue, hInt,
      Measure.volume_eq_prod, setIntegral_prod G (by rwa [← Measure.volume_eq_prod]),
      setIntegral_congr_fun measurableSet_i4SDom4 hslice]

/-! ### The logarithmic density in the variable `t` -/

/-- The numerator of the squared-log density after the photon integration. -/
noncomputable def i4P2UnitMoment (A r : ℝ) : ℝ :=
  ∫ x in Ioo 0 1, i4P2UnitIntegrand A r x

/-- The logarithmic moment density after changing the photon parameter `n` to `t`. -/
noncomputable def i4P2TDens (a b c l t : ℝ) : ℝ :=
  i4SP a b c t / i4SN a b c l ^ 2 *
    i4P2UnitMoment
      (log (((a + b) * c + t) * i4SN a b c l ^ 2 / ((a + b) ^ 2 * (l - t))))
      (((a + b) * c + t) / (a + b + t))

/-- The density in the `t` coordinate, including the Jacobian. -/
theorem i4P2_t_dens {a b c l t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) (hl : 0 < l) (ht : t ∈ Ioo (i4STmin a b c l) l) :
    i4STJac a b c l t *
        i4P2SMVal (i4SU1 a b c l (i4SNofT a b c l t)) (i4SU2 a b c l (i4SNofT a b c l t)) =
      i4P2TDens a b c l t := by
  have hn : 0 < i4SNofT a b c l t := by
    have h := mem_image_of_mem (i4SNofT a b c l) ht
    rw [i4SNofT_image ha hb hc hl] at h
    exact h
  obtain ⟨hU1, hU2, -⟩ := i4SU_pos ha hb hc hl hn
  obtain ⟨e1, e2⟩ := i4SU_NofT ha hb habc ht.2
  have hN := i4SN_pos ha hb hc hl
  have hs := sub_pos.mpr ht.2
  have hLam : 0 < a + b := by positivity
  have hP : 0 < i4SN a b c l ^ 2 / ((a + b) ^ 2 * (l - t)) := by positivity
  rw [e1, mul_div_assoc] at hU1
  rw [e2, mul_div_assoc] at hU2
  have h1 := pos_of_mul_pos_left hU1 hP.le
  have h2 := pos_of_mul_pos_left hU2 hP.le
  unfold i4P2SMVal i4P2TDens
  rw [e1, e2]
  have eR : ((a + b) * c + t) * i4SN a b c l ^ 2 / ((a + b) ^ 2 * (l - t)) /
        ((a + b + t) * i4SN a b c l ^ 2 / ((a + b) ^ 2 * (l - t))) =
      ((a + b) * c + t) / (a + b + t) := by
    field_simp
  rw [eR, ← i4P2UnitMoment]
  unfold i4SP i4STJac
  field_simp

/-- **The fiber at fixed `(a, b, l)`**: integrability and the value of the `n`-integral in the
variable `t`, for the density and for its absolute value. -/
theorem i4P2_t_fiber {a b c l : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) (hl : 0 < l) :
    (IntegrableOn (fun n => i4P2SMVal (i4SU1 a b c l n) (i4SU2 a b c l n)) (Ioi 0) ↔
        IntegrableOn (i4P2TDens a b c l) (Ioo (i4STmin a b c l) l)) ∧
      (∫ n in Ioi 0, i4P2SMVal (i4SU1 a b c l n) (i4SU2 a b c l n) =
        ∫ t in Ioo (i4STmin a b c l) l, i4P2TDens a b c l t) ∧
      ∫ n in Ioi 0, ‖i4P2SMVal (i4SU1 a b c l n) (i4SU2 a b c l n)‖ =
        ∫ t in Ioo (i4STmin a b c l) l, ‖i4P2TDens a b c l t‖ := by
  have hD := fun t (ht : t ∈ Ioo (i4STmin a b c l) l) => i4P2_t_dens ha hb hc habc hl ht
  obtain ⟨hI, hE⟩ := i4ST_subst ha hb hc hl
    (fun n => i4P2SMVal (i4SU1 a b c l n) (i4SU2 a b c l n))
  obtain ⟨-, hE'⟩ := i4ST_subst ha hb hc hl
    (fun n => ‖i4P2SMVal (i4SU1 a b c l n) (i4SU2 a b c l n)‖)
  refine ⟨hI.trans (integrableOn_congr_fun hD measurableSet_Ioo), ?_, ?_⟩
  · rw [hE]; exact setIntegral_congr_fun measurableSet_Ioo hD
  · rw [hE']
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    show _ = _
    rw [← hD t ht, norm_mul, Real.norm_of_nonneg (i4STJac_pos ha hb hc hl ht.2).le]

/-! ### Fubini on the transformed region -/

/-- The photon-integrated square as a function of `(l,n)`. -/
noncomputable def i4P2SG (a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  i4P2SMVal (i4SU1 a b c p.1 p.2) (i4SU2 a b c p.1 p.2)

/-- The `(l,n)`-integral in the coordinates `(t,l)`. -/
noncomputable def i4P2Omega (a b c : ℝ) : ℝ :=
  ∫ t, ∫ l in i4SLSec a b c t, i4P2TDens a b c l t

theorem measurable_i4P2UnitMoment : Measurable fun p : ℝ × ℝ => i4P2UnitMoment p.1 p.2 := by
  have hm : Measurable fun z : (ℝ × ℝ) × ℝ => i4P2UnitIntegrand z.1.1 z.1.2 z.2 := by
    unfold i4P2UnitIntegrand
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo 0 1))).measurable

theorem measurable_i4P2TDens (a b c : ℝ) :
    Measurable fun p : ℝ × ℝ => i4P2TDens a b c p.1 p.2 := by
  let u (p : ℝ × ℝ) := log (((a + b) * c + p.2) * i4SN a b c p.1 ^ 2 /
    ((a + b) ^ 2 * (p.1 - p.2)))
  let r (p : ℝ × ℝ) := ((a + b) * c + p.2) / (a + b + p.2)
  have hu : Measurable u := by dsimp [u, i4SN]; fun_prop
  have hr : Measurable r := by dsimp [r]; fun_prop
  have hp : Measurable fun p : ℝ × ℝ => i4SP a b c p.2 / i4SN a b c p.1 ^ 2 := by
    unfold i4SP i4SN
    fun_prop
  exact hp.mul (measurable_i4P2UnitMoment.comp (hu.prodMk hr))

/-- **The region swap at fixed `(a, b, c)`.** -/
theorem i4P2_t_swap {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1)
    (hG : IntegrableOn (i4P2SG a b c) (Ioi 0 ×ˢ Ioi 0)) :
    (∀ᵐ t, IntegrableOn (fun l => i4P2TDens a b c l t) (i4SLSec a b c t)) ∧
      Integrable (fun t => ∫ l in i4SLSec a b c t, i4P2TDens a b c l t) ∧
      ∫ p in Ioi 0 ×ˢ Ioi 0, i4P2SG a b c p = i4P2Omega a b c := by
  set Gt := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (i4P2SG a b c) with hGt_def
  set Ft := (i4SR a b c).indicator (fun p : ℝ × ℝ => i4P2TDens a b c p.1 p.2) with hFt_def
  have hmQ : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hGt : Integrable Gt (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hmQ).2 hG
  have hsecG : ∀ l, 0 < l → ∀ n, Gt (l, n) = (Ioi 0).indicator (fun n => i4P2SG a b c (l, n)) n :=
    fun l hl n => by
      by_cases hn : 0 < n
      · simp [hGt_def, indicator, hl, hn]
      · simp [hGt_def, hn]
  have hsecG0 : ∀ l, ¬ 0 < l → ∀ n, Gt (l, n) = 0 := fun l hl n => by
    simp [hGt_def, hl]
  have hsecF : ∀ l, 0 < l → ∀ t, Ft (l, t) =
      (Ioo (i4STmin a b c l) l).indicator (fun t => i4P2TDens a b c l t) t := fun l hl t => by
    simp only [hFt_def, indicator, i4SR, mem_ofPred_eq, mem_Ioo, hl, true_and]
  have hsecF0 : ∀ l, ¬ 0 < l → ∀ t, Ft (l, t) = 0 := fun l hl t => by
    simp [hFt_def, i4SR, hl]
  have hcolF : ∀ l t, Ft (l, t) =
      (i4SLSec a b c t).indicator (fun l => i4P2TDens a b c l t) l := fun l t => by
    by_cases h : 0 < l ∧ i4STmin a b c l < t ∧ t < l <;>
      simp [hFt_def, indicator, i4SR, i4SLSec, h]
  have hmF : AEStronglyMeasurable Ft (volume.prod volume) :=
    ((measurable_i4P2TDens a b c).indicator (measurableSet_i4SR a b c)).aestronglyMeasurable
  obtain ⟨hG1, hG2⟩ := (integrable_prod_iff hGt.aestronglyMeasurable).1 hGt
  have hnorm : ∀ l, ∫ n, ‖Gt (l, n)‖ = ∫ t, ‖Ft (l, t)‖ := fun l => by
    by_cases hl : 0 < l
    · simp_rw [hsecG l hl, hsecF l hl, norm_indicator_eq_indicator_norm]
      rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioo]
      exact (i4P2_t_fiber ha hb hc habc hl).2.2
    · simp [hsecG0 l hl, hsecF0 l hl]
  have hFt : Integrable Ft (volume.prod volume) := by
    rw [integrable_prod_iff hmF]
    refine ⟨hG1.mono fun l hl => ?_, hG2.congr (ae_of_all _ hnorm)⟩
    by_cases hl0 : 0 < l
    · have e : (fun t => Ft (l, t)) =
          (Ioo (i4STmin a b c l) l).indicator (fun t => i4P2TDens a b c l t) :=
        funext (hsecF l hl0)
      have eG : (fun n => Gt (l, n)) = (Ioi 0).indicator (fun n => i4P2SG a b c (l, n)) :=
        funext (hsecG l hl0)
      rw [e, integrable_indicator_iff measurableSet_Ioo]
      rw [eG, integrable_indicator_iff measurableSet_Ioi] at hl
      exact (i4P2_t_fiber ha hb hc habc hl0).1.1 hl
    · have e : (fun t => Ft (l, t)) = 0 := funext (hsecF0 l hl0)
      rw [e]; exact integrable_zero _ _ _
  have hrow : ∀ l, ∫ n, Gt (l, n) = ∫ t, Ft (l, t) := fun l => by
    by_cases hl : 0 < l
    · simp_rw [hsecG l hl, hsecF l hl]
      rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioo]
      exact (i4P2_t_fiber ha hb hc habc hl).2.1
    · simp [hsecG0 l hl, hsecF0 l hl]
  have hcol : ∀ t, ∫ l, Ft (l, t) = ∫ l in i4SLSec a b c t, i4P2TDens a b c l t := fun t => by
    simp_rw [hcolF]
    rw [integral_indicator (measurableSet_i4SLSec a b c t)]
  refine ⟨hFt.prod_left_ae.mono fun t ht => ?_, ?_, ?_⟩
  · have e : (fun l => Ft (l, t)) = (i4SLSec a b c t).indicator (fun l => i4P2TDens a b c l t) :=
      funext fun l => hcolF l t
    rw [e, integrable_indicator_iff (measurableSet_i4SLSec a b c t)] at ht
    exact ht
  · simp_rw [← hcol]
    exact hFt.integral_prod_right
  · rw [← integral_indicator hmQ, Measure.volume_eq_prod, integral_prod _ hGt]
    simp_rw [hrow]
    rw [integral_integral_swap (f := fun l t => Ft (l, t)) hFt]
    unfold i4P2Omega
    simp_rw [hcol]

private theorem preimage_prodAssoc :
    MeasurableEquiv.prodAssoc ⁻¹' i4SDom4 = i4STri ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  ext ⟨⟨a, b⟩, l, n⟩
  simp only [mem_preimage, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply,
    i4SDom4, i4STri, mem_prod, mem_ofPred_eq, mem_Ioi]
  tauto

/-- **`P''(0)` as an integral of `i4P2Omega` over the triangle**, with the integrability facts that
the evaluation of `i4P2Omega` needs. -/
theorem i4P2_Omega :
    (∀ᵐ q ∂(volume.restrict i4STri), IntegrableOn (i4P2SG q.1 q.2 (1 - q.1 - q.2))
        (Ioi 0 ×ˢ Ioi 0)) ∧
      (∀ᵐ q ∂(volume.restrict i4STri), (∀ᵐ t, IntegrableOn
        (fun l => i4P2TDens q.1 q.2 (1 - q.1 - q.2) l t) (i4SLSec q.1 q.2 (1 - q.1 - q.2) t)) ∧
        Integrable (fun t => ∫ l in i4SLSec q.1 q.2 (1 - q.1 - q.2) t,
          i4P2TDens q.1 q.2 (1 - q.1 - q.2) l t)) ∧
      IntegrableOn (fun q : ℝ × ℝ => i4P2Omega q.1 q.2 (1 - q.1 - q.2)) i4STri ∧
      iteratedDeriv 2 i4PInt 0 = ((∫ q in i4STri, i4P2Omega q.1 q.2 (1 - q.1 - q.2) : ℝ) : ℂ) := by
  obtain ⟨hI, hE⟩ := i4P2_SM
  have hmp : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × (ℝ × ℝ)) := volume_preserving_prodAssoc
  set f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => i4P2SG z.1.1 z.1.2 (1 - z.1.1 - z.1.2) z.2 with hf
  have hcomp : i4P2SMDens ∘ MeasurableEquiv.prodAssoc = f := rfl
  have hfI : IntegrableOn f (i4STri ×ˢ (Ioi 0 ×ˢ Ioi 0)) := by
    rw [← hcomp, ← preimage_prodAssoc,
      hmp.integrableOn_comp_preimage MeasurableEquiv.prodAssoc.measurableEmbedding]
    exact hI
  have hfE : ∫ y in i4SDom4, i4P2SMDens y = ∫ z in i4STri ×ˢ (Ioi 0 ×ˢ Ioi 0), f z := by
    rw [← hcomp, ← preimage_prodAssoc]
    exact (hmp.setIntegral_preimage_emb MeasurableEquiv.prodAssoc.measurableEmbedding
      i4P2SMDens i4SDom4).symm
  have hfI' := hfI
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hfI'
  have hae : ∀ᵐ q ∂(volume.restrict i4STri), IntegrableOn (i4P2SG q.1 q.2 (1 - q.1 - q.2))
      (Ioi 0 ×ˢ Ioi 0) := hfI'.prod_right_ae
  have hae2 : ∀ᵐ q ∂(volume.restrict i4STri),
      ∫ p in Ioi 0 ×ˢ Ioi 0, i4P2SG q.1 q.2 (1 - q.1 - q.2) p = i4P2Omega q.1 q.2 (1 - q.1 - q.2) ∧
      ((∀ᵐ t, IntegrableOn (fun l => i4P2TDens q.1 q.2 (1 - q.1 - q.2) l t)
        (i4SLSec q.1 q.2 (1 - q.1 - q.2) t)) ∧
        Integrable (fun t => ∫ l in i4SLSec q.1 q.2 (1 - q.1 - q.2) t,
          i4P2TDens q.1 q.2 (1 - q.1 - q.2) l t)) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_i4STri] with q hq hT
    obtain ⟨h1, h2, h3⟩ := hT
    have hs := i4P2_t_swap h1 h2 (by linarith) (by ring) hq
    exact ⟨hs.2.2, hs.1, hs.2.1⟩
  have hInner : IntegrableOn (fun q : ℝ × ℝ => ∫ p in Ioi 0 ×ˢ Ioi 0, f (q, p)) i4STri :=
    hfI'.integral_prod_left
  refine ⟨hae, hae2.mono fun q hq => hq.2, ?_, ?_⟩
  · exact hInner.congr_fun_ae (hae2.mono fun q hq => hq.1)
  · rw [hE, hfE, Measure.volume_eq_prod, setIntegral_prod f
      (by rwa [← Measure.volume_eq_prod]), integral_congr_ae (hae2.mono fun q hq => hq.1)]

/-! ### The bounded coordinate of the section -/

/-- The bounded coordinate of the section at fixed `t`. -/
noncomputable def i4P2LCoord (a b c t l : ℝ) : ℝ :=
  (b + c) * (l - t) / i4SN a b c l

/-- The lower endpoint in the bounded coordinate. -/
noncomputable def i4P2LLo (a b c t : ℝ) : ℝ :=
  i4P2LCoord a b c t (max 0 t)

/-- The upper endpoint in the bounded coordinate for a nonempty section. -/
noncomputable def i4P2LHi (a b c t : ℝ) : ℝ :=
  if 0 < i4SAl a b c t then i4SNt a b c t / ((a + b) * a) else 1

private theorem coord_eq {a b c t l : ℝ} (hN : i4SN a b c l ≠ 0) :
    i4P2LCoord a b c t l = 1 - i4SNt a b c t / i4SN a b c l := by
  unfold i4P2LCoord
  rw [sub_div' hN]
  congr 1
  unfold i4SNt i4SN
  ring

private theorem coord_deriv {a b c t l : ℝ} (hN : i4SN a b c l ≠ 0) :
    HasDerivAt (i4P2LCoord a b c t)
      ((b + c) * i4SNt a b c t / i4SN a b c l ^ 2) l := by
  have hN' : HasDerivAt (i4SN a b c) (b + c) l := by
    unfold i4SN
    simpa only [mul_one] using ((hasDerivAt_id' l).const_mul (b + c)).const_add ((a + b) * c)
  have h := (((hasDerivAt_id' l).sub_const t).const_mul (b + c)).div hN' hN
  refine h.congr_deriv ?_
  congr 1
  unfold i4SN i4SNt
  ring

private theorem coord_mono {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hNt : 0 < i4SNt a b c t) :
    StrictMonoOn (i4P2LCoord a b c t) (Ici (max 0 t)) := by
  intro l hl l' hl' hll'
  have hN := i4SN_pos_of_nonneg ha hb hc ((le_max_left 0 t).trans hl)
  have hN' := i4SN_pos_of_nonneg ha hb hc ((le_max_left 0 t).trans hl')
  rw [coord_eq hN.ne', coord_eq hN'.ne', sub_lt_sub_iff_left]
  apply div_lt_div_of_pos_left hNt hN
  unfold i4SN
  gcongr

theorem i4P2_l_section_empty {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) (hB : i4SBe a b c t ≤ 0) :
    i4SLSec a b c t = ∅ := by
  ext l
  rw [mem_i4SLSec ha hb hc habc, mem_empty_iff_false, iff_false]
  rintro ⟨hl, -, h⟩
  by_cases hA : i4SAl a b c t ≤ 0
  · exact (not_lt_of_ge hB) (i4SBe_pos_of_Al ha hb hc hA)
  · exact hB.not_gt ((mul_pos (lt_of_not_ge hA) hl).trans h)

private theorem coord_upper {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < i4SAl a b c t) (hB : 0 < i4SBe a b c t) :
    i4P2LCoord a b c t (i4SBe a b c t / i4SAl a b c t) =
      i4SNt a b c t / ((a + b) * a) := by
  have hN := i4SN_pos ha hb hc (div_pos hB hA)
  unfold i4P2LCoord
  have hNt := i4SNt_pos ha hb hc hB
  have h : (a + b) * (a - c) - (b + c) * t ≠ 0 := by
    have h' := hA.ne'
    unfold i4SAl at h'
    exact right_ne_zero_of_mul h'
  rw [div_eq_div_iff hN.ne' (by positivity)]
  unfold i4SBe i4SAl i4SN i4SNt at *
  field_simp [h]
  ring

/-- The complete image of a nonempty section in the bounded coordinate. -/
theorem i4P2_l_image {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) (hB : 0 < i4SBe a b c t) :
    i4P2LCoord a b c t '' i4SLSec a b c t =
      Ioo (i4P2LLo a b c t) (i4P2LHi a b c t) := by
  have hNt := i4SNt_pos ha hb hc hB
  have hm := coord_mono ha hb hc hNt
  have hcont : ContinuousOn (i4P2LCoord a b c t) (Ici (max 0 t)) := by
    intro l hl
    exact (coord_deriv (i4SN_pos_of_nonneg ha hb hc
      ((le_max_left 0 t).trans hl)).ne').continuousAt.continuousWithinAt
  unfold i4P2LLo i4P2LHi
  by_cases hA : 0 < i4SAl a b c t
  · have hsec : i4SLSec a b c t = Ioo (max 0 t) (i4SBe a b c t / i4SAl a b c t) := by
      ext l
      rw [mem_i4SLSec ha hb hc habc, mem_Ioo, max_lt_iff, lt_div_iff₀ hA, mul_comm l]
      tauto
    have hle : max 0 t ≤ i4SBe a b c t / i4SAl a b c t := by
      rw [max_le_iff, le_div_iff₀ hA, le_div_iff₀ hA, zero_mul]
      have e : i4SBe a b c t - t * i4SAl a b c t = i4SNt a b c t ^ 2 := by
        unfold i4SBe i4SAl i4SNt
        ring
      exact ⟨hB.le, by linarith only [sq_nonneg (i4SNt a b c t), e]⟩
    rw [hsec, ite_eq_left hA, ← coord_upper ha hb hc hA hB]
    exact (hcont.mono Icc_subset_Ici_self).image_Ioo_of_strictMonoOn hle
      (hm.mono Icc_subset_Ici_self)
  · have hsec : i4SLSec a b c t = Ioi (max 0 t) := by
      ext l
      rw [mem_i4SLSec ha hb hc habc, mem_Ioi, max_lt_iff]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2,
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hA) h.1.le).trans_lt hB⟩⟩
    have hNlim : Tendsto (i4SN a b c) atTop atTop := by
      unfold i4SN
      have hk : 0 < b + c := by positivity
      exact tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hk)
    have hlim : Tendsto (i4P2LCoord a b c t) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (hNlim.inv_tendsto_atTop.const_mul (i4SNt a b c t))
      simp only [mul_zero, sub_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with l hl
      rw [coord_eq (i4SN_pos_of_nonneg ha hb hc hl).ne', div_eq_mul_inv]
      rfl
    rw [hsec, ite_eq_right hA]
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      have hl0 : 0 ≤ l := (le_max_left 0 t).trans (le_of_lt hl)
      have hN := i4SN_pos_of_nonneg ha hb hc hl0
      refine ⟨hm le_rfl hl.le hl, ?_⟩
      rw [coord_eq hN.ne']
      exact sub_lt_self _ (div_pos hNt hN)
    · intro hx
      obtain ⟨u, hu, hxu⟩ := ((eventually_gt_atTop (max 0 t)).and
        (hlim.eventually (Ioi_mem_nhds hx.2))).exists
      have hImg := (hcont.mono (Icc_subset_Ici_self (a := u))).image_Ioo_of_strictMonoOn
        hu.le (hm.mono Icc_subset_Ici_self)
      have hmX := (show x ∈ Ioo (i4P2LCoord a b c t (max 0 t)) (i4P2LCoord a b c t u)
        from ⟨hx.1, hxu⟩)
      rw [← hImg] at hmX
      exact image_mono (fun _ hl => hl.1) hmX

/-- The bounded coordinate has ordered endpoints in the closed unit interval. -/
theorem i4P2_l_bounds {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hB : 0 < i4SBe a b c t) :
    0 ≤ i4P2LLo a b c t ∧ i4P2LLo a b c t < i4P2LHi a b c t ∧ i4P2LHi a b c t ≤ 1 := by
  have hNt := i4SNt_pos ha hb hc hB
  have hN := i4SN_pos_of_nonneg ha hb hc (le_max_left 0 t)
  have hlo : 0 ≤ i4P2LLo a b c t := by
    unfold i4P2LLo i4P2LCoord
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (le_max_right _ _))) hN.le
  refine ⟨hlo, ?_⟩
  by_cases hA : 0 < i4SAl a b c t
  · have hU : max 0 t < i4SBe a b c t / i4SAl a b c t := by
      rw [max_lt_iff, lt_div_iff₀ hA, lt_div_iff₀ hA, zero_mul]
      have e : i4SBe a b c t - t * i4SAl a b c t = i4SNt a b c t ^ 2 := by
        unfold i4SBe i4SAl i4SNt
        ring
      exact ⟨hB, by linarith only [pow_pos hNt 2, e]⟩
    unfold i4P2LLo i4P2LHi
    rw [ite_eq_left hA, ← coord_upper ha hb hc hA hB]
    refine ⟨coord_mono ha hb hc hNt le_rfl hU.le hU, ?_⟩
    rw [coord_eq (i4SN_pos ha hb hc (div_pos hB hA)).ne']
    exact sub_le_self _ (div_pos hNt (i4SN_pos ha hb hc (div_pos hB hA))).le
  · unfold i4P2LLo i4P2LHi
    rw [ite_eq_right hA, coord_eq hN.ne']
    exact ⟨sub_lt_self _ (div_pos hNt hN), le_rfl⟩

/-- Weighted substitution on a nonempty section, for any integrand in the bounded coordinate. -/
theorem i4P2_l_subst {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) (hB : 0 < i4SBe a b c t) (f : ℝ → ℝ) :
    (∫ l in i4SLSec a b c t, f (i4P2LCoord a b c t l) / i4SN a b c l ^ 2) =
      (∫ x in Ioo (i4P2LLo a b c t) (i4P2LHi a b c t), f x) /
        ((b + c) * i4SNt a b c t) := by
  have hNt := i4SNt_pos ha hb hc hB
  have hk : 0 < b + c := by positivity
  have hs : i4SLSec a b c t ⊆ Ici (max 0 t) := by
    intro l hl
    obtain ⟨hl0, hlt, -⟩ := (mem_i4SLSec ha hb hc habc).1 hl
    exact max_le hl0.le hlt.le
  have hn (l : ℝ) (hl : l ∈ i4SLSec a b c t) : 0 < i4SN a b c l :=
    i4SN_pos_of_nonneg ha hb hc ((le_max_left 0 t).trans (hs hl))
  have hd (l : ℝ) (hl : l ∈ i4SLSec a b c t) :=
    (coord_deriv (t := t) (hn l hl).ne').hasDerivWithinAt (s := i4SLSec a b c t)
  have v := integral_image_eq_integral_abs_deriv_smul (measurableSet_i4SLSec a b c t)
    hd ((coord_mono ha hb hc hNt).injOn.mono hs) f
  rw [i4P2_l_image ha hb hc habc hB] at v
  rw [v, ← integral_div]
  refine setIntegral_congr_fun (measurableSet_i4SLSec a b c t) fun l hl => ?_
  dsimp
  rw [abs_of_pos (div_pos (mul_pos hk hNt) (pow_pos (hn l hl) 2))]
  field_simp

/-- The part of `log U₂` independent of the bounded coordinate. -/
noncomputable def i4P2LLogBase (a b c t : ℝ) : ℝ :=
  log ((b + c) * i4SNt a b c t * ((a + b) * c + t) / (a + b) ^ 2)

/-- The logarithm of `U₂` separates into a constant and the two endpoint logarithms. -/
theorem i4P2_l_log {a b c t l : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) (hl : l ∈ i4SLSec a b c t) :
    log (((a + b) * c + t) * i4SN a b c l ^ 2 / ((a + b) ^ 2 * (l - t))) =
      i4P2LLogBase a b c t - log (i4P2LCoord a b c t l) -
        log (1 - i4P2LCoord a b c t l) := by
  obtain ⟨hl0, hlt, hAl⟩ := (mem_i4SLSec ha hb hc habc).1 hl
  have hB : 0 < i4SBe a b c t := by
    by_cases hA : i4SAl a b c t ≤ 0
    · exact i4SBe_pos_of_Al ha hb hc hA
    · exact (mul_pos (lt_of_not_ge hA) hl0).trans hAl
  have hNt := i4SNt_pos ha hb hc hB
  have hN := i4SN_pos ha hb hc hl0
  have hk : 0 < b + c := by positivity
  have hLam : 0 < a + b := by positivity
  have hs := sub_pos.mpr hlt
  have hn : 0 < i4SNofT a b c l t := by
    have hv := mem_image_of_mem (i4SNofT a b c l)
      (show t ∈ Ioo (i4STmin a b c l) l from ⟨hl.2.1, hlt⟩)
    rwa [i4SNofT_image ha hb hc hl0] at hv
  have hQ := (i4SU_pos ha hb hc hl0 hn).2.1
  rw [(i4SU_NofT ha hb habc hlt).2, mul_div_assoc] at hQ
  have hA := pos_of_mul_pos_left hQ
    (show 0 ≤ i4SN a b c l ^ 2 / ((a + b) ^ 2 * (l - t)) by positivity)
  set x := i4P2LCoord a b c t l with hx
  have ex : x = (b + c) * (l - t) / i4SN a b c l := rfl
  have ex1 : 1 - x = i4SNt a b c t / i4SN a b c l := by
    rw [hx, coord_eq hN.ne', sub_sub_cancel]
  have hx0 : 0 < x := by rw [ex]; positivity
  have hx1 : 0 < 1 - x := by rw [ex1]; positivity
  have e : ((a + b) * c + t) * i4SN a b c l ^ 2 / ((a + b) ^ 2 * (l - t)) =
      ((b + c) * i4SNt a b c t * ((a + b) * c + t) / (a + b) ^ 2) / (x * (1 - x)) := by
    rw [ex1, ex]
    field_simp
  rw [e, log_div (by positivity) (mul_pos hx0 hx1).ne', log_mul hx0.ne' hx1.ne',
    i4P2LLogBase, sub_sub]

/-- The bounded-coordinate formula for a moment depending on `log U₂` and `U₂/U₁`. -/
noncomputable def i4P2LReduced (f : ℝ → ℝ → ℝ) (a b c t : ℝ) : ℝ :=
  if 0 < i4SBe a b c t then
    i4SP a b c t / ((b + c) * i4SNt a b c t) *
      ∫ x in Ioo (i4P2LLo a b c t) (i4P2LHi a b c t),
        f (i4P2LLogBase a b c t - log x - log (1 - x))
          (((a + b) * c + t) / (a + b + t))
  else 0

/-- Apply the bounded-coordinate formula to any moment of the two arguments. -/
theorem i4P2_l_reduce (f : ℝ → ℝ → ℝ) {a b c t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1) :
    (∫ l in i4SLSec a b c t, i4SP a b c t / i4SN a b c l ^ 2 *
      f (log (((a + b) * c + t) * i4SN a b c l ^ 2 / ((a + b) ^ 2 * (l - t))))
        (((a + b) * c + t) / (a + b + t))) = i4P2LReduced f a b c t := by
  by_cases hB : 0 < i4SBe a b c t
  · let G (x : ℝ) := f (i4P2LLogBase a b c t - log x - log (1 - x))
      (((a + b) * c + t) / (a + b + t))
    have e : EqOn (fun l => i4SP a b c t / i4SN a b c l ^ 2 *
        f (log (((a + b) * c + t) * i4SN a b c l ^ 2 / ((a + b) ^ 2 * (l - t))))
          (((a + b) * c + t) / (a + b + t)))
        (fun l => i4SP a b c t * (G (i4P2LCoord a b c t l) / i4SN a b c l ^ 2))
        (i4SLSec a b c t) := by
      intro l hl
      dsimp only [G]
      rw [i4P2_l_log ha hb hc habc hl]
      ring
    rw [setIntegral_congr_fun (measurableSet_i4SLSec a b c t) e, integral_const_mul,
      i4P2_l_subst ha hb hc habc hB G, i4P2LReduced, ite_eq_left hB]
    rw [mul_div_left_comm, mul_comm _ (i4SP a b c t / _)]
  · rw [i4P2_l_section_empty ha hb hc habc (le_of_not_gt hB), i4P2LReduced, ite_eq_right hB,
      Measure.restrict_empty, integral_zero_measure]

/-! ### Scaling the inner variable to `τ` -/

/-- The bounded-section formula in the scaled variable `τ = t / (a+b)`. -/
noncomputable def i4P2TauReduced (f : ℝ → ℝ → ℝ) (a c τ : ℝ) : ℝ :=
  let k := 1 - a
  let N := c + k * τ
  if 0 < k * (a + c) * τ + c ^ 2 then
    let lo := if 0 ≤ τ then 0 else -(k * τ / c)
    let hi := if 0 < a - c - k * τ then N / a else 1
    ((1 + τ) * (c + τ) * k * N)⁻¹ *
      ∫ x in Ioo lo hi, f (log (k * N * (c + τ)) - log x - log (1 - x)) ((c + τ) / (1 + τ))
  else 0

/-- On the support of the scaled integral, the two bounded endpoints are ordered
and the ratio used in the photon moment lies in the open unit interval. -/
theorem i4P2_tau_domain {a c τ : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1)
    (hτ : 0 < (1 - a) * (a + c) * τ + c ^ 2) :
    let k := 1 - a
    let lo := if 0 ≤ τ then 0 else -(k * τ / c)
    let hi := if 0 < a - c - k * τ then (c + k * τ) / a else 1
    (0 ≤ lo ∧ lo < hi ∧ hi ≤ 1) ∧ 0 < (c + τ) / (1 + τ) ∧ (c + τ) / (1 + τ) < 1 := by
  have hk : 0 < 1 - a := by linarith
  have hc1 : c < 1 := by linarith
  have hgap : 0 < (1 - a) * (a + c) - c := by
    have e : (1 - a) * (a + c) - c = a * (1 - (a + c)) := by ring
    rw [e]
    exact mul_pos ha (sub_pos.mpr hac)
  have hp : 0 < (1 - a) * (a + c) * (τ + c) := by
    nlinarith only [hτ, mul_pos hc hgap]
  have ht : 0 < c + τ := by
    have := pos_of_mul_pos_right hp (mul_pos hk (add_pos ha hc)).le
    linarith
  have h1 : 0 < 1 + τ := by linarith
  have hN : 0 < c + (1 - a) * τ := by
    nlinarith only [mul_pos hk ht, mul_pos ha hc]
  dsimp only
  refine ⟨?_, div_pos ht h1, (div_lt_one h1).mpr (by linarith)⟩
  by_cases hlo : 0 ≤ τ
  · rw [ite_eq_left hlo]
    by_cases hhi : 0 < a - c - (1 - a) * τ
    · rw [ite_eq_left hhi]
      exact ⟨le_rfl, div_pos hN ha, (div_le_one ha).mpr (by linarith)⟩
    · rw [ite_eq_right hhi]
      exact ⟨le_rfl, zero_lt_one, le_rfl⟩
  · rw [ite_eq_right hlo]
    have hneg : (1 - a) * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (le_of_not_ge hlo)
    refine ⟨neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hneg hc.le), ?_⟩
    by_cases hhi : 0 < a - c - (1 - a) * τ
    · rw [ite_eq_left hhi]
      refine ⟨?_, (div_le_one ha).mpr (by linarith)⟩
      rw [← neg_div, div_lt_div_iff₀ hc ha]
      nlinarith only [hτ]
    · rw [ite_eq_right hhi]
      refine ⟨?_, le_rfl⟩
      rw [← neg_div, div_lt_one hc]
      linarith

/-- Scaling the inner parameter leaves the outer electron parameters fixed. -/
theorem i4P2_tau_reduce (f : ℝ → ℝ → ℝ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1) (τ : ℝ) :
    (a + b) * i4P2LReduced f a b c ((a + b) * τ) = i4P2TauReduced f a c τ := by
  have hLam : 0 < a + b := by positivity
  have hk : 0 < b + c := by positivity
  have ek : 1 - a = b + c := by linarith
  have eB : i4SBe a b c ((a + b) * τ) =
      (a + b) ^ 2 * ((b + c) * (a + c) * τ + c ^ 2) := by unfold i4SBe; ring
  have eA : i4SAl a b c ((a + b) * τ) =
      ((b + c) * (a + b)) * (a - c - (b + c) * τ) := by unfold i4SAl; ring
  have eN : i4SNt a b c ((a + b) * τ) = (a + b) * (c + (b + c) * τ) := by
    unfold i4SNt
    ring
  have eC : (a + b) * c + (a + b) * τ = (a + b) * (c + τ) := by ring
  have e1 : a + b + (a + b) * τ = (a + b) * (1 + τ) := by ring
  have eBc : (0 < i4SBe a b c ((a + b) * τ)) ↔ (0 < (b + c) * (a + c) * τ + c ^ 2) := by
    rw [eB]
    exact mul_pos_iff_of_pos_left (pow_pos hLam 2)
  unfold i4P2LReduced i4P2TauReduced
  simp only [ek, eBc]
  by_cases hB : 0 < (b + c) * (a + c) * τ + c ^ 2
  · rw [ite_eq_left hB, ite_eq_left hB]
    have eLo : i4P2LLo a b c ((a + b) * τ) = if 0 ≤ τ then 0 else -((b + c) * τ / c) := by
      unfold i4P2LLo i4P2LCoord i4SN
      by_cases hτ : 0 ≤ τ
      · rw [max_eq_right (mul_nonneg hLam.le hτ), sub_self, mul_zero, zero_div, ite_eq_left hτ]
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hLam.le (le_of_not_ge hτ)),
          zero_sub, mul_zero, add_zero, ite_eq_right hτ]
        field_simp
    have eHi : i4P2LHi a b c ((a + b) * τ) =
        if 0 < a - c - (b + c) * τ then (c + (b + c) * τ) / a else 1 := by
      unfold i4P2LHi
      simp only [eA, mul_pos_iff_of_pos_left (mul_pos hk hLam), eN]
      split_ifs
      · rw [mul_div_mul_left _ _ hLam.ne']
      · rfl
    have eLog : i4P2LLogBase a b c ((a + b) * τ) = log ((b + c) * (c + (b + c) * τ) * (c + τ)) := by
      unfold i4P2LLogBase
      rw [eN, eC]
      congr 1
      field_simp
    have eRatio : ((a + b) * c + (a + b) * τ) / (a + b + (a + b) * τ) = (c + τ) / (1 + τ) := by
      rw [eC, e1, mul_div_mul_left _ _ hLam.ne']
    rw [eLo, eHi, eLog, eRatio]
    unfold i4SP
    rw [e1, eC, eN]
    rw [← mul_assoc]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [hLam.ne']
  · rw [ite_eq_right hB, ite_eq_right hB, mul_zero]

/-- The `τ` integral at fixed electron parameters. -/
theorem i4P2_integral_tau (f : ℝ → ℝ → ℝ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1) :
    (∫ t, i4P2LReduced f a b c t) = ∫ τ, i4P2TauReduced f a c τ := by
  have hLam : 0 < a + b := by positivity
  have e : i4P2TauReduced f a c = fun τ =>
      (a + b) * i4P2LReduced f a b c ((a + b) * τ) :=
    funext fun τ => (i4P2_tau_reduce f ha hb hc habc τ).symm
  rw [e, integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hLam),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hLam.ne', one_mul]

/-- The quadratic derivative with the scaled parameter integrated at fixed triangle point. -/
theorem i4P2_Tau :
    (∀ᵐ q ∂(volume.restrict i4STri),
      Integrable (i4P2TauReduced i4P2UnitMoment q.1 (1 - q.1 - q.2))) ∧
    IntegrableOn (fun q : ℝ × ℝ =>
      ∫ τ, i4P2TauReduced i4P2UnitMoment q.1 (1 - q.1 - q.2) τ) i4STri ∧
    iteratedDeriv 2 i4PInt 0 =
      ((∫ q in i4STri, ∫ τ, i4P2TauReduced i4P2UnitMoment q.1 (1 - q.1 - q.2) τ : ℝ) : ℂ) := by
  obtain ⟨-, hae, hI, hE⟩ := i4P2_Omega
  have hKey : ∀ᵐ q ∂(volume.restrict i4STri),
      Integrable (i4P2TauReduced i4P2UnitMoment q.1 (1 - q.1 - q.2)) ∧
      i4P2Omega q.1 q.2 (1 - q.1 - q.2) =
        ∫ τ, i4P2TauReduced i4P2UnitMoment q.1 (1 - q.1 - q.2) τ := by
    filter_upwards [hae, ae_restrict_mem measurableSet_i4STri] with q hq hT
    obtain ⟨ha, hb, hab⟩ := hT
    let c := 1 - q.1 - q.2
    have hc : 0 < c := by dsimp [c]; linarith
    have hs : q.1 + q.2 + c = 1 := by dsimp [c]; ring
    have hLam : 0 < q.1 + q.2 := add_pos ha hb
    have e : (fun t => ∫ l in i4SLSec q.1 q.2 c t, i4P2TDens q.1 q.2 c l t) =
        i4P2LReduced i4P2UnitMoment q.1 q.2 c :=
      funext fun t => i4P2_l_reduce i4P2UnitMoment ha hb hc hs
    have hqI := hq.2
    change Integrable (fun t => ∫ l in i4SLSec q.1 q.2 c t, i4P2TDens q.1 q.2 c l t) at hqI
    rw [e] at hqI
    change Integrable (i4P2TauReduced i4P2UnitMoment q.1 c) ∧
      i4P2Omega q.1 q.2 c = ∫ τ, i4P2TauReduced i4P2UnitMoment q.1 c τ
    refine ⟨?_, ?_⟩
    · have ep : i4P2TauReduced i4P2UnitMoment q.1 c = fun τ =>
          (q.1 + q.2) * i4P2LReduced i4P2UnitMoment q.1 q.2 c ((q.1 + q.2) * τ) :=
        funext fun τ => (i4P2_tau_reduce i4P2UnitMoment ha hb hc hs τ).symm
      rw [ep]
      exact (hqI.comp_mul_left' hLam.ne').const_mul _
    · unfold i4P2Omega
      rw [e]
      exact i4P2_integral_tau i4P2UnitMoment ha hb hc hs
  refine ⟨hKey.mono fun q hq => hq.1, hI.congr_fun_ae (hKey.mono fun q hq => hq.2), ?_⟩
  rw [hE, integral_congr_ae (hKey.mono fun q hq => hq.2)]

end QED.ThreeLoopE

end
