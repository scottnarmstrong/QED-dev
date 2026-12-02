/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5Tri
public import QED.DimReg.ThreeLoopVal8D8FixedScale
import QED.DimReg.ThreeLoopVal8D8ComplexRay
import QED.DimReg.BetaPrimeNested

/-!
# The on-shell triangle as a Schwinger integral

The Schwinger coordinate order is the free photon, the inner electron,
and the photon whose parameter is fixed to one in the projective section.
-/

public section

open Complex MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

private abbrev Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

/-- The triangle Schwinger density at fixed momentum and electron rate. -/
@[expose]
noncomputable def d8I5Triangle (ε : ℂ) (t : ℝ) (w : ℂ) (x : Fin 3 → ℝ) : ℂ :=
  let L := x 2 + x 0 + x 1
  let Z := (((x 1 ^ 2 + x 2 * x 0 * t : ℝ) : ℂ) + (x 2 * x 1 : ℝ) * w) / (L : ℂ)
  (L : ℂ) ^ (ε - 2) * exp (-Z)

private def i5TriScale (p : ℝ × ℝ) : ℝ := 1 + p.1 + p.2

private noncomputable def i5TriRate (t : ℝ) (w : ℂ) (p : ℝ × ℝ) : ℂ :=
  i5X t w p / (i5TriScale p : ℂ)

private theorem i5TriScale_pos {p : ℝ × ℝ} (hp : p ∈ Q) : 0 < i5TriScale p :=
  add_pos (add_pos one_pos hp.1) hp.2

private theorem i5TriRate_re {t : ℝ} {w : ℂ} (hw : w.re = t) (p : ℝ × ℝ) :
    (i5TriRate t w p).re = i5X0 t p / i5TriScale p := by
  rw [i5TriRate, div_eq_mul_inv, ← ofReal_inv, mul_re, ofReal_im, ofReal_re, mul_zero,
    sub_zero, re_i5X hw, div_eq_mul_inv]

private noncomputable def i5Scaled (ε : ℂ) (t : ℝ) (w : ℂ) (p : ℝ × ℝ) (r : ℝ) : ℂ :=
  (i5TriScale p : ℂ) ^ (ε - 2) * ((r : ℂ) ^ ε * exp (-i5TriRate t w p * (r : ℂ)))

private theorem i5Scaled_pull (ε : ℂ) (t : ℝ) (w : ℂ) {x : Fin 3 → ℝ} (hx : x ∈ posOrthant 3) :
    x 2 ^ 2 • d8I5Triangle ε t w (d8FixedScale x) = i5Scaled ε t w (x 0, x 1) (x 2) := by
  let r := x 2
  let p : ℝ × ℝ := (x 0, x 1)
  let L := i5TriScale p
  have H := mem_posOrthant.mp hx
  have hr : 0 < r := H 2
  have hL : 0 < L := i5TriScale_pos (show p ∈ Q from ⟨H 0, H 1⟩)
  have he : r + r * p.1 + r * p.2 = r * L := by unfold L i5TriScale; ring
  have hZ : (↑((r * p.2) ^ 2 + r * (r * p.1) * t) + ↑(r * (r * p.2)) * w) /
      (↑(r * L) : ℂ) = i5TriRate t w p * (r : ℂ) := by
    unfold i5TriRate i5X
    change _ = _ / (L : ℂ) * (r : ℂ)
    push_cast
    field_simp [ofReal_ne_zero.mpr hr.ne', ofReal_ne_zero.mpr hL.ne']
  have hR : (r : ℂ) ^ (2 : ℕ) * (r : ℂ) ^ (ε - 2) = (r : ℂ) ^ ε := by
    rw [← cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.mpr hr.ne')]
    congr 1
    push_cast
    ring
  change r ^ 2 • ((↑(r + r * p.1 + r * p.2) : ℂ) ^ (ε - 2) *
    exp (-((↑((r * p.2) ^ 2 + r * (r * p.1) * t) + ↑(r * (r * p.2)) * w) /
      (↑(r + r * p.1 + r * p.2) : ℂ)))) = _
  rw [he, hZ, ← neg_mul, Complex.real_smul, ofReal_pow, cpow_ofReal_mul hr.le hL.le]
  unfold i5Scaled
  change _ = (L : ℂ) ^ (ε - 2) * ((r : ℂ) ^ ε * _)
  rw [← hR]
  ring

private theorem i5Tri_cpow_div {X : ℂ} (hx : X ≠ 0) {L : ℝ} (hL : 0 < L) (a : ℂ) :
    (X / (L : ℂ)) ^ a = X ^ a * (L : ℂ) ^ (-a) := by
  have hz : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  rw [cpow_neg, div_eq_mul_inv, ← ofReal_inv,
    cpow_def_of_ne_zero (mul_ne_zero hx (ofReal_ne_zero.mpr (inv_ne_zero hL.ne'))),
    log_mul_ofReal _ (inv_pos.mpr hL) _ hx, Real.log_inv, ofReal_neg,
    cpow_def_of_ne_zero hx, cpow_def_of_ne_zero hz, ← exp_neg, ← exp_add,
    ← ofReal_log hL.le]
  congr 1
  ring

private theorem i5Scaled_ray {ε : ℂ} (hε : 0 ≤ ε.re) {t : ℝ} (ht : 0 < t)
    {w : ℂ} (hw : w.re = t) {p : ℝ × ℝ} (hp : p ∈ Q) :
    IntegrableOn (i5Scaled ε t w p) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), i5Scaled ε t w p r) = Gamma (1 + ε) * i5TriF ε t w p := by
  have hZ : 0 < (i5TriRate t w p).re := by
    rw [i5TriRate_re hw]
    exact div_pos (i5X0_pos ht hp) (i5TriScale_pos hp)
  have hA : 0 < (1 + ε).re := by simp; linarith
  have he : 1 + ε - 1 = ε := by ring
  have hN : -(1 + ε) = -1 - ε := by ring
  have H := d8_integrableOn_complex_ray hA hZ
  rw [he] at H
  refine ⟨H.const_mul _, ?_⟩
  have hE := d8_integral_complex_ray hA hZ
  rw [he, hN] at hE
  unfold i5Scaled
  rw [integral_const_mul, hE, i5TriRate, i5Tri_cpow_div (i5X_ne_zero ht hw hp)
    (i5TriScale_pos hp), show -(-1 - ε) = 1 + ε by ring]
  unfold i5TriF
  change _ = Gamma (1 + ε) * ((i5TriScale p : ℂ) ^ (-1 + 2 * ε) * _)
  rw [← show ε - 2 + (1 + ε) = -1 + 2 * ε by ring,
    cpow_add (ε - 2) (1 + ε) (ofReal_ne_zero.mpr (i5TriScale_pos hp).ne')]
  ring

private theorem i5_exp_norm {Z : ℂ} {r : ℝ} :
    ‖exp (-Z * (r : ℂ))‖ = Real.exp (-Z.re * r) := by
  simp [norm_exp, mul_re]

private theorem i5Scaled_norm (ε : ℂ) (t : ℝ) {w : ℂ} (hw : w.re = t) {p : ℝ × ℝ}
    (hp : p ∈ Q) {r : ℝ} (hr : 0 < r) :
    ‖i5Scaled ε t w p r‖ = (i5Scaled (ε.re : ℂ) t (t : ℂ) p r).re := by
  have hL := i5TriScale_pos hp
  have he : i5TriRate t (t : ℂ) p = ((i5TriRate t w p).re : ℂ) := by
    rw [i5TriRate_re hw]
    unfold i5TriRate i5X i5X0
    push_cast
    ring
  unfold i5Scaled
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hL, norm_cpow_eq_rpow_re_of_pos hr,
    i5_exp_norm, he, ← ofReal_ofNat (n := 2), ← ofReal_sub, ← ofReal_cpow hL.le,
    ← ofReal_cpow hr.le, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_mul,
    ← ofReal_mul, ofReal_re, sub_re, ofReal_re]

private theorem i5_integrable_scaled {ε : ℂ} (hε : 0 ≤ ε.re) (hn : ‖ε‖ ≤ 1 / 4) {t : ℝ}
    (ht : 0 < t) {w : ℂ} (hw : w.re = t) :
    Integrable (fun z : (ℝ × ℝ) × ℝ => i5Scaled ε t w z.1 z.2)
      ((volume.restrict Q).prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => i5Scaled ε t w z.1 z.2) := by
    unfold i5Scaled i5TriRate i5TriScale i5X
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp =>
      (i5Scaled_ray hε ht hw hp).1
  · let σ : ℂ := (ε.re : ℂ)
    have hσ : ‖σ‖ ≤ 1 / 4 := by
      simpa only [σ, norm_real, Real.norm_eq_abs] using (abs_re_le_norm ε).trans hn
    have H : IntegrableOn (i5TriF σ t (t : ℂ)) Q := by
      refine ((integrableOn_i5TriDom ht).const_mul (Real.exp (Real.pi / 8))).mono'
        (measurable_i5TriF _ _ _).aestronglyMeasurable
        (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun _ hp =>
          norm_i5TriF_le_dom hσ ht (ofReal_re t) hp)
    exact (H.const_mul (Gamma (1 + σ))).re.congr
      (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp => by
        obtain ⟨hI, he⟩ := i5Scaled_ray (ε := σ) (by simpa [σ] using hε) ht (ofReal_re t) hp
        change (Gamma (1 + σ) * i5TriF σ t (t : ℂ) p).re =
          ∫ r in Ioi (0 : ℝ), ‖i5Scaled ε t w p r‖
        rw [← he, setIntegral_congr_fun measurableSet_Ioi (fun _ hr => i5Scaled_norm ε t hw hp hr)]
        exact (integral_re hI).symm)

private noncomputable def i5TriCoordinates : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
  ((LPChange.splitLast 2).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)).trans MeasurableEquiv.prodComm

private theorem i5TriCoordinates_preserving : MeasurePreserving i5TriCoordinates volume volume :=
  Measure.measurePreserving_swap.comp (((MeasurePreserving.id volume).prod
    (volume_preserving_finTwoArrow ℝ)).comp (LPChange.measurePreserving_splitLast (m := 2)))

private theorem i5TriCoordinates_dom :
    i5TriCoordinates ⁻¹' (Q ×ˢ Ioi 0) = posOrthant 3 := by
  ext x
  rw [mem_posOrthant]
  change (0 < x 0 ∧ 0 < x 1) ∧ 0 < x 2 ↔ _
  constructor
  · intro hx i
    fin_cases i
    · exact hx.1.1
    · exact hx.1.2
    · exact hx.2
  · intro hx
    exact ⟨⟨hx 0, hx 1⟩, hx 2⟩

/-- The Schwinger triangle reduces to the master triangle with its Gamma factor. -/
theorem d8_integral_i5Triangle {ε : ℂ} (hε : 0 ≤ ε.re) (hn : ‖ε‖ ≤ 1 / 4) {t : ℝ}
    (ht : 0 < t) {w : ℂ} (hw : w.re = t) :
    IntegrableOn (d8I5Triangle ε t w) (posOrthant 3) ∧
      (∫ x in posOrthant 3, d8I5Triangle ε t w x) = Gamma (1 + ε) * i5Tri ε t w := by
  let f := d8I5Triangle ε t w
  let g (z : (ℝ × ℝ) × ℝ) := i5Scaled ε t w z.1 z.2
  have hI := i5_integrable_scaled hε hn ht hw
  change Integrable g _ at hI
  have hG : IntegrableOn g (Q ×ˢ Ioi 0) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hI
  have hM := measurableSet_posOrthant 3
  have hE (x : Fin 3 → ℝ) (hx : x ∈ posOrthant 3) :
      x 2 ^ 2 • f (d8FixedScale x) = g (i5TriCoordinates x) := i5Scaled_pull ε t w hx
  refine ⟨(d8_fixed_scale_change f).1.mpr ?_, ?_⟩
  · have H := (i5TriCoordinates_preserving.integrableOn_comp_preimage
      i5TriCoordinates.measurableEmbedding).mpr hG
    rw [i5TriCoordinates_dom] at H
    exact H.congr_fun (fun x hx => (hE x hx).symm) hM
  · change (∫ x in posOrthant 3, f x) = _
    rw [(d8_fixed_scale_change f).2, setIntegral_congr_fun hM hE, ← i5TriCoordinates_dom,
      i5TriCoordinates_preserving.setIntegral_preimage_emb i5TriCoordinates.measurableEmbedding g,
      Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod g hI,
      setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi)
        (fun p hp => (i5Scaled_ray hε ht hw hp).2), integral_const_mul, i5Tri_eq]

/-- Absolute values restore the real exponent and rate in the triangle. -/
theorem d8_integral_norm_i5Triangle {ε : ℂ} (hε : 0 ≤ ε.re) (hn : ‖ε‖ ≤ 1 / 4) {t : ℝ}
    (ht : 0 < t) {w : ℂ} (hw : w.re = t) :
    (∫ x in posOrthant 3, ‖d8I5Triangle ε t w x‖) =
      (Gamma (1 + (ε.re : ℂ)) * i5Tri (ε.re : ℂ) t (t : ℂ)).re := by
  let σ : ℂ := (ε.re : ℂ)
  have hσ : ‖σ‖ ≤ 1 / 4 := by
    simpa only [σ, norm_real, Real.norm_eq_abs] using (abs_re_le_norm ε).trans hn
  obtain ⟨hI, hE⟩ := d8_integral_i5Triangle (ε := σ) (by simpa [σ] using hε) hσ ht (ofReal_re t)
  rw [← hE]
  refine Eq.trans (setIntegral_congr_fun (measurableSet_posOrthant 3) ?_) (integral_re hI)
  intro x hx
  have H := mem_posOrthant.mp hx
  let L := x 2 + x 0 + x 1
  let Z := x 1 ^ 2 + x 2 * x 0 * t
  let c := x 2 * x 1
  have hL : 0 < L := add_pos (add_pos (H 2) (H 0)) (H 1)
  have hR : (((Z : ℂ) + (c : ℂ) * w) / (L : ℂ)).re = (Z + c * t) / L := by
    rw [div_eq_mul_inv, ← ofReal_inv, mul_re, ofReal_im, mul_zero, sub_zero, ofReal_re,
      add_re, ofReal_re, re_ofReal_mul, hw, div_eq_mul_inv]
  change ‖(L : ℂ) ^ (ε - 2) * exp (-(((Z : ℂ) + (c : ℂ) * w) / (L : ℂ)))‖ =
    ((L : ℂ) ^ (σ - 2) * exp (-(((Z : ℂ) + (c : ℂ) * (t : ℂ)) / (L : ℂ)))).re
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hL, norm_exp, neg_re, hR, sub_re, re_ofNat]
  unfold σ
  rw [← ofReal_ofNat (n := 2), ← ofReal_sub, ← ofReal_cpow hL.le, ← ofReal_mul, ← ofReal_add,
    ← ofReal_div, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul, ofReal_re]

end QED.ThreeLoopD
