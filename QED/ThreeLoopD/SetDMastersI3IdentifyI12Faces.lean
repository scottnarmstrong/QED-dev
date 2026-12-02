/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI12Weight
import QED.ThreeLoopD.SetDMastersI12RestSector
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact integrals of the two I₁₂ sector faces

The second face separates into Beta integrals. The first uses the
substitution (\rho=2p/(1+p)) in its radial factor before separating
the remaining variables.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

theorem integral_i12UnitCpow {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1)) (Ioo (0 : ℝ) 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (a - 1)) = 1 / a := by
  have ha' : -1 < (a - 1).re := by simp; linarith
  refine ⟨(intervalIntegral.integrableOn_Ioo_cpow_iff zero_lt_one).mpr ha', ?_⟩
  have hz : a ≠ 0 := by
    intro h
    simp [h] at ha
  have h := integral_cpow (a := 0) (b := 1) (r := a - 1) (Or.inl ha')
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_add_cancel,
    ofReal_one, ofReal_zero, one_cpow, zero_cpow hz, sub_zero] at h
  exact h

private noncomputable def i12FaceSub (p : ℝ) : ℝ := 2 * p / (1 + p)

private theorem image_i12FaceSub : i12FaceSub '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    have H : 0 < 1 + p := by linarith [hp.1]
    unfold i12FaceSub
    exact ⟨div_pos (by linarith [hp.1]) H, (div_lt_one H).mpr (by linarith [hp.2])⟩
  · intro hq
    have hq' : 0 < 2 - q := by linarith [hq.2]
    refine ⟨q / (2 - q), ⟨div_pos hq.1 hq', (div_lt_one hq').mpr (by linarith [hq.2])⟩, ?_⟩
    have hq₀ := hq.1
    have H : 1 + q / (2 - q) ≠ 0 := by positivity
    unfold i12FaceSub
    field_simp
    ring

private theorem injOn_i12FaceSub : InjOn i12FaceSub (Ioo (0 : ℝ) 1) := by
  intro p hp q hq h
  have hp' : 0 < 1 + p := by linarith [hp.1]
  have hq' : 0 < 1 + q := by linarith [hq.1]
  unfold i12FaceSub at h
  field_simp at h
  nlinarith

private theorem hasDerivAt_i12FaceSub {p : ℝ} (hp : 0 < p) :
    HasDerivAt i12FaceSub (2 / (1 + p) ^ 2) p := by
  have h0 : 1 + p ≠ 0 := by positivity
  have h := ((hasDerivAt_id p).const_mul 2).div ((hasDerivAt_id p).const_add 1) h0
  convert h using 1
  · funext y
    simp only [i12FaceSub, Pi.div_apply, id_eq]
  · simp only [id_eq]
    ring

private noncomputable def i12FaceARadial (ε : ℂ) (ρ : ℝ) : ℂ :=
  (ρ : ℂ) ^ (ε - 1) * (i12H ρ : ℂ) ^ (-1 - ε)

private theorem i12FaceARadial_pull (ε : ℂ) {p : ℝ} (hp : 0 < p) :
    |2 / (1 + p) ^ 2| • i12FaceARadial ε (i12FaceSub p) =
      (2 * (4 : ℂ) ^ ε) * (p : ℂ) ^ (ε - 1) := by
  let s := 1 + p
  have hs : 0 < s := by unfold s; positivity
  have hs₀ : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have H : i12H (i12FaceSub p) = (2 : ℝ)⁻¹ * s⁻¹ := by
    unfold i12H i12FaceSub s
    field_simp
    ring
  have H' : i12FaceSub p = 2 * p * s⁻¹ := div_eq_mul_inv _ _
  rw [show |2 / (1 + p) ^ 2| = 2 * (s ^ 2)⁻¹ by
    rw [abs_of_pos (by positivity), div_eq_mul_inv], i12FaceARadial, H, H',
    ofReal_mul_inv_cpow (by positivity) hs, ofReal_mul_inv_cpow (by norm_num) hs,
    cpow_ofReal_mul (by norm_num : (0 : ℝ) ≤ 2) hp.le, ofReal_inv_cpow (by norm_num : (0 : ℝ) < 2)]
  simp only [Complex.real_smul, ofReal_mul, ofReal_inv, ofReal_pow, ofReal_ofNat]
  have hPow (z : ℂ) : (2 : ℂ) ^ z * (2 : ℂ) ^ z = (4 : ℂ) ^ z := by
    rw [show (4 : ℂ) = (((2 : ℝ) * 2 : ℝ) : ℂ) by norm_num,
      cpow_ofReal_mul (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hA : (2 : ℂ) ^ (ε - 1) * (2 : ℂ) ^ (-(-1 - ε)) = (4 : ℂ) ^ ε := by
    rw [← hPow, ← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]
    congr 1
    ring
  have hB : ((s : ℂ) ^ 2)⁻¹ * (s : ℂ) ^ (-(ε - 1)) * (s : ℂ) ^ (-(-1 - ε)) = 1 := by
    rw [← cpow_natCast, ← cpow_neg, ← cpow_add _ _ hs₀, ← cpow_add _ _ hs₀]
    simp only [Nat.cast_ofNat]
    rw [show -(2 : ℂ) + -(ε - 1) + -(-1 - ε) = 0 by ring, cpow_zero]
  calc
    _ = ((2 : ℂ) * (4 : ℂ) ^ ε * (p : ℂ) ^ (ε - 1)) *
        (((s : ℂ) ^ 2)⁻¹ * (s : ℂ) ^ (-(ε - 1)) * (s : ℂ) ^ (-(-1 - ε))) := by
      rw [← hA]
      ring
    _ = _ := by rw [hB, mul_one]

private theorem integral_i12FaceARadial {ε : ℂ} (he : 0 < ε.re) :
    IntegrableOn (i12FaceARadial ε) (Ioo (0 : ℝ) 1) ∧
      (∫ ρ in Ioo (0 : ℝ) 1, i12FaceARadial ε ρ) = 2 * (4 : ℂ) ^ ε / ε := by
  obtain ⟨hi,hE⟩ := integral_i12UnitCpow he
  let D (p : ℝ) := 2 / (1 + p) ^ 2
  have hDer (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt i12FaceSub (D p) (Ioo (0 : ℝ) 1) p :=
    (hasDerivAt_i12FaceSub hp.1).hasDerivWithinAt
  have hpt (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
      |D p| • i12FaceARadial ε (i12FaceSub p) =
        (2 * (4 : ℂ) ^ ε) * (p : ℂ) ^ (ε - 1) := i12FaceARadial_pull ε hp.1
  constructor
  · rw [← image_i12FaceSub,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hDer injOn_i12FaceSub]
    have hi' : IntegrableOn (fun p : ℝ => (2 * (4 : ℂ) ^ ε) * (p : ℂ) ^ (ε - 1))
        (Ioo 0 1) := hi.const_mul _
    exact hi'.congr_fun (fun p hp => (hpt p hp).symm) measurableSet_Ioo
  · rw [← image_i12FaceSub,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hDer injOn_i12FaceSub,
      setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul, hE,
      div_eq_mul_one_div, one_mul]
    simp only [div_eq_mul_inv, one_mul]

/-- The weighted first sector face and its exact value. -/
noncomputable def i12FaceA (ε : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  i12SecWt ε z.1 z.2.1 * i12GA0 ε z.1 z.2.2

/-- The weighted second sector face and its exact value. -/
noncomputable def i12FaceB (ε : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  i12SecWt ε z.1 z.2.1 * i12GB0 ε z.1 z.2.2

/-- The integrated first sector face. -/
noncomputable def i12FaceAValue (ε : ℂ) : ℂ :=
  (2 - 3 * ε) * i9Beta (1 + ε) (1 - 2 * ε) * (4 : ℂ) ^ ε / ε ^ 2

/-- The integrated second sector face. -/
noncomputable def i12FaceBValue (ε : ℂ) : ℂ :=
  (2 - 3 * ε) * (2 : ℂ) ^ (1 - 2 * ε) * i9Beta (1 - 2 * ε) (1 + ε) *
    i9Beta ε (1 - ε) / (2 * ε)

theorem integral_i12SeparatedCube {f g h : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1)) (hg : IntegrableOn g (Ioo (0 : ℝ) 1))
    (hh : IntegrableOn h (Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun z : ℝ × ℝ × ℝ => f z.1 * (g z.2.1 * h z.2.2)) i12CompareCube ∧
    (∫ z in i12CompareCube, f z.1 * (g z.2.1 * h z.2.2)) =
      (∫ z in Ioo (0 : ℝ) 1, f z) * ((∫ z in Ioo (0 : ℝ) 1, g z) * ∫ z in Ioo (0 : ℝ) 1, h z) := by
  have hm : (volume : Measure (ℝ × ℝ × ℝ)).restrict i12CompareCube =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    change ((volume : Measure ℝ).prod (volume.prod volume)).restrict i12CompareCube = _
    rw [i12CompareCube, ← Measure.prod_restrict, ← Measure.prod_restrict]
  rw [IntegrableOn, hm]
  exact ⟨hf.smul_prod (hg.smul_prod hh), (integral_prod_mul f
    (fun z : ℝ × ℝ => g z.1 * h z.2)).trans (by rw [integral_prod_mul g h])⟩

private theorem i12FaceA_eq (ε : ℂ) {z : ℝ × ℝ × ℝ} (hz : z ∈ i12CompareCube) :
    i12FaceA ε z = (2 - 3 * ε) * (i12FaceARadial ε z.1 *
      ((z.2.1 : ℂ) ^ (2 * ε - 1) * i12BetaDens ε (-2 * ε) z.2.2)) := by
  have hH : 0 < i12H z.1 := by
    unfold i12H
    linarith [hz.1.2]
  have hu := hz.2.2.1
  have hv := sub_pos.mpr hz.2.2.2
  have H : (i12H z.1 : ℂ) ^ (2 * ε - 1) * (i12H z.1 : ℂ) ^ (-3 * ε) =
      (i12H z.1 : ℂ) ^ (-1 - ε) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hH.ne')]
    congr 1
    ring
  have V : ((1 - z.2.2 : ℝ) : ℂ) ^ ε * ((1 - z.2.2 : ℝ) : ℂ) ^ (-3 * ε) =
      ((1 - z.2.2 : ℝ) : ℂ) ^ (-2 * ε) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hv.ne')]
    congr 1
    ring
  unfold i12FaceA i12SecWt i12GA0 i12FaceARadial i12BetaDens
  rw [cpow_ofReal_mul hu.le hv.le, cpow_ofReal_mul hv.le hH.le, ← H, ← V]
  ring

private theorem i12FaceB_eq (ε : ℂ) {z : ℝ × ℝ × ℝ} (hz : z ∈ i12CompareCube) :
    i12FaceB ε z = ((2 - 3 * ε) * (2 : ℂ) ^ (1 - 2 * ε)) *
      (i12BetaDens (ε - 1) (-ε) z.1 *
        ((z.2.1 : ℂ) ^ (2 * ε - 1) * i12BetaDens (-2 * ε) ε z.2.2)) := by
  have hu := hz.2.2.1
  have hv := sub_pos.mpr hz.2.2.2
  have V : (z.2.2 : ℂ) ^ ε * (z.2.2 : ℂ) ^ (-3 * ε) = (z.2.2 : ℂ) ^ (-2 * ε) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hu.ne')]
    congr 1
    ring
  unfold i12FaceB i12SecWt i12GB0 i12BetaDens
  rw [i12H_zero, one_div, ofReal_inv_cpow (by norm_num), ofReal_ofNat,
    show -(2 * ε - 1) = 1 - 2 * ε by ring, cpow_ofReal_mul hu.le hv.le, ← V]
  ring

theorem integral_i12FaceA {ε : ℂ} (he : 0 < ε.re) (he' : ε.re < 1 / 2) :
    IntegrableOn (i12FaceA ε) i12CompareCube ∧
      (∫ z in i12CompareCube, i12FaceA ε z) = i12FaceAValue ε := by
  have h2 : 0 < (2 * ε).re := by norm_num [mul_re]; linarith
  have he0 : ε ≠ 0 := by
    intro h
    simp [h] at he
  obtain ⟨hr,hrv⟩ := integral_i12FaceARadial he
  obtain ⟨ht,htv⟩ := integral_i12UnitCpow h2
  obtain ⟨hu,huv⟩ := i12BetaDens_int (a := ε) (b := -2 * ε) (by linarith)
    (by norm_num [mul_re]; linarith)
  obtain ⟨hi,hE⟩ := integral_i12SeparatedCube hr ht hu
  have hm : MeasurableSet i12CompareCube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hi' : IntegrableOn (fun z : ℝ × ℝ × ℝ => (2 - 3 * ε) *
      (i12FaceARadial ε z.1 * ((z.2.1 : ℂ) ^ (2 * ε - 1) * i12BetaDens ε (-2 * ε) z.2.2)))
      i12CompareCube := hi.const_mul _
  refine ⟨hi'.congr_fun (fun _ hz => (i12FaceA_eq ε hz).symm) hm, ?_⟩
  rw [setIntegral_congr_fun hm (fun _ hz => i12FaceA_eq ε hz), integral_const_mul, hE,
    hrv, htv, huv, i12FaceAValue, add_comm ε 1, show -2 * ε + 1 = 1 - 2 * ε by ring]
  field_simp

theorem integral_i12FaceB {ε : ℂ} (he : 0 < ε.re) (he' : ε.re < 1 / 2) :
    IntegrableOn (i12FaceB ε) i12CompareCube ∧
      (∫ z in i12CompareCube, i12FaceB ε z) = i12FaceBValue ε := by
  have h2 : 0 < (2 * ε).re := by norm_num [mul_re]; linarith
  obtain ⟨hr,hrv⟩ := i12BetaDens_int (a := ε - 1) (b := -ε)
    (by norm_num [sub_re]; linarith) (by norm_num [neg_re]; linarith)
  obtain ⟨ht,htv⟩ := integral_i12UnitCpow h2
  obtain ⟨hu,huv⟩ := i12BetaDens_int (a := -2 * ε) (b := ε)
    (by norm_num [mul_re]; linarith) (by linarith)
  obtain ⟨hi,hE⟩ := integral_i12SeparatedCube hr ht hu
  have hm : MeasurableSet i12CompareCube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hi' : IntegrableOn (fun z : ℝ × ℝ × ℝ => ((2 - 3 * ε) * (2 : ℂ) ^ (1 - 2 * ε)) *
      (i12BetaDens (ε - 1) (-ε) z.1 * ((z.2.1 : ℂ) ^ (2 * ε - 1) *
        i12BetaDens (-2 * ε) ε z.2.2))) i12CompareCube := hi.const_mul _
  refine ⟨hi'.congr_fun (fun _ hz => (i12FaceB_eq ε hz).symm) hm, ?_⟩
  rw [setIntegral_congr_fun hm (fun _ hz => i12FaceB_eq ε hz), integral_const_mul, hE,
    hrv, htv, huv, i12FaceBValue, sub_add_cancel, add_comm (-ε) 1,
    show -2 * ε + 1 = 1 - 2 * ε by ring, add_comm ε 1]
  ring_nf

end QED.ThreeLoopD
