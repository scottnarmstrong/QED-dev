/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I9Analytic
import QED.ThreeLoopD.SetDMastersI9Analytic
import QED.DimReg.OneLoopBridge
import QED.DimReg.BetaPrimeNested

/-!
# The explicit I₉ subtractions integrate to the Beta terms

On the positive part of the disk, every term in the subtraction
from `QED/ThreeLoopD/SetDMastersI9Def.lean` is absolutely integrable.
-/

public section

open Complex MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

private abbrev J : Set ℝ := Ioo 0 1
private abbrev cube : Set (ℝ × ℝ × ℝ) := J ×ˢ (J ×ˢ J)

private noncomputable def betaDensity (a b : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (b - 1)

private theorem betaDensity_integrable {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (betaDensity a b) J := by
  have H := betaIntegral_convergent ha hb
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at H
  change IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (b - 1)) J
  simpa only [ofReal_sub, ofReal_one] using H

private theorem betaDensity_integral {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    (∫ t in J, betaDensity a b t) = i9Beta a b := by
  simp only [betaDensity, ofReal_sub, ofReal_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [← betaIntegral, betaIntegral_eq_Gamma_mul_div _ _ ha hb, i9Beta]

private theorem i9Beta_one {a : ℂ} (ha : 0 < a.re) : i9Beta a 1 = a⁻¹ := by
  rw [← betaDensity_integral ha (by simp : 0 < (1 : ℂ).re)]
  simp only [betaDensity, sub_self, cpow_zero, mul_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [OneLoopBridge.integral_cpow_zero_one (by simp; linarith : -1 < (a - 1).re)]
  simp

private noncomputable def i9Piece (a b c d e f : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  betaDensity a b z.1 * (betaDensity c d z.2.1 * betaDensity e f z.2.2)

private theorem i9Piece_eval {a b c d e f : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 < c.re) (hd : 0 < d.re) (he : 0 < e.re) (hf : 0 < f.re) :
    IntegrableOn (i9Piece a b c d e f) cube ∧
      (∫ z in cube, i9Piece a b c d e f z) = i9Beta a b * (i9Beta c d * i9Beta e f) := by
  constructor
  · rw [IntegrableOn, volume_restrict_prod3]
    exact (betaDensity_integrable ha hb).mul_prod
      ((betaDensity_integrable hc hd).mul_prod (betaDensity_integrable he hf))
  · unfold i9Piece cube
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (betaDensity a b)
      (fun z : ℝ × ℝ => betaDensity c d z.1 * betaDensity e f z.2),
      betaDensity_integral ha hb, Measure.volume_eq_prod,
      setIntegral_prod_mul (betaDensity c d) (betaDensity e f),
      betaDensity_integral hc hd, betaDensity_integral he hf]

private noncomputable def i9D (ε : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  (i9Wt ε z.1 z.2.1 * i9Psi ε z.1 z.2.1 1) * betaDensity (1 + ε) ε z.2.2

private theorem i9D_eval {ε : ℂ} (hε : ‖ε‖ < 1 / 20) (he : 0 < ε.re) :
    IntegrableOn (i9D ε) cube ∧
      (∫ z in cube, i9D ε z) = i9K ε * i9Beta (1 + ε) ε := by
  let k (z : ℝ × ℝ) := i9Wt ε z.1 z.2 * i9Psi ε z.1 z.2 1
  let m := (volume : Measure ℝ).restrict J
  have hm : MeasurableSet J := measurableSet_Ioo
  have hk : IntegrableOn k (J ×ˢ J) := by
    rw [IntegrableOn, volume_restrict_prod2]
    refine (((integrableOn_mul_one_sub_rpow_Ioo (by norm_num : -1 < -(17 / 20 : ℝ))).mul_prod
      (integrableOn_rpow_Ioo (by norm_num : -1 < -(17 / 20 : ℝ)))).const_mul 17).mono' ?_ ?_
    · rw [← volume_restrict_prod2]
      exact (measurable_i9K_integrand ε).aestronglyMeasurable
    · rw [← volume_restrict_prod2]
      exact ae_restrict_of_forall_mem (hm.prod hm) fun z hz => norm_i9K_integrand_le hε hz.1 hz.2
  have h1 : 0 < (1 + ε).re := by simp; linarith
  let p : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ := MeasurableEquiv.prodAssoc.symm
  have hp : MeasurePreserving p (m.prod (m.prod m)) ((m.prod m).prod m) :=
    (measurePreserving_prodAssoc m m m).symm
  have hI : Integrable k (m.prod m) := by
    simpa only [IntegrableOn, volume_restrict_prod2] using hk
  let D (z : (ℝ × ℝ) × ℝ) := k z.1 * betaDensity (1 + ε) ε z.2
  have hd : Integrable D ((m.prod m).prod m) := hI.mul_prod (betaDensity_integrable h1 he)
  constructor
  · rw [IntegrableOn, volume_restrict_prod3]
    exact (hp.integrable_comp_emb p.measurableEmbedding).mpr hd
  · rw [volume_restrict_prod3]
    change (∫ z, D (p z) ∂m.prod (m.prod m)) = _
    rw [hp.integral_comp' D]
    change (∫ z, k z.1 * betaDensity (1 + ε) ε z.2 ∂(m.prod m).prod m) = _
    rw [integral_prod_mul k (betaDensity (1 + ε) ε)]
    rw [← volume_restrict_prod2, betaDensity_integral h1 he]
    rfl

private theorem i9Sub_point {ε : ℂ} (hs : 0 < (1 - 3 * ε).re)
    {z : ℝ × ℝ × ℝ} (hz : z ∈ cube) :
    i9Wt ε z.1 z.2.1 * i9WtY ε z.2.2 * (i9Poly z.1 z.2.1 z.2.2 : ℂ) ^ (1 - 3 * ε) =
      i9Piece (2 * ε) (2 * ε) (1 - ε) 1 (1 - 2 * ε) ε z +
      i9Piece (1 - ε) (1 - ε) (2 * ε) 1 ε ε z +
      (i9Piece (1 - ε) (1 - ε) (2 * ε) (3 - 6 * ε) ε (1 + ε) z -
        i9Piece (1 - ε) (1 - ε) (2 * ε) 1 ε (1 + ε) z) + i9D ε z +
      i9Wt ε z.1 z.2.1 * i9WtY ε z.2.2 * i9PsiSub ε z.1 z.2.1 z.2.2 := by
  let x := z.1
  let w := z.2.1
  let y := z.2.2
  let c := x * (1 - x)
  let s := 1 - 3 * ε
  let W := i9Wt ε x w
  let Y := i9WtY ε y
  have hx : x ∈ J := hz.1
  have hw : w ∈ J := hz.2.1
  have hy : y ∈ J := hz.2.2
  have hc : 0 < c := i9_c_pos hx
  have hW : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.1.ne'
  have hY : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.1.ne'
  have hV : ((1 - y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hy.2).ne'
  have hc₀ : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hC (a : ℂ) : betaDensity a a x = (c : ℂ) ^ (a - 1) := by
    unfold betaDensity c
    rw [cpow_ofReal_mul hx.1.le (sub_pos.mpr hx.2).le]
  have h0 (a : ℂ) : betaDensity a 1 w = (w : ℂ) ^ (a - 1) := by
    simp [betaDensity]
  have hA : W * Y * ((w * y : ℝ) : ℂ) ^ s =
      i9Piece (2 * ε) (2 * ε) (1 - ε) 1 (1 - 2 * ε) ε z := by
    unfold i9Piece
    change _ = betaDensity (2 * ε) (2 * ε) x *
      (betaDensity (1 - ε) 1 w * betaDensity (1 - 2 * ε) ε y)
    rw [hC, h0, cpow_ofReal_mul hw.1.le hy.1.le]
    unfold W Y i9Wt i9WtY betaDensity
    rw [← show 2 * ε - 1 + s = 1 - ε - 1 by unfold s; ring,
      ← show ε - 1 + s = 1 - 2 * ε - 1 by unfold s; ring,
      cpow_add _ _ hW, cpow_add _ _ hY]
    ring
  have hB : W * Y * (c : ℂ) ^ s = i9Piece (1 - ε) (1 - ε) (2 * ε) 1 ε ε z := by
    unfold i9Piece
    change _ = betaDensity (1 - ε) (1 - ε) x * (betaDensity (2 * ε) 1 w * betaDensity ε ε y)
    rw [hC, h0, ← show 2 * ε - 1 + s = 1 - ε - 1 by unfold s; ring, cpow_add _ _ hc₀]
    unfold W Y i9Wt i9WtY betaDensity
    dsimp only [c]
    ring
  have hP : (i9Poly x w 0 : ℂ) ^ s = (c : ℂ) ^ s * ((1 - w : ℝ) : ℂ) ^ (2 * s) := by
    have H : i9Poly x w 0 = c * (1 - w) ^ 2 := by simp [i9Poly, c]
    rw [H, cpow_ofReal_mul hc.le (sq_nonneg _), pow_two,
      cpow_ofReal_mul (sub_pos.mpr hw.2).le (sub_pos.mpr hw.2).le,
      ← cpow_add _ _ (ofReal_ne_zero.mpr (sub_pos.mpr hw.2).ne')]
    congr 2
    ring
  have hC0 : i9Psi ε x w 0 = (c : ℂ) ^ s * (((1 - w : ℝ) : ℂ) ^ (2 * s) - 1) := by
    unfold i9Psi
    rw [mul_zero, ofReal_zero, zero_cpow (fun h => by rw [h, zero_re] at hs; linarith),
      sub_zero, hP, mul_sub_one]
  have hY0 : Y * ((1 - y : ℝ) : ℂ) = betaDensity ε (1 + ε) y := by
    unfold Y i9WtY betaDensity
    rw [mul_assoc, show ((1 - y : ℝ) : ℂ) ^ (ε - 1) * ((1 - y : ℝ) : ℂ) =
      ((1 - y : ℝ) : ℂ) ^ (ε - 1 + 1) by rw [cpow_add _ _ hV, cpow_one]]
    congr 2
    ring
  have hY1 : Y * (y : ℂ) = betaDensity (1 + ε) ε y := by
    unfold Y i9WtY betaDensity
    rw [mul_right_comm, show (y : ℂ) ^ (ε - 1) * (y : ℂ) =
      (y : ℂ) ^ (ε - 1 + 1) by rw [cpow_add _ _ hY, cpow_one]]
    congr 2
    ring
  have hC' : W * Y * ((1 - y : ℝ) : ℂ) * i9Psi ε x w 0 =
      i9Piece (1 - ε) (1 - ε) (2 * ε) (3 - 6 * ε) ε (1 + ε) z -
        i9Piece (1 - ε) (1 - ε) (2 * ε) 1 ε (1 + ε) z := by
    unfold i9Piece
    change _ = betaDensity (1 - ε) (1 - ε) x *
      (betaDensity (2 * ε) (3 - 6 * ε) w * betaDensity ε (1 + ε) y) -
        betaDensity (1 - ε) (1 - ε) x * (betaDensity (2 * ε) 1 w * betaDensity ε (1 + ε) y)
    rw [mul_assoc W Y, hY0, hC0, hC, h0,
      ← show 2 * ε - 1 + s = 1 - ε - 1 by unfold s; ring, cpow_add _ _ hc₀]
    unfold W i9Wt
    conv_rhs =>
      arg 1
      arg 2
      arg 1
      unfold betaDensity
      rw [show 3 - 6 * ε - 1 = 2 * s by unfold s; ring]
    ring
  change W * Y * (i9Poly x w y : ℂ) ^ s = _
  rw [← hA, ← hB, ← hC']
  change _ = _ + W * i9Psi ε x w 1 * betaDensity (1 + ε) ε y + W * Y * i9PsiSub ε x w y
  rw [← hY1]
  unfold i9PsiSub i9Psi
  dsimp only [s, c]
  push_cast
  ring

/-- On the positive overlap the subtracted and unsubtracted I₉ prescriptions give the same value. -/
theorem d8_i9T_eq_i9Feyn {ε : ℂ} (hε : ‖ε‖ < 1 / 40) (he : 0 < ε.re) :
    i9T ε = i9Feyn ε := by
  have hr := (re_le_norm ε).trans_lt hε
  have ha : 0 < (2 * ε).re := by norm_num [mul_re]; linarith
  have hb : 0 < (1 - ε).re := by simp; linarith
  have hc : 0 < (1 - 2 * ε).re := by norm_num [sub_re, mul_re]; linarith
  have hd : 0 < (3 - 6 * ε).re := by norm_num [sub_re, mul_re]; linarith
  have hf : 0 < (1 + ε).re := by simp; linarith
  have hs : 0 < (1 - 3 * ε).re := by norm_num [sub_re, mul_re]; linarith
  have h1 : 0 < (1 : ℂ).re := by simp
  obtain ⟨hA, eA⟩ := i9Piece_eval ha ha hb h1 hc he
  obtain ⟨hB, eB⟩ := i9Piece_eval hb hb ha h1 he he
  obtain ⟨hC, eC⟩ := i9Piece_eval hb hb ha hd he hf
  obtain ⟨hC', eC'⟩ := i9Piece_eval hb hb ha h1 he hf
  obtain ⟨hD, eD⟩ := i9D_eval (hε.trans (by norm_num)) he
  let R (z : ℝ × ℝ × ℝ) := i9Wt ε z.1 z.2.1 * i9WtY ε z.2.2 * i9PsiSub ε z.1 z.2.1 z.2.2
  have hI := d8_i9Density_integrable he (hr.trans (by norm_num))
  have hm : MeasurableSet cube := measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have HI := ((hA.add hB).add (hC.sub hC')).add hD
  have hR : IntegrableOn R cube := by
    refine (hI.sub HI).congr_fun (fun z hz => ?_) hm
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [i9Sub_point hs hz]
    exact add_sub_cancel_left _ _
  unfold i9Feyn
  rw [setIntegral_congr_fun hm (fun z hz => i9Sub_point hs hz)]
  change _ = ∫ z in cube, ((((i9Piece (2 * ε) (2 * ε) (1 - ε) 1 (1 - 2 * ε) ε +
    i9Piece (1 - ε) (1 - ε) (2 * ε) 1 ε ε) +
    (i9Piece (1 - ε) (1 - ε) (2 * ε) (3 - 6 * ε) ε (1 + ε) -
      i9Piece (1 - ε) (1 - ε) (2 * ε) 1 ε (1 + ε))) + i9D ε) + R) z
  simp only [Pi.add_apply, Pi.sub_apply]
  have hE := integral_add HI hR
  have hE' := integral_add ((hA.add hB).add (hC.sub hC')) hD
  have hE'' := integral_add (hA.add hB) (hC.sub hC')
  simp only [Pi.add_apply, Pi.sub_apply] at hE hE' hE''
  rw [hE, hE', hE'', integral_add hA hB, integral_sub hC hC',
    eA, eB, eC, eC', eD, i9Beta_one ha, i9Beta_one hb]
  have hRE : (∫ z in cube, R z) = i9Rem ε := rfl
  rw [hRE]
  change i9Closed ε + i9Beta (1 + ε) ε * i9K ε + i9Rem ε = _
  unfold i9Closed
  simp only [div_eq_mul_inv, mul_assoc]
  ring

end QED.ThreeLoopD
