/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2LLChain
public import QED.ThreeLoopD.SetDMastersI2P1FEnd
import QED.ThreeLoopD.SetDMastersI2P2Integrable
import QED.ThreeLoopD.SetDMastersI2P1FTot
import QED.Polylog.ParamHPL

/-!
# Reduction of the squared log-ratio moment to one integral

The two nonnegative lower integrals have finite mass. Compare the second
logarithmic moment in ξ with the first and bound the inner integral using
the elementary logarithm bounds on the unit interval. The difference can
then be taken as a real integral, where the reusable inner primitive applies.
-/

public section

open Real Set MeasureTheory Filter
open scoped ENNReal

namespace QED.ThreeLoopD

private theorem i2P2X_bounds {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ i2P2X t ∧ i2P2X t ≤ |log t| ^ 3 := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hμ : 0 ≤ (1 - t) ^ 2 / t := by positivity
  have hp : 1 - t ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu : 1 - (1 - t) = t := by ring
  have hv := i2P1FXi_lint hp
  rw [hu] at hv
  have hX := i2P2Dg_log_sq (Ioo_subset_Ioc_self ht)
  have he := i2P2Xi_value (Ioo_subset_Ioc_self ht)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at he
  have hn : 0 ≤ i2P2X t := by
    rw [← he]
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun ξ hξ => by
      have hk : 0 < ξ * (1 - ξ) := mul_pos hξ.1 (sub_pos.mpr hξ.2)
      unfold i2P2XiF
      positivity)
  refine ⟨hn, ?_⟩
  have hlog : 0 ≤ |log t| := abs_nonneg _
  have hcompare : i2P2Dg (fun x => log x ^ 2) ((1 - t) ^ 2 / t) ≤
      ENNReal.ofReal |log t| * ENNReal.ofReal (log t ^ 2) := by
    rw [← hv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold i2P2Dg
    refine setLIntegral_mono' measurableSet_Ioo fun ξ hξ => ?_
    have hk : 0 < ξ * (1 - ξ) := mul_pos hξ.1 (sub_pos.mpr hξ.2)
    have hbase : 1 ≤ 1 + (1 - t) ^ 2 / t * (ξ * (1 - ξ)) :=
      le_add_of_nonneg_right (mul_nonneg hμ hk.le)
    have hupper : 1 + (1 - t) ^ 2 / t * (ξ * (1 - ξ)) ≤ t⁻¹ := by
      have hprod : (1 - t) ^ 2 * (ξ * (1 - ξ)) ≤ 1 - t :=
        calc
          _ ≤ (1 - t) ^ 2 * 1 := mul_le_mul_of_nonneg_left
            ((i2P1FXi_k_le ξ).trans (by norm_num)) (sq_nonneg _)
          _ ≤ _ := by nlinarith
      have he : 1 + (1 - t) ^ 2 / t * (ξ * (1 - ξ)) =
          (t + (1 - t) ^ 2 * (ξ * (1 - ξ))) / t := by
        field_simp
      rw [he, inv_eq_one_div, div_le_div_iff_of_pos_right ht0]
      linarith
    rw [← ENNReal.ofReal_mul hlog]
    apply ENNReal.ofReal_le_ofReal
    have hl := log_nonneg hbase
    have hb : log (1 + (1 - t) ^ 2 / t * (ξ * (1 - ξ))) ≤ |log t| := by
      refine (log_le_log (zero_lt_one.trans_le hbase) hupper).trans ?_
      rw [log_inv]
      exact neg_le_abs _
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hk.le
    simpa only [← pow_two] using mul_le_mul_of_nonneg_right hb hl
  rw [hX, ← ENNReal.ofReal_mul hlog, ← sq_abs (log t), ← pow_succ' |log t| 2] at hcompare
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcompare

private theorem i2P2_I_bound {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |i2P1FI t| ≤ t * (2 + |log t| / 2) := by
  have ht0 := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hl := log_le_sub_one_of_pos ht1
  have hr := one_sub_inv_le_log_of_pos ht1
  have htop : log (1 - t) + t ≤ 0 := by linarith
  have hbot : -(t ^ 2 / (1 - t)) ≤ log (1 - t) + t := by
    have he : 1 - (1 - t)⁻¹ + t = -(t ^ 2 / (1 - t)) := by
      field_simp
      ring
    rw [← he]
    linarith
  set C := (1 - t) * (3 - t) / (2 * t)
  have ht3 : 0 < 3 - t := by linarith [ht.2]
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have e : i2P1FI t = t * (1 - t) / 2 - t * log t / 2 + C * (log (1 - t) + t) := by
    unfold i2P1FI C
    field_simp
    ring
  have hc' : C * (t ^ 2 / (1 - t)) ≤ 3 * t / 2 := by
    have he : C * (t ^ 2 / (1 - t)) = t * (3 - t) / 2 := by
      unfold C
      field_simp
    rw [he]
    nlinarith
  rw [e]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg hc, abs_of_nonpos htop]
  have hb := mul_le_mul_of_nonneg_left (show -(log (1 - t) + t) ≤ t ^ 2 / (1 - t)
    by linarith) hc
  have hlt : log t ≤ 0 := log_nonpos ht0.le ht.2.le
  have hn : 0 ≤ t * (1 - t) / 2 - t * log t / 2 :=
    sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht0.le hlt)
      (by norm_num)).trans (by positivity))
  rw [abs_of_nonneg hn, abs_of_nonpos hlt]
  nlinarith [sq_nonneg t]

private noncomputable def i2P2LLWeight (s : ℝ) : ℝ :=
  2 * (1 + s ^ 2) / (s * (1 - s ^ 2)) * i2P2X (s ^ 2)

private theorem i2P2LLWeight_bounds {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 ≤ i2P2LLWeight s ∧ i2P2LLWeight s * s ^ 2 ≤ 128 * |log s| := by
  have hs0 := hs.1
  have hs2 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith [hs.2]⟩
  have hs2' : 0 < 1 - s ^ 2 := sub_pos.mpr hs2.2
  obtain ⟨h0, h1⟩ := i2P2X_bounds hs2
  refine ⟨by unfold i2P2LLWeight; positivity, ?_⟩
  have he : |log (s ^ 2)| ^ 3 = 8 * log s ^ 2 * |log s| := by
    rw [log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_pow, pow_succ |log s| 2, sq_abs]
    ring
  rw [he] at h1
  calc
    i2P2LLWeight s * s ^ 2 ≤
        (2 * (1 + s ^ 2) / (s * (1 - s ^ 2)) * (8 * log s ^ 2 * |log s|)) * s ^ 2 := by
      unfold i2P2LLWeight
      gcongr
    _ = (8 * (1 + s ^ 2) / (s * (1 - s ^ 2)) * log s ^ 2 * s ^ 2) * (2 * |log s|) := by ring
    _ ≤ 128 * |log s| := by
      calc _ ≤ 64 * (2 * |log s|) := mul_le_mul_of_nonneg_right (i2P1FFin_wt_sq hs) (by positivity)
           _ = _ := by ring

private theorem i2P2llLower_h_finite : i2P2llLower i2P1Fhr < ⊤ := by
  let majorant : ℝ → ℝ := fun s => 640 * |log s| + 128 * |log s| ^ 2
  have hL := QED.Polylog.ParamHPL.integrableOn_abs_log_pow_Ioo 1
  simp only [pow_one] at hL
  have hm : IntegrableOn majorant (Ioo 0 1) := (hL.const_mul 640).add
    ((QED.Polylog.ParamHPL.integrableOn_abs_log_pow_Ioo 2).const_mul 128)
  refine lt_of_le_of_lt ?_ hm.lintegral_lt_top
  unfold i2P2llLower
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have hs0 := hs.1
  have ht : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith [hs.2]⟩
  have hs2 : 0 < 1 - s ^ 2 := sub_pos.mpr ht.2
  have hJ := i2P1FFin_inner hs
  have hW := i2P2LLWeight_bounds hs
  have hX := (i2P2X_bounds ht).1
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (i2P2LLWeight s) * _ ≤ _
  refine (mul_le_mul_right hJ _).trans ?_
  rw [← ENNReal.ofReal_mul hW.1]
  apply ENNReal.ofReal_le_ofReal
  have hlog : |log (s ^ 2)| = 2 * |log s| := by
    rw [log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hI := i2P2_I_bound ht
  rw [hlog] at hI
  calc
    _ ≤ i2P2LLWeight s * (s ^ 2 * (5 + |log s|)) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hI]) hW.1
    _ = (i2P2LLWeight s * s ^ 2) * (5 + |log s|) := by ring
    _ ≤ 128 * |log s| * (5 + |log s|) :=
      mul_le_mul_of_nonneg_right hW.2 (by positivity)
    _ = majorant s := by
      unfold majorant
      ring

private noncomputable def i2P2LLMeasWeight (s : ℝ) : ℝ :=
  2 * (1 + s ^ 2) / (s * (1 - s ^ 2)) *
    (i2P2Dg (fun x => log x ^ 2) ((1 - s ^ 2) ^ 2 / s ^ 2)).toReal

private theorem i2P2LLMeasWeight_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    i2P2LLMeasWeight s = i2P2LLWeight s := by
  have ht : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos hs.1 2, by nlinarith [hs.1, hs.2]⟩
  unfold i2P2LLMeasWeight i2P2LLWeight
  rw [i2P2Dg_log_sq (Ioo_subset_Ioc_self ht), ENNReal.toReal_ofReal (i2P2X_bounds ht).1]

private noncomputable def i2P2LLSquare (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  i2P2LLMeasWeight p.1 * (2 * p.2 * f (i2P1Fr p.1 p.2 ^ 2))

private theorem measurable_i2P2LLSquare {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (i2P2LLSquare f) := by
  have hm : Measurable i2P2LLMeasWeight := by
    unfold i2P2LLMeasWeight
    exact (by fun_prop : Measurable fun s : ℝ => 2 * (1 + s ^ 2) / (s * (1 - s ^ 2))).mul
      (ENNReal.measurable_toReal.comp
        ((measurable_i2P2Dg (g := fun x => log x ^ 2) (by fun_prop)).comp (by fun_prop)))
  unfold i2P2LLSquare
  exact (hm.comp measurable_fst).mul
    ((measurable_snd.const_mul 2).mul (hf.comp (by unfold i2P1Fr; fun_prop)))

private theorem i2P2llLower_prod {f : ℝ → ℝ} (hf : Measurable f) :
    i2P2llLower f = ∫⁻ p, ENNReal.ofReal (i2P2LLSquare f p)
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  rw [lintegral_prod (fun p => ENNReal.ofReal (i2P2LLSquare f p))
    (ENNReal.measurable_ofReal.comp (measurable_i2P2LLSquare hf)).aemeasurable]
  unfold i2P2llLower
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hs0 := hs.1
  have ht : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith [hs.2]⟩
  have hs2 : 0 < 1 - s ^ 2 := sub_pos.mpr ht.2
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have hz0 := hz.1
  rw [← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (i2P2LLWeight s) * ENNReal.ofReal (2 * z * f (i2P1Fr s z ^ 2)) = _
  rw [← ENNReal.ofReal_mul (i2P2LLWeight_bounds hs).1]
  unfold i2P2LLSquare
  rw [i2P2LLMeasWeight_eq hs]

private theorem i2P2ll_outer :
    IntegrableOn (fun t : ℝ => (1 + t) / (t * (1 - t)) * i2P2X t * i2P1FI t) (Ioo 0 1) ∧
      (∫ z in i2Dom, i2P2ll z) =
        ∫ t in Ioo (0 : ℝ) 1, (1 + t) / (t * (1 - t)) * i2P2X t * i2P1FI t := by
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  have he : ∀ᵐ p ∂ν.prod ν, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    dsimp [ν]
    rw [Measure.prod_restrict]
    exact ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) (fun _ hp => hp)
  have hh : ∀ᵐ p ∂ν.prod ν, 0 ≤ i2P2LLSquare i2P1Fhr p := he.mono fun p ⟨hs, hz⟩ => by
    have := hz.1
    have := (i2P2LLWeight_bounds hs).1
    have := i2P1FFin_h_nonneg (i2P1FFin_r_pos hs hz).le
    unfold i2P2LLSquare
    rw [i2P2LLMeasWeight_eq hs]
    positivity
  have hg : ∀ᵐ p ∂ν.prod ν, 0 ≤ i2P2LLSquare i2P1Fgr p := he.mono fun p ⟨hs, hz⟩ => by
    have := hz.1
    have := (i2P2LLWeight_bounds hs).1
    have := i2P1Fgr_nonneg (sq_nonneg (i2P1Fr p.1 p.2))
    unfold i2P2LLSquare
    rw [i2P2LLMeasWeight_eq hs]
    positivity
  have hnn : ∀ᵐ z ∂volume.restrict i2Dom, 0 ≤ i2P2ll z :=
    ae_restrict_of_forall_mem measurableSet_i2Dom fun z hz => by
      have hw : 0 ≤ 1 - z.2.1 := sub_nonneg.mpr hz.2.1.2.le
      unfold i2P2ll
      positivity
  have hI := integrableOn_i2P2ll
  have hL := i2P2ll_chain
  have hfin : (∫⁻ z in i2Dom, ENNReal.ofReal (i2P2ll z)) ≠ ⊤ := hI.lintegral_lt_top.ne
  have hfH := i2P2llLower_h_finite
  have hfG : i2P2llLower i2P1Fgr < ⊤ := hL ▸ ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hfin, hfH⟩
  have hv := congrArg ENNReal.toReal hL
  rw [ENNReal.toReal_add hfin hfH.ne,
    i2P2llLower_prod measurable_i2P1Fhr, i2P2llLower_prod measurable_i2P1Fgr] at hv
  have hmH := (measurable_i2P2LLSquare measurable_i2P1Fhr).aestronglyMeasurable (μ := ν.prod ν)
  have hmG := (measurable_i2P2LLSquare measurable_i2P1Fgr).aestronglyMeasurable (μ := ν.prod ν)
  have hiH : Integrable (i2P2LLSquare i2P1Fhr) (ν.prod ν) :=
    ⟨hmH, (hasFiniteIntegral_iff_ofReal hh).2
      ((i2P2llLower_prod measurable_i2P1Fhr) ▸ hfH)⟩
  have hiG : Integrable (i2P2LLSquare i2P1Fgr) (ν.prod ν) :=
    ⟨hmG, (hasFiniteIntegral_iff_ofReal hg).2
      ((i2P2llLower_prod measurable_i2P1Fgr) ▸ hfG)⟩
  rw [← integral_eq_lintegral_of_nonneg_ae hnn hI.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hh hmH, ← integral_eq_lintegral_of_nonneg_ae hg hmG] at hv
  have hp : EqOn (fun s => ∫ z in Ioo (0 : ℝ) 1,
      (i2P2LLSquare i2P1Fgr - i2P2LLSquare i2P1Fhr) (s, z))
      (fun s => i2P2LLWeight s * i2P1FI (s ^ 2)) (Ioo 0 1) := by
    intro s hs
    dsimp only
    rw [← (i2P1FZ_inner hs).2, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    simp only [Pi.sub_apply, i2P2LLSquare, i2P2LLMeasWeight_eq hs]
    rw [← i2P1FFin_diff (i2P1FFin_r_pos hs hz).le]
    ring
  have hInt' : IntegrableOn (fun s => ∫ z in Ioo (0 : ℝ) 1,
      (i2P2LLSquare i2P1Fgr - i2P2LLSquare i2P1Fhr) (s, z)) (Ioo 0 1) :=
    (hiG.sub hiH).integral_prod_left
  have hInt : IntegrableOn (fun s => i2P2LLWeight s * i2P1FI (s ^ 2)) (Ioo 0 1) :=
    hInt'.congr_fun hp measurableSet_Ioo
  have hsplit : (∫ z in i2Dom, i2P2ll z) =
      ∫ s in Ioo (0 : ℝ) 1, i2P2LLWeight s * i2P1FI (s ^ 2) := by
    calc
      _ = (∫ p, i2P2LLSquare i2P1Fgr p ∂ν.prod ν) -
          (∫ p, i2P2LLSquare i2P1Fhr p ∂ν.prod ν) := by linarith
      _ = ∫ p, (i2P2LLSquare i2P1Fgr - i2P2LLSquare i2P1Fhr) p ∂ν.prod ν :=
        (integral_sub hiG hiH).symm
      _ = _ := by
        rw [integral_prod _ (hiG.sub hiH)]
        exact setIntegral_congr_fun measurableSet_Ioo hp
  have himg : (fun s : ℝ => s ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨ht0, ht1⟩
      exact ⟨sqrt t, ⟨sqrt_pos.2 ht0, (sqrt_lt' one_pos).2 (by simpa using ht1)⟩,
        sq_sqrt ht0.le⟩
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * s) (Ioo 0 1) s := fun s _ => by
    simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt
  have hinj : InjOn (fun s : ℝ => s ^ 2) (Ioo 0 1) :=
    fun a ha b hb hab => (sq_eq_sq₀ ha.1.le hb.1.le).1 hab
  let f (t : ℝ) := (1 + t) / (t * (1 - t)) * i2P2X t * i2P1FI t
  have heq : EqOn (fun s : ℝ => i2P2LLWeight s * i2P1FI (s ^ 2))
      (fun s : ℝ => |2 * s| • f (s ^ 2)) (Ioo 0 1) := by
    intro s hs
    have hs0 := hs.1.ne'
    have hs2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    simp only [smul_eq_mul, abs_of_pos (by linarith [hs.1] : (0 : ℝ) < 2 * s), i2P2LLWeight, f]
    field_simp
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj f
  have hchangeI := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (g := f) measurableSet_Ioo hd hinj
  rw [himg] at hchange hchangeI
  refine ⟨hchangeI.2 (hInt.congr_fun heq measurableSet_Ioo), ?_⟩
  rw [hsplit, hchange]
  exact setIntegral_congr_fun measurableSet_Ioo heq

/-- The integrand of the one-dimensional squared log-ratio moment is integrable. -/
theorem integrableOn_i2P2ll_outer :
    IntegrableOn (fun t : ℝ => (1 + t) / (t * (1 - t)) * i2P2X t * i2P1FI t) (Ioo 0 1) :=
  i2P2ll_outer.1

/-- The squared log-ratio moment is a one-dimensional integral with explicit weight. -/
theorem integral_i2P2ll_eq_outer :
    (∫ z in i2Dom, i2P2ll z) =
      ∫ t in Ioo (0 : ℝ) 1, (1 + t) / (t * (1 - t)) * i2P2X t * i2P1FI t :=
  i2P2ll_outer.2

end QED.ThreeLoopD
