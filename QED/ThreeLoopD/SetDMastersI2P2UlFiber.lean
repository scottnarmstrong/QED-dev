/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlTheta
public import QED.ThreeLoopD.SetDMastersI2P2UlElectron
import QED.Polylog.ParamHPL

/-!
# Electron and angular integration in each simplex fiber

The logarithm of 𝒰 in the normalized coordinates is the sum of
an angular logarithm, the logarithm of the shifted photon variable,
and the negative logarithm of the electron variable. The integrals
of the three terms use two electron weights and two angular weights.
-/

public section

open Set Real MeasureTheory Filter QED.Polylog
open scoped Interval

namespace QED.ThreeLoopD

/-- Electron-line integral at a general positive argument. -/
@[expose] noncomputable def i2P2Ul_elM (q : ℝ) : ℝ :=
  ∫ z in Ioo (0 : ℝ) 1, i2P2Ul_ell q z

/-- First logarithmic moment on the electron line. -/
@[expose] noncomputable def i2P2Ul_elN (q : ℝ) : ℝ :=
  ∫ z in Ioo (0 : ℝ) 1, -log z * i2P2Ul_ell q z

private theorem i2P2Ul_ell_bound {q z : ℝ} (hq : 0 < q) (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 ≤ i2P2Ul_ell q z ∧ i2P2Ul_ell q z ≤ log (1+q) - log z := by
  have hn : 0 ≤ q * (1-z)^2 / z := div_nonneg (by positivity) hz.1.le
  have h := zero_lt_one.trans_le (le_add_of_nonneg_right hn)
  have he : 1 + q * (1-z)^2 / z ≤ (1+q)/z := by
    have hz2 : (1-z)^2 ≤ 1 := by nlinarith [hz.1, hz.2]
    calc
      _ = (z + q * (1-z)^2) / z := by rw [add_div, div_self hz.1.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right hz.1).2 (by
        nlinarith [mul_le_mul_of_nonneg_left hz2 hq.le, hz.2])
  unfold i2P2Ul_ell
  refine ⟨log_nonneg (by linarith), ?_⟩
  rw [← log_div (by positivity) hz.1.ne']
  exact log_le_log h he

private theorem i2P2Ul_log_unit_lint : IntegrableOn log (Ioo (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    intervalIntegral.intervalIntegrable_log'

/-- The electron-line logarithm and its log-weighted version are integrable. -/
theorem integrableOn_i2P2Ul_el {q : ℝ} (hq : 0 < q) :
    IntegrableOn (i2P2Ul_ell q) (Ioo 0 1) ∧
      IntegrableOn (fun z => -log z * i2P2Ul_ell q z) (Ioo 0 1) := by
  have hL := i2P2Ul_log_unit_lint
  have hC : IntegrableOn (fun _ : ℝ => log (1+q)) (Ioo 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have h2 : IntegrableOn (fun z : ℝ => log z^2) (Ioo 0 1) := by
    simpa only [sq_abs] using ParamHPL.integrableOn_abs_log_pow_Ioo 2
  have hm : Measurable (i2P2Ul_ell q) := by unfold i2P2Ul_ell; fun_prop
  constructor
  · refine (hC.sub hL).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun z hz => ?_))
    obtain ⟨h0, h1⟩ := i2P2Ul_ell_bound hq hz
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  · refine ((hL.neg.const_mul (log (1+q))).add h2).mono'
      (measurable_log.neg.mul hm).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun z hz => ?_))
    obtain ⟨h0, h1⟩ := i2P2Ul_ell_bound hq hz
    have hn : 0 ≤ -log z := neg_nonneg.mpr (log_nonpos hz.1.le hz.2.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn h0)]
    calc _ ≤ -log z * (log (1+q) - log z) := mul_le_mul_of_nonneg_left h1 hn
         _ = _ := by
           change _ = log (1+q) * -log z + log z^2
           ring

/-- Length of the admissible angular interval, clipped at zero. -/
@[expose] noncomputable def i2P2Ul_length (A B s : ℝ) : ℝ :=
  if A*B/(A+B) < s then min 1 (s/A) + min 1 (s/B) - 1 else 0

/-- Angular logarithm integrated over the admissible interval. -/
@[expose] noncomputable def i2P2Ul_angular (A B s : ℝ) : ℝ :=
  if A*B/(A+B) < s then
    i2P2UlThetaPrim s (min 1 (s/A)) + i2P2UlThetaPrim s (min 1 (s/B)) -
      i2P2UlThetaPrim s 1
  else 0

private theorem i2P2Ul_angular_nonempty {A B s : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hs : 0 < s) :
    max 0 (1-s/B) < min 1 (s/A) ↔ A*B/(A+B) < s := by
  have hA' := div_pos hs hA
  have hB' := div_pos hs hB
  have h : s/A + s/B = s*(A+B)/(A*B) := by field_simp; ring
  have h' : (1 : ℝ) < s/A+s/B ↔ A*B/(A+B) < s := by
    rw [h, one_lt_div (mul_pos hA hB), div_lt_iff₀ (add_pos hA hB)]
  rw [← h', lt_min_iff, max_lt_iff, max_lt_iff]
  constructor
  · intro h
    linarith [h.2.2]
  · intro h
    exact ⟨⟨zero_lt_one, by linarith⟩, ⟨hA', by linarith⟩⟩

private theorem i2P2Ul_angular_vol {A B s : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) :
    volume.real (Ioo (max 0 (1-s/B)) (min 1 (s/A))) = i2P2Ul_length A B s := by
  unfold i2P2Ul_length
  split_ifs with h
  · rw [Real.volume_real_Ioo_of_le ((i2P2Ul_angular_nonempty hA hB hs).2 h).le]
    have he : max 0 (1 - s / B) = 1 - min 1 (s / B) := by
      rcases le_total (s / B) 1 with h | h
      · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
      · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
    rw [he]
    ring
  · rw [Ioo_eq_empty (fun ht => h ((i2P2Ul_angular_nonempty hA hB hs).1 ht)),
      measureReal_empty]

private theorem i2P2Ul_angular_int {A B s : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) :
    (∫ θ in Ioo (max 0 (1-s/B)) (min 1 (s/A)), log (s / (θ * (1-θ)))) =
      i2P2Ul_angular A B s := by
  unfold i2P2Ul_angular
  split_ifs with h
  · exact integral_i2P2Ul_theta hA hB h
  · rw [Ioo_eq_empty (fun hh => h ((i2P2Ul_angular_nonempty hA hB hs).1 hh)), setIntegral_empty]

private theorem i2P2Ul_angular_log_lint {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun θ : ℝ => log (s / (θ * (1-θ)))) (Ioo 0 1) := by
  have hL := intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)
  have hR : IntervalIntegrable (fun θ : ℝ => log (1-θ)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using (hL.comp_sub_left 1).symm
  have hB := ((intervalIntegrable_const (c := log s)).sub (hL.add hR))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hB
  refine hB.congr_fun (fun θ hθ => ?_) measurableSet_Ioo
  have hv := (sub_pos.mpr hθ.2).ne'
  change _ = log (s / (θ * (1-θ)))
  rw [log_div hs.ne' (mul_ne_zero hθ.1.ne' hv), log_mul hθ.1.ne' hv]

/-- At fixed simplex coordinates, the two weights from each variable give the fiber integral. -/
theorem integral_i2P2Ul_fiber {A B s q : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hs : 0 < s) (hq : 0 < q) :
    (∫ θ in Ioo (max 0 (1-s/B)) (min 1 (s/A)), ∫ z in Ioo (0 : ℝ) 1,
      (1 / s) * ((1 / q) * (log (q / z * (s / (θ * (1-θ)))) *
        i2P2Ul_ell q z))) =
      (i2P2Ul_length A B s * (log q * i2P2Ul_elM q + i2P2Ul_elN q) +
        i2P2Ul_angular A B s * i2P2Ul_elM q) / (s*q) := by
  let T := Ioo (max 0 (1-s/B)) (min 1 (s/A))
  have hsub : T ⊆ Ioo (0 : ℝ) 1 :=
    fun _ h => ⟨(le_max_left _ _).trans_lt h.1, h.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hM, hN⟩ := integrableOn_i2P2Ul_el hq
  let W (θ : ℝ) := log (s / (θ * (1-θ)))
  have hE (θ : ℝ) (hθ : θ ∈ T) :
      (∫ z in Ioo (0 : ℝ) 1,
        (1/s) * ((1/q) * (log (q/z * (s / (θ * (1-θ)))) * i2P2Ul_ell q z))) =
        (1/(s*q)) * ((log q+W θ) * i2P2Ul_elM q + i2P2Ul_elN q) := by
    have hθ' := hsub hθ
    have hW : 0 < s / (θ * (1-θ)) :=
      div_pos hs (mul_pos hθ'.1 (sub_pos.mpr hθ'.2))
    have he (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
        (1/s) * ((1/q) * (log (q/z * (s / (θ * (1-θ)))) * i2P2Ul_ell q z)) =
          (1/(s*q)) * ((log q+W θ) * i2P2Ul_ell q z + -log z * i2P2Ul_ell q z) := by
      rw [log_mul (div_pos hq hz.1).ne' hW.ne', log_div hq.ne' hz.1.ne']
      unfold W
      field_simp [hs.ne', hq.ne']
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul,
      integral_add (hM.const_mul _) hN, integral_const_mul]
    rfl
  change (∫ θ in T, _) = _
  rw [setIntegral_congr_fun measurableSet_Ioo hE, integral_const_mul]
  have hI : IntegrableOn W T := (i2P2Ul_angular_log_lint hs).mono_set hsub
  have hC : IntegrableOn (fun _ : ℝ => log q) T :=
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) :
      IntegrableOn (fun _ : ℝ => log q) (Ioo 0 1)).mono_set hsub
  have hC' : IntegrableOn (fun _ : ℝ => i2P2Ul_elN q) T :=
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) :
      IntegrableOn (fun _ : ℝ => i2P2Ul_elN q) (Ioo 0 1)).mono_set hsub
  have hlint : IntegrableOn (fun θ => (log q + W θ) * i2P2Ul_elM q) T :=
    (hC.add hI).mul_const _
  rw [integral_add hlint hC', integral_mul_const, integral_add hC hI]
  simp only [setIntegral_const, smul_eq_mul, T, W, i2P2Ul_angular_vol hA hB hs,
    i2P2Ul_angular_int hA hB hs]
  ring

end QED.ThreeLoopD
