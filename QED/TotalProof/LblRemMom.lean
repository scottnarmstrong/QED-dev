/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemParts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The momentum integrals of the remainder estimate

Proof of `PartMomOne` and `PartMomThree`. The quadrant is divided into `Q₁ ≤ Q₂` and `Q₂ < Q₁`,
which are mirror images. With `M` the larger momentum and `e = 1/40000`, the integral over the
smaller one is at most `e M (la/2 log(1 + M²/e) + (lb/2 + oa + ob) M²/(e + M²))`. The integral over
`M` is split at `2` (first part) and at `3` (second part), with elementary primitives. All integrals
are computed in `ℝ≥0∞`; integrability follows from the bound.
-/

public section

open MeasureTheory Set Filter Topology

namespace QED.TotalProof.Lbl

/-! ### Upper bounds from primitives -/

theorem lintegral_Ioc_le_of_deriv {g D Φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn Φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt Φ (D x) x)
    (h0 : ∀ x ∈ Ioo a b, 0 ≤ D x) (hg : ∀ x ∈ Ioo a b, g x ≤ D x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (g x) ≤ ENNReal.ofReal (Φ b - Φ a) := by
  have hi : IntegrableOn D (Ioc a b) := intervalIntegral.integrableOn_deriv_of_nonneg hc hd h0
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hi)
  rw [intervalIntegral.integral_of_le hab] at hv
  have hae : ∀ᵐ x ∂(volume.restrict (Ioc a b)), x ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  rw [← hv, ofReal_integral_eq_lintegral_ofReal hi (hae.mono fun x hx => h0 x hx)]
  exact lintegral_mono_ae (hae.mono fun x hx => ENNReal.ofReal_le_ofReal (hg x hx))

theorem lintegral_Ioi_le_of_deriv {g D Φ : ℝ → ℝ} {a l : ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt Φ (D x) x) (h0 : ∀ x ∈ Ioi a, 0 ≤ D x)
    (hg : ∀ x ∈ Ioi a, g x ≤ D x) (hl : Tendsto Φ atTop (𝓝 l)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (g x) ≤ ENNReal.ofReal (l - Φ a) := by
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd h0 hl
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi a)), x ∈ Ioi a := ae_restrict_mem measurableSet_Ioi
  rw [← integral_Ioi_of_hasDerivAt_of_nonneg' hd h0 hl,
    ofReal_integral_eq_lintegral_ofReal hi (hae.mono fun x hx => h0 x hx)]
  exact lintegral_mono_ae (hae.mono fun x hx => ENNReal.ofReal_le_ofReal (hg x hx))

/-! ### The logarithm -/

/-- `log (1 + M²/e)` at `e = 1/40000`. -/
@[expose] noncomputable def cutLog (M : ℝ) : ℝ := Real.log (1 + 40000 * M ^ 2)

theorem cutLog_nonneg (M : ℝ) : 0 ≤ cutLog M := Real.log_nonneg (by nlinarith [sq_nonneg M])

theorem cutLog_le (M : ℝ) : cutLog M ≤ 40000 * M ^ 2 := by
  have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 40000 * M ^ 2)
  unfold cutLog
  linarith

theorem hasDerivAt_cutLog (M : ℝ) : HasDerivAt cutLog (2 * M / (1 / 40000 + M ^ 2)) M := by
  have h : HasDerivAt (fun M : ℝ => 1 + 40000 * M ^ 2) (80000 * M) M := by
    refine (((hasDerivAt_pow 2 M).const_mul 40000).const_add 1).congr_deriv ?_
    norm_num
    ring
  refine (h.log (by positivity)).congr_deriv ?_
  field_simp
  ring

theorem continuous_cutLog : Continuous cutLog :=
  continuous_iff_continuousAt.2 fun M => (hasDerivAt_cutLog M).continuousAt

theorem cutLog_le_of_exp {M : ℝ} (n : ℕ) (h : 1 + 40000 * M ^ 2 ≤ 2.718 ^ n) : cutLog M ≤ n := by
  unfold cutLog
  rw [Real.log_le_iff_le_exp (by positivity)]
  refine h.trans ?_
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n

theorem cutLog_two : cutLog 2 ≤ 12 := by
  exact_mod_cast cutLog_le_of_exp (M := 2) 12 (by norm_num)

theorem cutLog_three : cutLog 3 ≤ 13 := by
  exact_mod_cast cutLog_le_of_exp (M := 3) 13 (by norm_num)

theorem cutLog_mono {M R : ℝ} (h0 : 0 ≤ M) (h : M ≤ R) : cutLog M ≤ cutLog R := by
  unfold cutLog
  gcongr

theorem tendsto_cutLog_div : Tendsto (fun M => cutLog M / M) atTop (𝓝 0) := by
  have hy : Tendsto (fun M : ℝ => 1 + 200 * M) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num))
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hy).const_mul 402
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with M hM
    exact div_nonneg (cutLog_nonneg M) hM.le
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hp : 0 < 1 + 200 * M := by linarith
    have hl : 0 ≤ Real.log (1 + 200 * M) := Real.log_nonneg (by linarith)
    have h1 : cutLog M ≤ 2 * Real.log (1 + 200 * M) := by
      have e : (2 : ℝ) * Real.log (1 + 200 * M) = Real.log ((1 + 200 * M) ^ 2) := by
        rw [Real.log_pow]; norm_num
      rw [e]
      exact Real.log_le_log (by positivity) (by nlinarith)
    simp only [Function.comp_apply, id_eq]
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hp]
    nlinarith

/-! ### The integral over the smaller momentum -/

/-- The bound of the integral over the smaller momentum. -/
@[expose] noncomputable def momLayer (la s M : ℝ) : ℝ :=
  1 / 40000 * M * (la / 2 * cutLog M + s * (M ^ 2 / (1 / 40000 + M ^ 2)))

theorem lintegral_momWeight_le {la lb oa ob M w : ℝ} (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hoa : 0 ≤ oa) (hob : 0 ≤ ob) (hM : 0 < M) (hw : 0 ≤ w) :
    ∫⁻ x in Ioc 0 M, ENNReal.ofReal (momWeight la lb oa ob x M * w) ≤
      ENNReal.ofReal (momLayer la (lb / 2 + oa + ob) M * w) := by
  set c := M ^ 2 / (1 / 40000 + M ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcut : massCut M * M = 1 / 40000 * (c / M) := by
    rw [hc]; unfold massCut; field_simp
  have key := lintegral_Ioc_le_of_deriv (g := fun x => momWeight la lb oa ob x M * w)
    (Φ := fun x => 1 / 40000 * (la * M / 2 * cutLog x + oa * c * x + lb * (c / M) *
      (x ^ 2 / 2) + ob * c * x) * w)
    (D := fun x => 1 / 40000 * (la * M / 2 * (2 * x / (1 / 40000 + x ^ 2)) + oa * c +
      lb * (c / M) * x + ob * c) * w) hM.le ?_ ?_ ?_ ?_
  · refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have h0 : cutLog 0 = 0 := by simp [cutLog]
    simp only [h0]
    unfold momLayer
    rw [← hc]
    field_simp
    ring
  · have := continuous_cutLog
    fun_prop
  · intro x _
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_
      norm_num
    refine (((((((hasDerivAt_cutLog x).const_mul (la * M / 2)).add
      ((hasDerivAt_id' x).const_mul (oa * c))).add (h2.const_mul (lb * (c / M)))).add
      ((hasDerivAt_id' x).const_mul (ob * c))).const_mul (1 / 40000)).mul_const w).congr_deriv ?_
    ring
  · intro x hx
    have := hx.1
    positivity
  · intro x hx
    refine mul_le_mul_of_nonneg_right ?_ hw
    have hx0 := hx.1
    have e1 : massCut x * (la * (x * M)) =
        1 / 40000 * (la * M / 2 * (2 * x / (1 / 40000 + x ^ 2))) := by
      unfold massCut; field_simp
    have e2 : massCut x * x ^ 2 ≤ 1 / 40000 * c := by
      have : massCut x * x ^ 2 = 1 / 40000 * (x ^ 2 / (1 / 40000 + x ^ 2)) := by
        unfold massCut; field_simp
      rw [this, hc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_self_le_mul_self hx0.le hx.2.le]
    have e3 : massCut M * M ^ 2 = 1 / 40000 * c := by
      rw [hc]; unfold massCut; field_simp
    have e4 : massCut M * (lb * (x * M)) = 1 / 40000 * (lb * (c / M) * x) := by
      rw [show massCut M * (lb * (x * M)) = lb * x * (massCut M * M) by ring, hcut]; ring
    have e5 := mul_le_mul_of_nonneg_left e2 hoa
    have e6 : ob * (massCut M * M ^ 2) = ob * (1 / 40000 * c) := by rw [e3]
    unfold momWeight
    linarith

/-! ### The integral over the larger momentum -/

/-- The tail `M > R`. -/
theorem lintegral_tail_le {g : ℝ → ℝ} {a b R L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R)
    (hL : cutLog R ≤ L) (hg : ∀ M ∈ Ioi R, g M ≤ (a * cutLog M + b) / M ^ 2) :
    ∫⁻ M in Ioi R, ENNReal.ofReal (g M) ≤ ENNReal.ofReal ((a * (L + 2) + b) / R) := by
  have hD : ∀ M : ℝ, 0 < M → (a * cutLog M + b) / M ^ 2 ≤
      (a * (cutLog M + 2) + b) / M ^ 2 - a * (2 * M / (1 / 40000 + M ^ 2)) / M := by
    intro M hM
    have e : (a * (cutLog M + 2) + b) / M ^ 2 - a * (2 * M / (1 / 40000 + M ^ 2)) / M -
        (a * cutLog M + b) / M ^ 2 = a * (1 / 20000 / (M ^ 2 * (1 / 40000 + M ^ 2))) := by
      field_simp
      ring
    have : 0 ≤ a * (1 / 20000 / (M ^ 2 * (1 / 40000 + M ^ 2))) := by positivity
    linarith
  have key := lintegral_Ioi_le_of_deriv (g := g) (a := R) (l := 0)
    (Φ := fun M => -((a * (cutLog M + 2) + b) / M))
    (D := fun M => (a * (cutLog M + 2) + b) / M ^ 2 -
      a * (2 * M / (1 / 40000 + M ^ 2)) / M) ?_ ?_ ?_ ?_
  · refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [zero_sub, neg_neg]
    gcongr
  · intro M hM
    have hM0 : 0 < M := hR.trans_le hM
    refine ((((((hasDerivAt_cutLog M).add_const 2).const_mul a).add_const b).div
      (hasDerivAt_id' M) hM0.ne').neg).congr_deriv ?_
    field_simp
    ring
  · intro M hM
    have hM0 : 0 < M := hR.trans hM
    have := cutLog_nonneg M
    exact (by positivity : 0 ≤ (a * cutLog M + b) / M ^ 2).trans (hD M hM0)
  · intro M hM
    exact (hg M hM).trans (hD M (hR.trans hM))
  · have h := ((tendsto_cutLog_div.const_mul a).add
      (tendsto_inv_atTop_zero.const_mul (2 * a + b))).neg
    simp only [mul_zero, add_zero, neg_zero] at h
    refine h.congr fun M => ?_
    ring

theorem lintegral_Ioi_split {g : ℝ → ℝ} {R A B : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∫⁻ M in Ioc 0 R, ENNReal.ofReal (g M) ≤ ENNReal.ofReal A)
    (h2 : ∫⁻ M in Ioi R, ENNReal.ofReal (g M) ≤ ENNReal.ofReal B) :
    ∫⁻ M in Ioi 0, ENNReal.ofReal (g M) ≤ ENNReal.ofReal (A + B) := by
  rw [← Ioc_union_Ioi_eq_Ioi hR, ENNReal.ofReal_add hA hB]
  exact (lintegral_union_le _ _ _).trans (add_le_add h1 h2)

theorem momLayer_le {la s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M) :
    momLayer la s M ≤ 1 / 40000 * M * (la / 2 * cutLog M + s) := by
  have : M ^ 2 / (1 / 40000 + M ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  unfold momLayer
  gcongr
  exact mul_le_of_le_one_right hs this

theorem momLayer_nonneg {la s M : ℝ} (hla : 0 ≤ la) (hs : 0 ≤ s) (hM : 0 < M) :
    0 ≤ momLayer la s M := by
  have := cutLog_nonneg M
  unfold momLayer
  positivity

/-- The larger momentum in the first part. -/
theorem lintegral_layer_one {F K la s : ℝ} (hF : 0 ≤ F) (hK : 0 ≤ K) (hla : 0 ≤ la)
    (hs : 0 ≤ s) :
    ∫⁻ M in Ioi 0, ENNReal.ofReal (momLayer la s M * (min F (K / M ^ 1) / M ^ 2)) ≤
      ENNReal.ofReal (1 / 40000 * F * (21 * la + 6 * s) +
        1 / 40000 * K * (7 / 2 * la + s / 2)) := by
  refine lintegral_Ioi_split (R := 2) (by norm_num) (by positivity) (by positivity) ?_ ?_
  · have key := lintegral_Ioc_le_of_deriv
      (g := fun M => momLayer la s M * (min F (K / M ^ 1) / M ^ 2)) (a := 0) (b := 2)
      (Φ := fun M => 1 / 40000 * F * (la / 2 * (cutLog M ^ 2 / 4 + cutLog M / 2) +
        s * (cutLog M / 2)))
      (D := fun M => 1 / 40000 * F * (la / 2 * (cutLog M * (M / (1 / 40000 + M ^ 2)) +
        M / (1 / 40000 + M ^ 2)) + s * (M / (1 / 40000 + M ^ 2)))) (by norm_num) ?_ ?_ ?_ ?_
    · refine key.trans (ENNReal.ofReal_le_ofReal ?_)
      have h0 : cutLog 0 = 0 := by simp [cutLog]
      have h1 := cutLog_nonneg 2
      have h2 := cutLog_two
      have h3 : cutLog 2 ^ 2 ≤ 144 := by nlinarith
      simp only [h0]
      have : la / 2 * (cutLog 2 ^ 2 / 4 + cutLog 2 / 2) + s * (cutLog 2 / 2) ≤
          la / 2 * (144 / 4 + 12 / 2) + s * (12 / 2) := by gcongr
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 / 40000 * F)
      linarith
    · have := continuous_cutLog
      fun_prop
    · intro M _
      have h := hasDerivAt_cutLog M
      refine (((((h.pow 2).div_const 4).add (h.div_const 2)).const_mul (la / 2)).add
        ((h.div_const 2).const_mul s) |>.const_mul (1 / 40000 * F)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    · intro M hM
      have := hM.1
      have := cutLog_nonneg M
      positivity
    · intro M hM
      have hM0 := hM.1
      have h1 : min F (K / M ^ 1) / M ^ 2 ≤ F / M ^ 2 := by gcongr; exact min_le_left _ _
      refine (mul_le_mul_of_nonneg_left h1 (momLayer_nonneg hla hs hM0)).trans ?_
      have e : 1 / 40000 * F * (la / 2 * (cutLog M * (M / (1 / 40000 + M ^ 2)) +
          M / (1 / 40000 + M ^ 2)) + s * (M / (1 / 40000 + M ^ 2))) -
          momLayer la s M * (F / M ^ 2) =
          1 / 40000 * F * (la / 2 * ((40000 * M ^ 2 - cutLog M) *
            (1 / 40000 / (M * (1 / 40000 + M ^ 2))))) := by
        unfold momLayer
        field_simp
        ring
      have h2 : 0 ≤ 40000 * M ^ 2 - cutLog M := sub_nonneg.2 (cutLog_le M)
      have : 0 ≤ 1 / 40000 * F * (la / 2 * ((40000 * M ^ 2 - cutLog M) *
            (1 / 40000 / (M * (1 / 40000 + M ^ 2))))) := by positivity
      linarith
  · refine (lintegral_tail_le (a := 1 / 40000 * K * (la / 2)) (b := 1 / 40000 * K * s)
      (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 2) cutLog_two fun M hM => ?_).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
    have hM0 : 0 < M := lt_trans (by norm_num) hM
    have h1 : min F (K / M ^ 1) / M ^ 2 ≤ K / M ^ 1 / M ^ 2 := by gcongr; exact min_le_right _ _
    refine (mul_le_mul (momLayer_le hs hM0) h1 (by positivity) ?_).trans (le_of_eq ?_)
    · have := cutLog_nonneg M
      positivity
    · field_simp

/-- The larger momentum in the second part. -/
theorem lintegral_layer_three {F K la s : ℝ} (hF : 0 ≤ F) (hK : 0 ≤ K) (hla : 0 ≤ la)
    (hs : 0 ≤ s) :
    ∫⁻ M in Ioi 0, ENNReal.ofReal (momLayer la s M * min F (K / M ^ 3)) ≤
      ENNReal.ofReal (1 / 40000 * F * (117 / 4 * la + 9 / 2 * s) +
        1 / 40000 * K * (5 / 2 * la + s / 3)) := by
  refine lintegral_Ioi_split (R := 3) (by norm_num) (by positivity) (by positivity) ?_ ?_
  · have key := lintegral_Ioc_le_of_deriv
      (g := fun M => momLayer la s M * min F (K / M ^ 3)) (a := 0) (b := 3)
      (Φ := fun M => 1 / 40000 * (la / 2 * 13 + s) * F * (M ^ 2 / 2))
      (D := fun M => 1 / 40000 * (la / 2 * 13 + s) * F * M) (by norm_num) (by fun_prop) ?_ ?_ ?_
    · exact key.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
    · intro M _
      refine (((hasDerivAt_pow 2 M).div_const 2).const_mul _).congr_deriv ?_
      norm_num
    · intro M hM
      have := hM.1
      positivity
    · intro M hM
      have hM0 := hM.1
      have h1 : cutLog M ≤ 13 := (cutLog_mono hM0.le hM.2.le).trans cutLog_three
      have h2 : momLayer la s M ≤ 1 / 40000 * M * (la / 2 * 13 + s) :=
        (momLayer_le hs hM0).trans (by gcongr)
      refine (mul_le_mul h2 (min_le_left _ _) (by positivity) (by positivity)).trans
        (le_of_eq (by ring))
  · refine (lintegral_tail_le (a := 1 / 40000 * K * (la / 2)) (b := 1 / 40000 * K * s)
      (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 3) cutLog_three
      fun M hM => ?_).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
    have hM0 : 0 < M := lt_trans (by norm_num) hM
    refine (mul_le_mul (momLayer_le hs hM0) (min_le_right F (K / M ^ 3)) (by positivity)
      ?_).trans (le_of_eq ?_)
    · have := cutLog_nonneg M
      positivity
    · field_simp

/-! ### The quadrant -/

theorem momWeight_swap (la lb oa ob Q₁ Q₂ : ℝ) :
    momWeight la lb oa ob Q₁ Q₂ = momWeight lb la ob oa Q₂ Q₁ := by
  unfold momWeight; ring

theorem measurable_momWeight (la lb oa ob : ℝ) :
    Measurable fun q : ℝ × ℝ => momWeight la lb oa ob q.1 q.2 := by
  unfold momWeight massCut
  fun_prop

theorem momWeight_nonneg {la lb oa ob Q₁ Q₂ : ℝ} (hla : 0 ≤ la) (hlb : 0 ≤ lb) (hoa : 0 ≤ oa)
    (hob : 0 ≤ ob) (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) : 0 ≤ momWeight la lb oa ob Q₁ Q₂ := by
  unfold momWeight massCut
  positivity

/-- The part `Q₁ ≤ Q₂` of a weight, extended by zero. -/
@[expose] noncomputable def momHalf (la lb oa ob : ℝ) (W : ℝ → ℝ) (q : ℝ × ℝ) : ENNReal :=
  if q.1 ≤ q.2 then ENNReal.ofReal (momWeight la lb oa ob q.1 q.2 * W q.2) else 0

theorem measurable_momHalf (la lb oa ob : ℝ) {W : ℝ → ℝ} (hW : Measurable W) :
    Measurable (momHalf la lb oa ob W) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    ((measurable_momWeight la lb oa ob).mul (hW.comp measurable_snd)).ennreal_ofReal
    measurable_const

theorem lintegral_momHalf_le {la lb oa ob C : ℝ} {W : ℝ → ℝ} (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hoa : 0 ≤ oa) (hob : 0 ≤ ob) (hW : ∀ M, 0 < M → 0 ≤ W M)
    (h : ∫⁻ M in Ioi 0, ENNReal.ofReal (momLayer la (lb / 2 + oa + ob) M * W M) ≤
      ENNReal.ofReal C) :
    ∫⁻ M in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), momHalf la lb oa ob W (x, M) ≤
      ENNReal.ofReal C := by
  refine (setLIntegral_mono' measurableSet_Ioi fun M hM => ?_).trans h
  refine le_trans (le_of_eq ?_) (lintegral_momWeight_le hla hlb hoa hob hM (hW M hM))
  rw [← Ioi_inter_Iic, inter_comm, ← setLIntegral_indicator measurableSet_Iic]
  rfl

/-- The two halves together. -/
theorem integral_quadrant_le {la lb oa ob CA CB : ℝ} {f : ℝ × ℝ → ℝ} {WA WB : ℝ → ℝ}
    (hla : 0 ≤ la) (hlb : 0 ≤ lb) (hoa : 0 ≤ oa) (hob : 0 ≤ ob) (hf : Measurable f)
    (mA : Measurable WA) (mB : Measurable WB)
    (pA : ∀ M, 0 < M → 0 ≤ WA M) (pB : ∀ M, 0 < M → 0 ≤ WB M)
    (eA : ∀ x M, 0 < x → x ≤ M → f (x, M) = momWeight la lb oa ob x M * WA M)
    (eB : ∀ x M, 0 < x → x < M → f (M, x) = momWeight la lb oa ob M x * WB M)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (iA : ∫⁻ M in Ioi 0, ENNReal.ofReal (momLayer la (lb / 2 + oa + ob) M * WA M) ≤
      ENNReal.ofReal CA)
    (iB : ∫⁻ M in Ioi 0, ENNReal.ofReal (momLayer lb (la / 2 + ob + oa) M * WB M) ≤
      ENNReal.ofReal CB) :
    IntegrableOn f (Ioi 0 ×ˢ Ioi 0) ∧ ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f q ≤ CA + CB := by
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hA := measurable_momHalf la lb oa ob mA
  have hB := measurable_momHalf lb la ob oa mB
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem hm] with q hq
    rcases le_or_gt q.1 q.2 with h | h
    · rw [Pi.zero_apply, ← Prod.mk.eta (p := q), eA _ _ hq.1 h]
      exact mul_nonneg (momWeight_nonneg hla hlb hoa hob hq.1 hq.2) (pA _ hq.2)
    · rw [Pi.zero_apply, ← Prod.mk.eta (p := q), eB _ _ hq.2 h]
      exact mul_nonneg (momWeight_nonneg hla hlb hoa hob hq.1 hq.2) (pB _ hq.1)
  have hle : ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (f q) ≤
      ENNReal.ofReal (CA + CB) := by
    calc ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (f q)
        ≤ ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
            (momHalf la lb oa ob WA q + momHalf lb la ob oa WB q.swap) := by
          refine setLIntegral_mono' hm fun q hq => ?_
          rcases le_or_gt q.1 q.2 with h | h
          · refine le_trans (le_of_eq ?_) le_self_add
            rw [momHalf, ite_eq_left h, ← eA _ _ hq.1 h]
          · refine le_trans (le_of_eq ?_) le_add_self
            rw [momHalf, ite_eq_left (by exact h.le), ← momWeight_swap]
            simp only [Prod.fst_swap, Prod.snd_swap]
            rw [← eB _ _ hq.2 h]
      _ = (∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), momHalf la lb oa ob WA q) +
            ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), momHalf lb la ob oa WB q.swap :=
          lintegral_add_left hA _
      _ ≤ ENNReal.ofReal CA + ENNReal.ofReal CB := by
          rw [Measure.volume_eq_prod]
          refine add_le_add ?_ ?_
          · rw [setLIntegral_prod_symm _ hA.aemeasurable]
            exact lintegral_momHalf_le hla hlb hoa hob pA iA
          · rw [setLIntegral_prod (fun q => momHalf lb la ob oa WB q.swap)
              (hB.comp measurable_swap).aemeasurable]
            exact lintegral_momHalf_le hlb hla hob hoa pB iB
      _ = ENNReal.ofReal (CA + CB) := (ENNReal.ofReal_add hCA hCB).symm
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal h0]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hCA hCB) hle

theorem measurable_capDecay (F K₁ K₂ : ℝ) (p : ℕ) :
    Measurable fun q : ℝ × ℝ => capDecay F K₁ K₂ p q.1 q.2 := by
  unfold capDecay
  have : Measurable fun q : ℝ × ℝ => if q.1 ≤ q.2 then K₂ else K₁ :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
      measurable_const
  fun_prop

/-- Part E1. -/
theorem partMomOne : PartMomOne := by
  intro F K₁ K₂ la lb oa ob hF h₁ h₂ hla hlb hoa hob
  have hW : ∀ K : ℝ, Measurable fun M : ℝ => min F (K / M ^ 1) / M ^ 2 := fun K => by fun_prop
  have hp : ∀ K : ℝ, 0 ≤ K → ∀ M : ℝ, 0 < M → 0 ≤ min F (K / M ^ 1) / M ^ 2 :=
    fun K hK M hM => by positivity
  have key := integral_quadrant_le (f := fun q => momWeight la lb oa ob q.1 q.2 /
      max q.1 q.2 ^ 2 * capDecay F K₁ K₂ 1 q.1 q.2) hla hlb hoa hob
    (((measurable_momWeight la lb oa ob).div (by fun_prop)).mul (measurable_capDecay F K₁ K₂ 1))
    (hW K₂) (hW K₁) (hp K₂ h₂) (hp K₁ h₁)
    (fun x M _ h => by simp only [capDecay, ite_eq_left h, max_eq_right h]; ring)
    (fun x M _ h => by simp only [capDecay, ite_eq_right (not_le.2 h), max_eq_left h.le]; ring)
    (by positivity) (by positivity)
    (lintegral_layer_one hF h₂ hla (by positivity)) (lintegral_layer_one hF h₁ hlb (by positivity))
  refine ⟨key.1, key.2.trans ?_⟩
  linarith [mul_nonneg hF hla, mul_nonneg hF hlb, mul_nonneg hF hoa, mul_nonneg hF hob,
    mul_nonneg h₁ hla, mul_nonneg h₁ hlb, mul_nonneg h₁ hoa, mul_nonneg h₁ hob,
    mul_nonneg h₂ hla, mul_nonneg h₂ hlb, mul_nonneg h₂ hoa, mul_nonneg h₂ hob]

/-- Part E2. -/
theorem partMomThree : PartMomThree := by
  intro F K₁ K₂ la lb oa ob hF h₁ h₂ hla hlb hoa hob
  have hW : ∀ K : ℝ, Measurable fun M : ℝ => min F (K / M ^ 3) := fun K => by fun_prop
  have hp : ∀ K : ℝ, 0 ≤ K → ∀ M : ℝ, 0 < M → 0 ≤ min F (K / M ^ 3) :=
    fun K hK M hM => by positivity
  have key := integral_quadrant_le (f := fun q => momWeight la lb oa ob q.1 q.2 *
      capDecay F K₁ K₂ 3 q.1 q.2) hla hlb hoa hob
    ((measurable_momWeight la lb oa ob).mul (measurable_capDecay F K₁ K₂ 3))
    (hW K₂) (hW K₁) (hp K₂ h₂) (hp K₁ h₁)
    (fun x M _ h => by simp only [capDecay, ite_eq_left h, max_eq_right h])
    (fun x M _ h => by simp only [capDecay, ite_eq_right (not_le.2 h), max_eq_left h.le])
    (by positivity) (by positivity)
    (lintegral_layer_three hF h₂ hla (by positivity))
    (lintegral_layer_three hF h₁ hlb (by positivity))
  refine ⟨key.1, key.2.trans ?_⟩
  linarith [mul_nonneg hF hla, mul_nonneg hF hlb, mul_nonneg hF hoa, mul_nonneg hF hob,
    mul_nonneg h₁ hla, mul_nonneg h₁ hlb, mul_nonneg h₁ hoa, mul_nonneg h₁ hob,
    mul_nonneg h₂ hla, mul_nonneg h₂ hlb, mul_nonneg h₂ hoa, mul_nonneg h₂ hob]

end QED.TotalProof.Lbl

end
