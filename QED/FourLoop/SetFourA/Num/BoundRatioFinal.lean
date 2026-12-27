/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundEllipse

/-!
# The bounds in the ratio

`coreBound` and `longBound`: the statements `CoreBound` and `LongBound` of the contract, for the
integral over the angular variable as a function of the complex ratio.
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The continuation of `weighted` at a real angular variable. -/
noncomputable def shapeC (M r : ℂ) (w : ℝ) : ℂ :=
  weightedC M r w (√(1 - w ^ 2) * rootC r w)

/-- The continuation of `ratioIntegral`. -/
noncomputable def ratioC (M r : ℂ) : ℂ := ∫ w in Ioo (0 : ℝ) 1, shapeC M r w

theorem sqrt_sq_real {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) : √(1 - w ^ 2) ^ 2 = 1 - w ^ 2 :=
  Real.sq_sqrt (by linarith [pow_le_one₀ (n := 2) h₀ h₁])

theorem isAreaRoot_shape (r : ℂ) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    IsAreaRoot r w (√(1 - w ^ 2) * rootC r w) := by
  refine isAreaRoot_mul ?_
  rw [← ofReal_pow, sqrt_sq_real h₀ h₁]
  push_cast
  rfl

theorem shapeC_ofReal {x r w : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    shapeC (Real.exp x : ℝ) r w = (weighted x r w : ℂ) := by
  rw [shapeC, root_areaFactor ⟨hr.1.le, hr.2.le⟩ ⟨hw.1.le, hw.2.le⟩ (Real.sqrt_nonneg _)
    (sqrt_sq_real hw.1.le hw.2.le), weightedC_ofReal hr hw]

theorem ratioC_ofReal {x r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ratioC (Real.exp x : ℝ) r = (ratioIntegral x r : ℂ) := by
  rw [ratioC, ratioIntegral, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ shapeC_ofReal hr hw

/-- The conditions on a complex ratio for the root of the area factor. -/
def RootRatio (r : ℂ) : Prop := ‖r‖ < 2 ∧ -1 < r.re

theorem RootRatio.eventually {r : ℂ} (h : RootRatio r) : ∀ᶠ z in 𝓝 r, RootRatio z :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds h.1)).and
    (continuous_re.continuousAt.eventually (lt_mem_nhds h.2))

theorem RootRatio.pos {r : ℂ} (h : RootRatio r) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    0 < (2 - r * (1 - w)).re ∧ 0 < (2 + r * (1 + w)).re := by
  have a := (re_le_norm r).trans_lt h.1
  have b := h.2
  have e₁ : (1 : ℂ) - w = ((1 - w : ℝ) : ℂ) := by push_cast; rfl
  have e₂ : (1 : ℂ) + w = ((1 + w : ℝ) : ℂ) := by push_cast; rfl
  rw [e₁, e₂, sub_re, add_re, re_mul_ofReal, re_mul_ofReal, re_ofNat]
  constructor <;> nlinarith

/-- The integrand is continuous in the ratio and the angular variable together. -/
theorem continuousAt_shapeC {M r : ℂ} {w : ℝ} (h : Regular M r w) (hr : RootRatio r)
    (h₀ : 0 ≤ w) (h₁ : w ≤ 1) : ContinuousAt (fun p : ℂ × ℝ ↦ shapeC M p.1 p.2) (r, w) := by
  obtain ⟨p₁, p₂⟩ := hr.pos h₀ h₁
  have k := (differentiableAt_weightedC h (√(1 - w ^ 2) * rootC r w)).continuousAt
  have l := (differentiableAt_rootC p₁ p₂).continuousAt
  have c₁ : ContinuousAt (fun p : ℂ × ℝ ↦ (p.1, (p.2 : ℂ))) (r, w) := by fun_prop
  have c₂ : ContinuousAt (fun p : ℂ × ℝ ↦ rootC p.1 p.2) (r, w) :=
    ContinuousAt.comp (g := fun v : ℂ × ℂ ↦ rootC v.1 v.2) (f := fun p : ℂ × ℝ ↦ (p.1, (p.2 : ℂ)))
      (x := (r, w)) l c₁
  have c₃ : ContinuousAt (fun p : ℂ × ℝ ↦ (√(1 - p.2 ^ 2) : ℂ)) (r, w) := by fun_prop
  have c₄ : ContinuousAt (fun p : ℂ × ℝ ↦ ((M, p.1, (p.2 : ℂ)), (√(1 - p.2 ^ 2) : ℂ) *
      rootC p.1 p.2)) (r, w) := (continuousAt_const.prodMk c₁).prodMk (c₃.mul c₂)
  exact ContinuousAt.comp (g := fun v : (ℂ × ℂ × ℂ) × ℂ ↦ weightedC v.1.1 v.1.2.1 v.1.2.2 v.2)
    (f := fun p : ℂ × ℝ ↦ ((M, p.1, (p.2 : ℂ)), (√(1 - p.2 ^ 2) : ℂ) * rootC p.1 p.2))
    (x := (r, w)) k c₄

theorem differentiableAt_shapeC {M r : ℂ} {w : ℝ} (h : Regular M r w) (hr : RootRatio r)
    (h₀ : 0 ≤ w) (h₁ : w ≤ 1) : DifferentiableAt ℂ (fun r ↦ shapeC M r w) r := by
  obtain ⟨p₁, p₂⟩ := hr.pos h₀ h₁
  have k := differentiableAt_weightedC h (√(1 - w ^ 2) * rootC r w)
  have c₁ : DifferentiableAt ℂ (fun r : ℂ ↦ (r, (w : ℂ))) r := by fun_prop
  have c₂ : DifferentiableAt ℂ (fun r : ℂ ↦ rootC r w) r :=
    DifferentiableAt.comp r (g := fun v : ℂ × ℂ ↦ rootC v.1 v.2) (f := fun r : ℂ ↦ (r, (w : ℂ)))
      (differentiableAt_rootC p₁ p₂) c₁
  exact DifferentiableAt.comp r
    (g := fun v : (ℂ × ℂ × ℂ) × ℂ ↦ weightedC v.1.1 v.1.2.1 v.1.2.2 v.2)
    (f := fun r : ℂ ↦ ((M, r, (w : ℂ)), (√(1 - w ^ 2) : ℂ) * rootC r w)) k
    (((differentiableAt_const _).prodMk c₁).prodMk ((differentiableAt_const _).mul c₂))

/-- **The integral over the angular variable is holomorphic in the ratio.** -/
theorem differentiableAt_ratioC {M r : ℂ} (h : ∀ w ∈ Icc (0 : ℝ) 1, Regular M r w)
    (hr : RootRatio r) : DifferentiableAt ℂ (ratioC M) r := by
  have ev : ∀ᶠ z in 𝓝 r, ∀ w ∈ Icc (0 : ℝ) 1, Regular M z w := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun w hw ↦ ?_
    have c : ContinuousAt (fun p : ℂ × ℝ ↦ (M, p.1, (p.2 : ℂ))) (r, w) := by fun_prop
    exact c.eventually (h w hw).eventually
  unfold ratioC
  refine differentiableAt_integral_compact isCompact_Icc Ioo_subset_Icc_self measurableSet_Ioo
    (by simp) (fun w hw ↦ continuousAt_shapeC (h w hw) hr hw.1 hw.2) ?_ ?_
  · filter_upwards [ev, hr.eventually] with z hz hz' w hw
    exact differentiableAt_shapeC (hz w hw) hz' hw.1 hw.2
  · filter_upwards [ev, hr.eventually] with z hz hz' w hw
    have c : ContinuousAt (fun w : ℝ ↦ (z, w)) w := by fun_prop
    exact (ContinuousAt.comp (g := fun p : ℂ × ℝ ↦ shapeC M p.1 p.2) (f := fun w : ℝ ↦ (z, w))
      (x := w) (continuousAt_shapeC (hz w hw) hz' hw.1 hw.2) c).continuousWithinAt

theorem norm_ratioC_le {M r : ℂ} {C : ℝ} (h : ∀ w ∈ Icc (0 : ℝ) 1, ‖shapeC M r w‖ ≤ C) :
    ‖ratioC M r‖ ≤ C := by
  have k := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
    (f := shapeC M r) (C := C) (by simp) fun w hw ↦ h w ⟨hw.1.le, hw.2.le⟩
  simpa [ratioC] using k

/-! ### The ratio near zero -/

theorem coreRatio_of_mem {a : ℝ} (ha : 0 < a) {r : ℂ} (hr : r ∈ ellipse 0 a (9 / 4)) :
    CoreRatio a r := by
  have k := ellipse_axes (by norm_num; linarith) (ellipse_mem hr)
  have a2 : 0 < a ^ 2 := pow_pos ha 2
  have e : (r.re - a / 2) ^ 2 * 4225 + r.im ^ 2 * 9409 ≤ 9409 * 4225 / 20736 * a ^ 2 := by
    refine le_of_mul_le_mul_right ?_ a2
    norm_num at k
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have : |r.re - a / 2| ≤ 97 / 144 * a := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      linarith [sq_nonneg r.im]
    linarith [(abs_le.1 this).1]
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    linarith [sq_nonneg (r.re - a / 2)]
  · rw [ellipse, mem_ofPred_eq, ofReal_zero, sub_zero] at hr
    have t : ‖r‖ ≤ ‖r - a‖ + a := by
      have := norm_add_le (r - a) (a : ℂ)
      rwa [sub_add_cancel, norm_real, Real.norm_of_nonneg ha.le] at this
    norm_num at hr
    linarith

/-- **The bound for the ratio near zero.** -/
theorem coreBound (c : BoundData) (h : c.coreEllipse = 9 / 4) (hc : 2 * 10 ^ 16 ≤ c.coreConst) :
    CoreBound c := by
  intro x a ha ha₁ haM
  have hM := Real.exp_pos x
  rw [h]
  have root : ∀ r ∈ ellipse 0 a (9 / 4), RootRatio r := fun r hr ↦ by
    have k := coreRatio_of_mem ha hr
    exact ⟨by linarith [k.norm_le], by linarith [k.re_ge]⟩
  refine ⟨ratioC (Real.exp x : ℝ), diffContOnCl_interior (isClosed_ellipse _ _ _) fun r hr ↦
    differentiableAt_ratioC (fun w hw ↦ core_regular hM ha ha₁ haM (coreRatio_of_mem ha hr)
      hw.1 hw.2) (root r hr), fun r hr ↦ ratioC_ofReal ⟨hr.1, hr.2.trans_le ha₁⟩, fun r hr ↦
    norm_ratioC_le fun w hw ↦ (core_bound hM ha ha₁ haM (coreRatio_of_mem ha hr) hw.1 hw.2
      (isAreaRoot_shape r hw.1 hw.2)).trans ?_⟩
  rw [growth_exp, coreConst]
  gcongr

/-! ### The logarithm of the ratio -/

theorem exp_bound_ratio {t : ℝ} (ht : t ≤ (151 / 100) ^ 2 / 6) : Real.exp t ≤ 147 / 100 := by
  have h₁ : Real.exp ((151 / 100) ^ 2 / 6 / 32) ≤ (1 - (151 / 100) ^ 2 / 6 / 32)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos _) (by norm_num), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-((151 / 100 : ℝ) ^ 2 / 6 / 32))]
  calc Real.exp t ≤ Real.exp ((151 / 100) ^ 2 / 6) := Real.exp_le_exp.2 ht
    _ = Real.exp ((151 / 100) ^ 2 / 6 / 32) ^ 32 := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
    _ ≤ ((1 - (151 / 100) ^ 2 / 6 / 32)⁻¹) ^ 32 := by gcongr
    _ ≤ _ := by norm_num

/-- The points of the ellipse whose small semiaxis is `b`. -/
theorem long_mem {b B : ℝ} (hb : 0 < b) (hB : 0 < B) {u : ℂ}
    (hu : u ∈ ellipse 0 B (Real.exp (Real.arsinh (2 * b / B)))) :
    |u.im| ≤ b ∧ -u.re ≤ b ^ 2 / B := by
  have hc : (Real.exp (Real.arsinh (2 * b / B)) + (Real.exp (Real.arsinh (2 * b / B)))⁻¹) / 2 =
      √(1 + (2 * b / B) ^ 2) := by
    rw [← Real.exp_neg, ← Real.cosh_eq, Real.cosh_arsinh]
  have k := ellipse_mem hu
  rw [hc] at k
  have k' := ellipse_axes (by rw [sub_zero]; positivity) k
  have A2 : ((B - 0) / 2 * √(1 + (2 * b / B) ^ 2)) ^ 2 = B ^ 2 / 4 + b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [A2] at k'
  have e : B ^ 2 / 4 + b ^ 2 - ((B - 0) / 2) ^ 2 = b ^ 2 := by ring
  rw [e] at k'
  have b2 : 0 < b ^ 2 := pow_pos hb 2
  have A0 : 0 < B ^ 2 / 4 + b ^ 2 := by positivity
  constructor
  · refine abs_le_of_sq_le_sq ?_ hb.le
    refine le_of_mul_le_mul_right ?_ A0
    linarith [mul_nonneg (sq_nonneg (u.re - (0 + B) / 2)) b2.le]
  · have s : (u.re - (0 + B) / 2) ^ 2 ≤ B ^ 2 / 4 + b ^ 2 := by
      refine le_of_mul_le_mul_right ?_ b2
      linarith [mul_nonneg (sq_nonneg u.im) A0.le]
    have t : |u.re - (0 + B) / 2| ≤ B / 2 + b ^ 2 / B := by
      refine abs_le_of_sq_le_sq (s.trans ?_) (by positivity)
      have : (B / 2 + b ^ 2 / B) ^ 2 = B ^ 2 / 4 + b ^ 2 + (b ^ 2 / B) ^ 2 := by
        field_simp
        ring
      rw [this]
      linarith [sq_nonneg (b ^ 2 / B)]
    linarith [(abs_le.1 t).1]

theorem arg_exp_neg {u : ℂ} (hu : |u.im| ≤ turnBound) : |arg (cexp (-u))| ≤ turnBound := by
  have h := hu.trans_lt (turnBound_lt.trans (half_lt_self Real.pi_pos))
  have e : log (cexp (-u)) = -u := by
    refine log_exp ?_ ?_
    · rw [neg_im]; linarith [(abs_lt.1 h).2]
    · rw [neg_im]; linarith [(abs_lt.1 h).1]
  rw [← log_im, e, neg_im, abs_neg]
  exact hu

/-- **The bound in the logarithm of the ratio.** -/
theorem longBound (c : BoundData) (h₀ : 0 < c.longWidth) (h₁ : c.longWidth ≤ 151 / 100)
    (hc : 3 / 2 * 10 ^ 17 ≤ c.longConst) : LongBound c := by
  intro x B hx hB
  have hB₀ : 0 < B := by linarith
  have hM : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hM₀ := Real.exp_pos x
  have mem : ∀ u ∈ ellipse 0 B (Real.exp (Real.arsinh (2 * c.longWidth / B))),
      |arg (cexp (-u))| ≤ turnBound ∧ ‖cexp (-u)‖ ≤ ratioBound := fun u hu ↦ by
    obtain ⟨a, b⟩ := long_mem h₀ hB₀ hu
    refine ⟨arg_exp_neg (a.trans (by rwa [turnBound])), ?_⟩
    rw [norm_exp, neg_re, ratioBound]
    refine exp_bound_ratio (b.trans ?_)
    gcongr
  have root : ∀ u ∈ ellipse 0 B (Real.exp (Real.arsinh (2 * c.longWidth / B))),
      RootRatio (cexp (-u)) := fun u hu ↦ by
    obtain ⟨a, b⟩ := mem u hu
    rw [ratioBound] at b
    exact ⟨by linarith, by linarith [re_pos_of_arg (exp_ne_zero _) a]⟩
  refine ⟨fun u ↦ cexp (-u) * ratioC (Real.exp x : ℝ) (cexp (-u)),
    diffContOnCl_interior (isClosed_ellipse _ _ _) fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨a, b⟩ := mem u hu
    have d : DifferentiableAt ℂ (fun u : ℂ ↦ cexp (-u)) u := by fun_prop
    exact d.mul (DifferentiableAt.comp u (g := ratioC (Real.exp x : ℝ)) (differentiableAt_ratioC
      (fun w hw ↦ ratio_regular hM (exp_ne_zero _) a b hw.1 hw.2) (root u hu)) d)
  · have e : cexp (-(u : ℂ)) = (Real.exp (-u) : ℂ) := by push_cast; rfl
    simp only [e]
    rw [ratioC_ofReal ⟨Real.exp_pos _,
      (Real.exp_lt_exp.2 (by linarith [hu.1])).trans_eq Real.exp_zero⟩]
    push_cast
    rfl
  · obtain ⟨a, b⟩ := mem u hu
    have k := norm_ratioC_le fun w (hw : w ∈ Icc (0 : ℝ) 1) ↦
      ratio_bound hM (exp_ne_zero _) a b hw.1 hw.2 (isAreaRoot_shape (cexp (-u)) hw.1 hw.2)
    rw [growth_exp] at k
    rw [ratioBound] at b
    have n₀ : 0 < ‖cexp (-u)‖ := norm_pos_iff.2 (exp_ne_zero _)
    rw [norm_mul, Real.exp_neg]
    generalize ‖cexp (-u)‖ = n at *
    have main : n / (1 + (min 1 n * Real.exp x) ^ 2) ≤ 3 / 4 * (Real.exp x)⁻¹ := by
      rw [div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
        le_div_iff₀ hM₀]
      rcases le_total n 1 with hn | hn
      · rw [min_eq_right hn]
        linarith [sq_nonneg (n * Real.exp x - 1), sq_nonneg (n * Real.exp x)]
      · rw [min_eq_left hn, one_mul]
        have := mul_le_mul_of_nonneg_right b hM₀.le
        linarith [sq_nonneg (Real.exp x - 1), sq_nonneg (Real.exp x)]
    calc _ ≤ n * (ratioConst * logGrowth x ^ 2 / (1 + (min 1 n * Real.exp x) ^ 2)) := by gcongr
      _ = ratioConst * logGrowth x ^ 2 * (n / (1 + (min 1 n * Real.exp x) ^ 2)) := by ring
      _ ≤ ratioConst * logGrowth x ^ 2 * (3 / 4 * (Real.exp x)⁻¹) := by
          gcongr
          rw [ratioConst]
          positivity
      _ = ratioConst * (3 / 4) * logGrowth x ^ 2 * (Real.exp x)⁻¹ := by ring
      _ ≤ _ := by
          gcongr
          refine le_trans (le_of_eq ?_) hc
          rw [ratioConst]
          norm_num

end QED.FourLoop.SetFourA.Num.Bound
