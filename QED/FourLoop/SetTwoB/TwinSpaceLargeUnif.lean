/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceLarge
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The expansion at a large second square, uniformly in the first square

The coefficients of the expansion of the averages in powers of `1/t` are differentiable functions
of the first square `s`. Near a given positive `s` the coefficients and their derivatives have a
common geometric bound. The expansion may therefore be differentiated term by term in `s` and in
`t`, and all remainders are uniform for `s` in a neighbourhood.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
variable {s t : ℝ}
namespace Large
variable {i j k : ℤ}

/-! ### The derivative of the integrand in the first square -/

/-- The derivative of the first line in `s`. -/
def firstS (s : ℝ) (w : ℝ × ℝ × ℝ) : ℂ :=
  1 + 2 * Complex.I * ((1 / (2 * √s) * cos w.1 : ℝ) : ℂ)
/-- The derivative of the common line over `t` in `s`. -/
def commonS (s : ℝ) (w : ℝ × ℝ × ℝ) (z : ℂ) : ℂ :=
  2 * ((1 / (2 * √s) * between w : ℝ) : ℂ) * z + firstS s w * z ^ 2

/-- The derivative of the integrand in `s`. -/
def rowS (s : ℝ) (i j k : ℤ) (z : ℂ) (w : ℝ × ℝ × ℝ) : ℂ :=
  (jacobian w : ℂ) * (((-i : ℤ) : ℂ) * first s w ^ (-i - 1) * firstS s w *
      second w z ^ (-j) * common s w z ^ (-k) +
    first s w ^ (-i) * second w z ^ (-j) *
      (((-k : ℤ) : ℂ) * common s w z ^ (-k - 1) * commonS s w z))

theorem first_derivS (hs : 0 < s) (w : ℝ × ℝ × ℝ) :
    HasDerivAt (fun s => first s w) (firstS s w) s := by
  have h := ((hasDerivAt_sqrt hs.ne').mul_const (cos w.1)).ofReal_comp
  exact ((hasDerivAt_id s).ofReal_comp.add (h.const_mul (2 * Complex.I))).congr_deriv (by
    simp [firstS])

theorem common_derivS (hs : 0 < s) (w : ℝ × ℝ × ℝ) (z : ℂ) :
    HasDerivAt (fun s => common s w z) (commonS s w z) s := by
  have h := ((hasDerivAt_sqrt hs.ne').mul_const (between w)).ofReal_comp
  exact ((((h.const_mul 2).add_const (2 * Complex.I * (cos w.2.1 : ℂ))).mul_const z).const_add
    1).add ((first_derivS hs w).mul_const (z ^ 2))

theorem row_derivS (hs : 0 < s) {z : ℂ} (hz : ‖z‖ ≤ radius s) (w : ℝ × ℝ × ℝ) :
    HasDerivAt (fun s => row s i j k z w) (rowS s i j k z w) s := by
  have h₁ := (hasDerivAt_zpow (-i) _ (.inl (first_ne hs w))).comp s (first_derivS hs w)
  have h₂ := (hasDerivAt_zpow (-k) _ (.inl (common_ne hs hz w))).comp s (common_derivS hs w z)
  exact ((h₁.mul_const (second w z ^ (-j))).mul h₂).const_mul (jacobian w : ℂ)

/-! ### Joint continuity on a compact set -/

/-- The set of all squares in an interval, all points of a disc, and all angles. -/
def block (a b : ℝ) : Set (ℝ × ℂ × (ℝ × ℝ × ℝ)) :=
  Icc a b ×ˢ Metric.closedBall 0 (radius b) ×ˢ angles

theorem block_compact (a b : ℝ) : IsCompact (block a b) :=
  isCompact_Icc.prod ((isCompact_closedBall _ _).prod angles_compact)

theorem radius_anti (hs : 0 < s) {b : ℝ} (h : s ≤ b) : radius b ≤ radius s :=
  sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem radius_lt (hs : 0 < s) {b : ℝ} (h : s < b) : radius b < radius s :=
  sqrt_lt_sqrt (by have := hs.trans h; positivity)
    (one_div_lt_one_div_of_lt (by positivity) (by linarith))

theorem block_ne {a b : ℝ} (ha : 0 < a) {q : ℝ × ℂ × (ℝ × ℝ × ℝ)} (hq : q ∈ block a b) :
    0 < q.1 ∧ ‖q.2.1‖ ≤ radius q.1 := by
  have h := ha.trans_le hq.1.1
  exact ⟨h, (by simpa using hq.2.1 : ‖q.2.1‖ ≤ radius b).trans (radius_anti h hq.1.2)⟩

theorem lines_on {a b : ℝ} (ha : 0 < a) (l m n : ℤ) :
    ContinuousOn (fun q : ℝ × ℂ × (ℝ × ℝ × ℝ) =>
      first q.1 q.2.2 ^ l * second q.2.2 q.2.1 ^ m * common q.1 q.2.2 q.2.1 ^ n) (block a b) := by
  refine ((ContinuousOn.zpow₀ (Continuous.continuousOn ?_) l fun q hq => ?_).mul
    (ContinuousOn.zpow₀ (Continuous.continuousOn ?_) m fun q hq => ?_)).mul
    (ContinuousOn.zpow₀ (Continuous.continuousOn ?_) n fun q hq => ?_)
  · unfold first; fun_prop
  · exact .inl (first_ne (block_ne ha hq).1 _)
  · unfold second; fun_prop
  · exact .inl (second_ne (block_ne ha hq).1 (block_ne ha hq).2 _)
  · unfold common slope first between; fun_prop
  · exact .inl (common_ne (block_ne ha hq).1 (block_ne ha hq).2 _)

theorem jacobian_block (a b : ℝ) :
    ContinuousOn (fun q : ℝ × ℂ × (ℝ × ℝ × ℝ) => (jacobian q.2.2 : ℂ)) (block a b) :=
  (Complex.continuous_ofReal.comp (jacobian_cont.comp
    (continuous_snd.comp continuous_snd))).continuousOn

theorem row_block {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun q : ℝ × ℂ × (ℝ × ℝ × ℝ) => row q.1 i j k q.2.1 q.2.2) (block a b) :=
  (jacobian_block a b).mul (lines_on ha (-i) (-j) (-k))

theorem rowS_block {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun q : ℝ × ℂ × (ℝ × ℝ × ℝ) => rowS q.1 i j k q.2.1 q.2.2) (block a b) := by
  have hr : ContinuousOn (fun q : ℝ × ℂ × (ℝ × ℝ × ℝ) => 1 / (2 * √q.1)) (block a b) := by
    refine continuousOn_const.div (by fun_prop) fun q hq => ?_
    have := sqrt_pos.mpr (block_ne ha hq).1
    positivity
  have h₁ : ContinuousOn (fun q : ℝ × ℂ × (ℝ × ℝ × ℝ) => firstS q.1 q.2.2) (block a b) := by
    refine continuousOn_const.add (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (hr.mul (by fun_prop))))
  have h₂ : ContinuousOn (fun q : ℝ × ℂ × (ℝ × ℝ × ℝ) => commonS q.1 q.2.2 q.2.1)
      (block a b) := by
    refine ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (hr.mul (by unfold between; fun_prop)))).mul (by fun_prop)).add (h₁.mul (by fun_prop))
  refine ((jacobian_block a b).mul
    (((continuousOn_const (c := ((-i : ℤ) : ℂ))).mul (h₁.mul (lines_on ha (-i - 1) (-j) (-k)))).add
      ((continuousOn_const (c := ((-k : ℤ) : ℂ))).mul
        (h₂.mul (lines_on ha (-i) (-j) (-k - 1)))))).congr fun q _ => ?_
  simp only [rowS, Pi.mul_apply, Pi.add_apply]
  ring

/-! ### The average in the variable `z` -/

/-- The derivative of `series` in `s`. -/
def seriesS (s : ℝ) (i j k : ℤ) (z : ℂ) : ℂ :=
  ((2 / π ^ 2 : ℝ) : ℂ) * ∫ w in angles, rowS s i j k z w

theorem block_slice {a b : ℝ} {f : ℝ × ℂ × (ℝ × ℝ × ℝ) → ℂ} (hf : ContinuousOn f (block a b))
    (hs : s ∈ Icc a b) {z : ℂ} (hz : ‖z‖ ≤ radius b) :
    ContinuousOn (fun w => f (s, z, w)) angles :=
  hf.comp (by fun_prop) fun _ hw => ⟨hs, by simpa using hz, hw⟩

/-- An integral over the angles is continuous in `z`, and bounded in `s` and `z`. -/
theorem block_integral {a b : ℝ} {f : ℝ × ℂ × (ℝ × ℝ × ℝ) → ℂ}
    (hf : ContinuousOn f (block a b)) :
    (∀ s ∈ Icc a b, ContinuousOn (fun z => ∫ w in angles, f (s, z, w))
      (Metric.closedBall 0 (radius b))) ∧
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ z : ℂ, ‖z‖ ≤ radius b → ‖∫ w in angles, f (s, z, w)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (block_compact a b).exists_bound_of_continuousOn hf
  refine ⟨fun s hs => ?_, |C| * volume.real angles, by positivity, fun s hs z hz => ?_⟩
  · refine continuousOn_of_dominated (bound := fun _ => C) (fun z hz => ?_) (fun z hz => ?_)
      (continuousOn_const.integrableOn_compact angles_compact) ?_
    · exact (block_slice hf hs (by simpa using hz)).aestronglyMeasurable angles_meas
    · filter_upwards [ae_restrict_mem angles_meas] with w hw using hC _ ⟨hs, hz, hw⟩
    · filter_upwards [ae_restrict_mem angles_meas] with w hw
      exact hf.comp (by fun_prop) fun z hz => ⟨hs, hz, hw⟩
  · exact norm_setIntegral_le_of_norm_le_const angles_compact.measure_lt_top
      fun w hw => (hC _ ⟨hs, by simpa using hz, hw⟩).trans (le_abs_self C)

theorem series_derivS {a b : ℝ} (ha : 0 < a) (hs : s ∈ Ioo a b) {z : ℂ} (hz : ‖z‖ ≤ radius b) :
    HasDerivAt (fun s => series s i j k z) (seriesS s i j k z) s := by
  obtain ⟨C, hC⟩ := (block_compact a b).exists_bound_of_continuousOn
    (rowS_block ha (i := i) (j := j) (k := k))
  have hr := row_block ha (b := b) (i := i) (j := j) (k := k)
  refine HasDerivAt.const_mul _ (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict angles) (F := fun s w => row s i j k z w)
    (F' := fun s w => rowS s i j k z w) (bound := fun _ => C) (Ioo_mem_nhds hs.1 hs.2)
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact (block_slice hr (Ioo_subset_Icc_self hx) hz).aestronglyMeasurable angles_meas
  · exact (block_slice hr (Ioo_subset_Icc_self hs) hz).integrableOn_compact angles_compact
  · exact (block_slice (rowS_block ha) (Ioo_subset_Icc_self hs) hz).aestronglyMeasurable
      angles_meas
  · filter_upwards [ae_restrict_mem angles_meas] with w hw x hx
    exact hC (x, z, w) ⟨Ioo_subset_Icc_self hx, by simpa using hz, hw⟩
  · exact continuousOn_const.integrableOn_compact angles_compact
  · exact .of_forall fun w x hx => row_derivS (ha.trans hx.1)
      (hz.trans (radius_anti (ha.trans hx.1) hx.2.le)) w

/-! ### The coefficients -/

/-- A Taylor coefficient at zero, as an integral over the circle of radius `r`. -/
def circleCoef (r : ℝ) (n : ℕ) (f : ℂ → ℂ) : ℂ := (cauchyPowerSeries f 0 r).coeff n

/-- The coefficient of `1/t ^ n` in the average without its power of `t`. -/
def taylor (i j k : ℤ) (n : ℕ) (s : ℝ) : ℝ :=
  (circleCoef (radius s / 2) (2 * n) (series s i j k)).re

theorem coef_norm (r : ℝ) (n : ℕ) (f : ℂ → ℂ) {C : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ ≤ r → ‖f z‖ ≤ C) : ‖circleCoef r n f‖ ≤ C * (r⁻¹) ^ n := by
  have e : ‖circleCoef r n f‖ = ‖cauchyPowerSeries f 0 r n‖ :=
    FormalMultilinearSeries.norm_apply_eq_norm_coef.symm
  rw [e]
  refine (norm_cauchyPowerSeries_le f 0 r n).trans ?_
  rw [abs_of_pos hr]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := C)
    (f := fun θ => ‖f (circleMap 0 r θ)‖) fun θ _ => by
      rw [norm_norm]; exact h _ (by simp [abs_of_pos hr])
  rw [sub_zero, abs_of_pos two_pi_pos] at h₁
  calc (2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖f (circleMap 0 r θ)‖ ≤ (2 * π)⁻¹ * (C * (2 * π)) := by
        gcongr; exact (le_abs_self _).trans h₁
    _ = C := by field_simp

theorem coef_series (hs : 0 < s) {r : ℝ} (hr : 0 < r) (h : r < radius s) (i j k : ℤ) :
    HasFPowerSeriesOnBall (series s i j k) (cauchyPowerSeries (series s i j k) 0 r) 0
      (ENNReal.ofReal r) := by
  lift r to NNReal using hr.le
  rw [ENNReal.ofReal_coe_nnreal]
  exact ((series_diff hs i j k).mono (Metric.closedBall_subset_ball h)).hasFPowerSeriesOnBall
    (by exact_mod_cast hr)

/-- The coefficient does not depend on the radius. -/
theorem taylor_eq (hs : 0 < s) {r : ℝ} (hr : 0 < r) (h : r < radius s) (n : ℕ) :
    taylor i j k n s = (circleCoef r (2 * n) (series s i j k)).re := by
  have hp := radius_pos hs
  have e := (coef_series hs (half_pos hp) (half_lt_self hp) i j k).hasFPowerSeriesAt
    |>.eq_formalMultilinearSeries (coef_series hs hr h i j k).hasFPowerSeriesAt
  rw [taylor, circleCoef, e, circleCoef]

/-- The derivative of the coefficient in `s`. -/
theorem taylor_deriv {a b : ℝ} (ha : 0 < a) (hs : s ∈ Ioo a b) (n : ℕ) :
    HasDerivAt (taylor i j k n) (circleCoef (radius b) (2 * n) (seriesS s i j k)).re s := by
  have hb : 0 < radius b := radius_pos (ha.trans (hs.1.trans hs.2))
  obtain ⟨hc, -⟩ := block_integral (row_block ha (b := b) (i := i) (j := j) (k := k))
  obtain ⟨hc', C, hC, hb'⟩ := block_integral (rowS_block ha (b := b) (i := i) (j := j) (k := k))
  have hz (θ : ℝ) : ‖circleMap 0 (radius b) θ‖ ≤ radius b := by simp [abs_of_pos hb]
  have hm : Continuous fun θ : ℝ => circleMap 0 (radius b) θ := continuous_circleMap _ _
  have hz₀ (θ : ℝ) : circleMap 0 (radius b) θ ≠ 0 := circleMap_ne_center hb.ne'
  have cont {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.closedBall 0 (radius b))) :
      Continuous fun θ : ℝ => f (circleMap 0 (radius b) θ) :=
    hf.comp_continuous hm fun θ => by simpa using hz θ
  let g : ℝ → ℂ := fun θ => (2 * π * Complex.I : ℂ)⁻¹ * (deriv (circleMap 0 (radius b)) θ *
    ((circleMap 0 (radius b) θ)⁻¹ ^ (2 * n) * (circleMap 0 (radius b) θ)⁻¹))
  have hg : Continuous g := by
    have h₁ : Continuous fun θ : ℝ => (circleMap 0 (radius b) θ)⁻¹ := hm.inv₀ hz₀
    simp only [g, deriv_circleMap]
    fun_prop
  have e (f : ℂ → ℂ) : circleCoef (radius b) (2 * n) f =
      ∫ θ in 0..2 * π, g θ * f (circleMap 0 (radius b) θ) := by
    rw [circleCoef, FormalMultilinearSeries.coeff, show (1 : Fin (2 * n) → ℂ) = fun _ => 1 from rfl,
      cauchyPowerSeries_apply, circleIntegral, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [g, sub_zero, one_div, smul_eq_mul]
    ring
  clear_value g
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hg.continuousOn
  have key : HasDerivAt (fun s => circleCoef (radius b) (2 * n) (series s i j k))
      (circleCoef (radius b) (2 * n) (seriesS s i j k)) s := by
    simp only [e]
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s θ => g θ * series s i j k (circleMap 0 (radius b) θ))
      (F' := fun s θ => g θ * seriesS s i j k (circleMap 0 (radius b) θ))
      (bound := fun _ => D * (‖((2 / π ^ 2 : ℝ) : ℂ)‖ * C))
      (Ioo_mem_nhds hs.1 hs.2) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
      exact (hg.mul (cont (continuousOn_const.mul
        (hc x (Ioo_subset_Icc_self hx))))).aestronglyMeasurable
    · exact (hg.mul (cont (continuousOn_const.mul
        (hc s (Ioo_subset_Icc_self hs))))).intervalIntegrable _ _
    · exact (hg.mul (cont (continuousOn_const.mul
        (hc' s (Ioo_subset_Icc_self hs))))).aestronglyMeasurable
    · refine .of_forall fun θ hθ x hx => ?_
      rw [uIoc_of_le two_pi_pos.le] at hθ
      rw [norm_mul, seriesS, norm_mul]
      have h₁ := hD θ (Ioc_subset_Icc_self hθ)
      have h₂ := hb' x (Ioo_subset_Icc_self hx) _ (hz θ)
      exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)) (by positivity)
        ((norm_nonneg _).trans h₁)
    · exact intervalIntegrable_const
    · exact .of_forall fun θ _ x hx => (series_derivS ha hx (hz θ)).const_mul (g θ)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s key).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
  exact taylor_eq (ha.trans hx.1) hb (radius_lt (ha.trans hx.1) hx.2) n

/-- The average without its power of `t` as a series, on one range of `t` for all `s < b`. -/
theorem taylor_sum (hs : 0 < s) {b : ℝ} (hb : s < b) (ht : 7 * (b + 4) < t) :
    HasSum (fun n => taylor i j k n s / t ^ n) (series s i j k ((1 / √t : ℝ) : ℂ)).re := by
  have hb₀ := hs.trans hb
  have hr := radius_pos hb₀
  have ht₀ : 0 < t := lt_trans (by positivity) ht
  have hp := coef_series hs hr (radius_lt hs hb) i j k
  have hP (y : ℂ) (hy : ‖y‖ < radius b) :
      HasSum (fun n => y ^ n * circleCoef (radius b) n (series s i j k)) (series s i j k y) := by
    have h := hp.hasSum (y := y) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hy)
    simpa only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,
      circleCoef] using h
  set y : ℂ := ((1 / √t : ℝ) : ℂ) with hy
  have hyn : ‖y‖ < radius b := by
    rw [hy, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← sqrt_one,
      ← sqrt_div one_pos.le]
    exact sqrt_lt_sqrt (by positivity) (one_div_lt_one_div_of_lt (by positivity) ht)
  have hy₂ : y ^ 2 = (t : ℂ)⁻¹ := by
    rw [hy, ← Complex.ofReal_pow, div_pow, sq_sqrt ht₀.le, one_pow, one_div, Complex.ofReal_inv]
  have h₂ := hP (-y) (by rwa [norm_neg])
  rw [series_even] at h₂
  have h := ((hP y hyn).add h₂).mul_left (1 / 2)
  rw [← (mul_right_injective₀ (two_ne_zero (α := ℕ))).hasSum_iff] at h
  · have e : (1 / 2 : ℂ) * (series s i j k y + series s i j k y) = series s i j k y := by ring
    rw [e] at h
    refine (Complex.hasSum_re h).congr_fun fun n => ?_
    have e₂ (c : ℂ) : 1 / 2 * (y ^ (2 * n) * c + (-y) ^ (2 * n) * c) =
        (((t ^ n)⁻¹ : ℝ) : ℂ) * c := by
      rw [pow_mul, pow_mul, neg_sq, hy₂]
      push_cast
      rw [inv_pow]
      ring
    rw [Function.comp_apply, e₂, Complex.re_ofReal_mul, div_eq_inv_mul,
      taylor_eq hs hr (radius_lt hs hb)]
  · intro n hn
    have : Odd n := by
      rw [← Nat.not_even_iff_odd]
      exact fun he => hn (by obtain ⟨m, hm⟩ := he; exact ⟨m, by simp only; omega⟩)
    rw [this.neg_pow]
    ring

/-- One geometric bound for the coefficients and their derivatives. -/
theorem taylor_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ M, 0 ≤ M ∧ ∀ s ∈ Ioo a b, ∀ n,
    |taylor i j k n s| ≤ M * (7 * (b + 4)) ^ n ∧
      |deriv (taylor i j k n) s| ≤ M * (7 * (b + 4)) ^ n := by
  have hb₀ := ha.trans hab
  have hr := radius_pos hb₀
  obtain ⟨-, C, hC, h⟩ := block_integral (row_block ha (b := b) (i := i) (j := j) (k := k))
  obtain ⟨-, C', hC', h'⟩ := block_integral (rowS_block ha (b := b) (i := i) (j := j) (k := k))
  have e (n : ℕ) : (radius b)⁻¹ ^ (2 * n) = (7 * (b + 4)) ^ n := by
    rw [pow_mul, inv_pow, radius_sq hb₀, one_div, inv_inv]
  refine ⟨‖((2 / π ^ 2 : ℝ) : ℂ)‖ * max C C', by positivity, fun s hs n => ⟨?_, ?_⟩⟩
  · rw [taylor_eq (ha.trans hs.1) hr (radius_lt (ha.trans hs.1) hs.2), ← e]
    refine (Complex.abs_re_le_norm _).trans (coef_norm _ _ _ hr fun z hz => ?_)
    rw [series, norm_mul]
    gcongr
    exact (h s (Ioo_subset_Icc_self hs) z hz).trans (le_max_left _ _)
  · rw [(taylor_deriv ha hs n).deriv, ← e]
    refine (Complex.abs_re_le_norm _).trans (coef_norm _ _ _ hr fun z hz => ?_)
    rw [seriesS, norm_mul]
    gcongr
    exact (h' s (Ioo_subset_Icc_self hs) z hz).trans (le_max_right _ _)

/-! ### Expansions with uniform bounds -/

/-- The function `f s t` has the convergent expansion `∑ A n s / t ^ n` for `t > K`, where the
coefficients are differentiable for `s` in the open set `U`, and `M * K ^ n` bounds the coefficients
and their derivatives for all `s` in `U`. -/
structure Expansion (U : Set ℝ) (K M : ℝ) (f : ℝ → ℝ → ℝ) (A : ℕ → ℝ → ℝ) : Prop where
  isOpen : IsOpen U
  pos : ∀ s ∈ U, 0 < s
  one_le : 1 ≤ K
  nonneg : 0 ≤ M
  coef : ∀ s ∈ U, ∀ n, |A n s| ≤ M * K ^ n
  coefS : ∀ s ∈ U, ∀ n, |deriv (A n) s| ≤ M * K ^ n
  diff : ∀ s ∈ U, ∀ n, DifferentiableAt ℝ (A n) s
  sum : ∀ s ∈ U, ∀ t, K < t → HasSum (fun n => A n s / t ^ n) (f s t)

namespace Expansion
variable {U : Set ℝ} {K M : ℝ} {f : ℝ → ℝ → ℝ} {A : ℕ → ℝ → ℝ}

theorem term_le (hK : 0 < K) (ht : K < t) {a : ℝ} {n : ℕ} (h : |a| ≤ M * K ^ n) :
    ‖a / t ^ n‖ ≤ M * (K / t) ^ n := by
  have ht₀ := hK.trans ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht₀ n), div_pow, ← mul_div_assoc]
  gcongr

theorem geometric (hK : 0 < K) (ht : K < t) (M : ℝ) : Summable fun n : ℕ => M * (K / t) ^ n :=
  (summable_geometric_of_lt_one (div_nonneg hK.le (hK.trans ht).le)
    ((div_lt_one (hK.trans ht)).mpr ht)).mul_left M

/-- **The derivative in the first square**, term by term. -/
theorem derivS (h : Expansion U K M f A) (hs : s ∈ U) (ht : K < t) :
    HasDerivAt (fun s => f s t) (deriv (fun s => f s t) s) s ∧
      HasSum (fun n => deriv (A n) s / t ^ n) (deriv (fun s => f s t) s) := by
  have hK := zero_lt_one.trans_le h.one_le
  obtain ⟨ε, hε, hU⟩ := Metric.isOpen_iff.mp h.isOpen s hs
  have hu := geometric hK ht M
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball s ε).isPreconnected (g := fun n x => A n x / t ^ n)
    (g' := fun n x => deriv (A n) x / t ^ n)
    (fun n x hx => (h.diff x (hU hx) n).hasDerivAt.div_const _)
    (fun n x hx => term_le hK ht (h.coefS x (hU hx) n)) (Metric.mem_ball_self hε)
    (h.sum s hs t ht).summable (Metric.mem_ball_self hε)
  have hd' : HasDerivAt (fun s => f s t) (∑' n, deriv (A n) s / t ^ n) s := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen.mem_nhds hs] with x hx
    exact (h.sum x hx t ht).tsum_eq.symm
  rw [hd'.deriv]
  exact ⟨hd', (Summable.of_norm_bounded hu fun n => term_le hK ht (h.coefS s hs n)).hasSum⟩

theorem coefT (h : Expansion U K M f A) (hs : s ∈ U) (n : ℕ) :
    |-(n * A n s)| ≤ M * (2 * K) ^ n := by
  have hn : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  have hK := zero_le_one.trans h.one_le
  have := h.nonneg
  rw [abs_neg, abs_mul, abs_of_nonneg n.cast_nonneg, mul_pow]
  calc (n : ℝ) * |A n s| ≤ 2 ^ n * (M * K ^ n) := by
        have := h.coef s hs n
        gcongr
    _ = _ := by ring

/-- **The derivative in the second square**, term by term. -/
theorem derivT (h : Expansion U K M f A) (hs : s ∈ U) (ht : 2 * K < t) :
    HasDerivAt (f s) (deriv (f s) t) t ∧
      HasSum (fun n => -(n * A n s) / t ^ n) (t * deriv (f s) t) := by
  have hK := zero_lt_one.trans_le h.one_le
  have hK₂ : 0 < 2 * K := by positivity
  obtain ⟨T, hT, hTt⟩ := exists_between ht
  have hu := geometric hK₂ hT M
  have hle (x : ℝ) (hx : T < x) : 1 ≤ x := by linarith [h.one_le]
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    (g := fun n x => A n s / x ^ n) (g' := fun n x => -(n * A n s) / x ^ n / x)
    (fun n x hx => ?_) (fun n x hx => ?_) (mem_Ioi.mpr hTt)
    (h.sum s hs t (by linarith)).summable (mem_Ioi.mpr hTt)
  · have hsum : Summable fun n => -(n * A n s) / t ^ n :=
      Summable.of_norm_bounded (geometric hK₂ ht M) fun n => term_le hK₂ ht (h.coefT hs n)
    have hd' : HasDerivAt (f s) (∑' n, -(n * A n s) / t ^ n / t) t := by
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hTt] with x hx
      have hx' : T < x := hx
      exact (h.sum s hs x (by linarith)).tsum_eq.symm
    rw [hd'.deriv, tsum_div_const, mul_div_cancel₀ _ (hK₂.trans ht).ne']
    exact ⟨by rwa [tsum_div_const] at hd', hsum.hasSum⟩
  · have hx₀ : x ≠ 0 := (zero_lt_one.trans_le (hle x hx)).ne'
    refine ((hasDerivAt_const x (A n s)).div (hasDerivAt_pow n x)
      (pow_ne_zero n hx₀)).congr_deriv ?_
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  · have hx' : 1 ≤ x := hle x hx
    rw [norm_div, Real.norm_of_nonneg (zero_le_one.trans hx')]
    refine (div_le_self (norm_nonneg _) hx').trans ((term_le hK₂ (hT.trans hx)
      (h.coefT hs n)).trans ?_)
    have := h.nonneg
    have := hK₂.trans hT
    have hx'' : T ≤ x := le_of_lt hx
    gcongr

/-- **The remainders after `N` terms**, for the function and its two derivatives, with one constant
for all `s` in `U`. -/
theorem remainder (h : Expansion U K M f A) (N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ s ∈ U, ∀ t, 4 * K ≤ t →
    |f s t - ∑ n ∈ Finset.range N, A n s / t ^ n| ≤ C / t ^ N ∧
    |deriv (fun s => f s t) s - ∑ n ∈ Finset.range N, deriv (A n) s / t ^ n| ≤ C / t ^ N ∧
    |t * deriv (f s) t - ∑ n ∈ Finset.range N, -(n * A n s) / t ^ n| ≤ C / t ^ N := by
  have hK := zero_lt_one.trans_le h.one_le
  have hM := h.nonneg
  refine ⟨16 / 7 * M * (2 * K) ^ N, by positivity, fun s hs t ht => ?_⟩
  have ht₀ : 0 < t := by linarith
  have hc : 16 / 7 * M * K ^ N / t ^ N ≤ 16 / 7 * M * (2 * K) ^ N / t ^ N := by
    gcongr
    linarith
  exact ⟨(tail hM hK (h.coef s hs) (by linarith) (h.sum s hs t (by linarith)) N).trans hc,
    (tail hM hK (h.coefS s hs) (by linarith) (h.derivS hs (by linarith)).2 N).trans hc,
    tail hM (by positivity) (h.coefT hs) (by linarith) (h.derivT hs (by linarith)).2 N⟩

end Expansion

/-- The coefficient of `1/t ^ n` in the average with the powers `i`, `j`, `k`, as a function of
`s`. -/
def averageCoef (i j k : ℤ) (n : ℕ) (s : ℝ) : ℝ :=
  if n < (j + k).toNat then 0 else taylor i j k (n - (j + k).toNat) s

end Large

open Large

/-- **The averages at large `t`, uniformly in `s`.** Near every positive `s₀` the average has a
convergent expansion in `1/t`, with differentiable coefficients and one geometric bound for the
coefficients and their derivatives. -/
theorem average_expansion {s₀ : ℝ} (hs₀ : 0 < s₀) (i : ℤ) {j k : ℤ} (hjk : 0 ≤ j + k) :
    ∃ M, Expansion (Ioo (s₀ / 2) (2 * s₀)) (7 * (2 * s₀ + 4)) M (average i j k)
      (averageCoef i j k) := by
  have ha : 0 < s₀ / 2 := by positivity
  obtain ⟨M, hM, hb⟩ := taylor_bound ha (show s₀ / 2 < 2 * s₀ by linarith) (i := i) (j := j)
    (k := k)
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hjk
  have hqn : (j + k).toNat = q := by omega
  have hK : 1 ≤ 7 * (2 * s₀ + 4) := by linarith
  have up (n : ℕ) : M * (7 * (2 * s₀ + 4)) ^ (n - q) ≤ M * (7 * (2 * s₀ + 4)) ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (Nat.sub_le n q)) hM
  refine ⟨M, isOpen_Ioo, fun s hs => ha.trans hs.1, hK, hM, fun s hs n => ?_, fun s hs n => ?_,
    fun s hs n => ?_, fun s hs t ht => ?_⟩
  · unfold averageCoef
    split_ifs
    · rw [abs_zero]; positivity
    · exact hqn ▸ ((hb s hs _).1.trans (up n))
  · unfold averageCoef
    split_ifs
    · rw [deriv_const, abs_zero]; positivity
    · exact hqn ▸ ((hb s hs _).2.trans (up n))
  · unfold averageCoef
    split_ifs
    · exact differentiableAt_const _
    · exact (taylor_deriv ha hs _).differentiableAt
  · have ht₀ : 0 < t := lt_trans (by positivity) ht
    rw [average_eq ht₀, hq, ← hasSum_nat_add_iff' q, Finset.sum_eq_zero, sub_zero]
    · refine ((taylor_sum (i := i) (j := j) (k := k) (ha.trans hs.1) hs.2 ht).mul_left
        (t ^ (-(q : ℤ)))).congr_fun fun n => ?_
      simp only [averageCoef, hqn, Nat.not_lt.mpr (Nat.le_add_left q n), ite_false,
        Nat.add_sub_cancel]
      rw [zpow_neg, zpow_natCast, pow_add]
      field_simp
    · intro n hn
      simp [averageCoef, hqn, Finset.mem_range.mp hn]

/-- The coefficients below the power `j + k` vanish. -/
theorem averageCoef_low (i : ℤ) {j k : ℤ} {n : ℕ} (h : n < (j + k).toNat) :
    averageCoef i j k n = 0 := by
  funext s
  simp [averageCoef, h]

end
end QED.ChainPilot.Twin.Space
end
