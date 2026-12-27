/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceMean
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The averages for a large second square

In the variable `z = 1/√t` the lines `B/t` and `C/t` are polynomials which do not vanish on a disc.
The average of a product of powers is therefore an analytic function of `z`. Reflection of the
second momentum shows that it is even, so the averages are convergent power series in `1/t`, and
the remainder after any number of terms has the size of the first omitted power.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
variable {s t : ℝ}
namespace Large
variable {z : ℂ} {w : ℝ × ℝ × ℝ} {i j k : ℤ}

/-- The cosine of the angle between the two momenta. -/
def between (w : ℝ × ℝ × ℝ) : ℝ := cos w.1 * cos w.2.1 + sin w.1 * sin w.2.1 * cos w.2.2

/-- The first line. -/
def first (s : ℝ) (w : ℝ × ℝ × ℝ) : ℂ := s + 2 * Complex.I * ((√s * cos w.1 : ℝ) : ℂ)
/-- The second line over `t`. -/
def second (w : ℝ × ℝ × ℝ) (z : ℂ) : ℂ := 1 + 2 * Complex.I * (cos w.2.1 : ℂ) * z
/-- The linear coefficient of the common line over `t`. -/
def slope (s : ℝ) (w : ℝ × ℝ × ℝ) : ℂ :=
  2 * ((√s * between w : ℝ) : ℂ) + 2 * Complex.I * (cos w.2.1 : ℂ)
/-- The common line over `t`. -/
def common (s : ℝ) (w : ℝ × ℝ × ℝ) (z : ℂ) : ℂ := 1 + slope s w * z + first s w * z ^ 2

theorem between_abs (w : ℝ × ℝ × ℝ) : |between w| ≤ 1 := by
  have h := direction_le (π - w.1, w.2.1, π - w.2.2)
  simp only [cos_pi_sub, sin_pi_sub] at h
  exact abs_le.mpr ⟨direction_le w, by unfold between; linarith⟩

theorem first_ne (hs : 0 < s) (w : ℝ × ℝ × ℝ) : first s w ≠ 0 := lineA_ne hs 1 w

theorem norm_le_of {a b r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    ‖(a : ℂ) + b * Complex.I‖ ≤ r := by
  rw [Complex.norm_add_mul_I]
  exact sqrt_le_iff.mpr ⟨hr, h⟩

theorem first_le (hs : 0 < s) (w : ℝ × ℝ × ℝ) : ‖first s w‖ ≤ s + 2 := by
  have e : first s w = (s : ℂ) + ((2 * (√s * cos w.1) : ℝ) : ℂ) * Complex.I := by
    unfold first; push_cast; ring
  rw [e]
  refine norm_le_of (by linarith) ?_
  have h := sq_sqrt hs.le
  have hc := cos_sq_le_one w.1
  calc s ^ 2 + (2 * (√s * cos w.1)) ^ 2 = s ^ 2 + 4 * s * cos w.1 ^ 2 := by
        rw [mul_pow, mul_pow, h]; ring
    _ ≤ (s + 2) ^ 2 := by nlinarith

theorem slope_le (hs : 0 < s) (w : ℝ × ℝ × ℝ) : ‖slope s w‖ ≤ 2 * √(s + 1) := by
  have e : slope s w = ((2 * (√s * between w) : ℝ) : ℂ) +
      ((2 * cos w.2.1 : ℝ) : ℂ) * Complex.I := by
    unfold slope; push_cast; ring
  rw [e]
  refine norm_le_of (by positivity) ?_
  have h := sq_sqrt hs.le
  have hc := cos_sq_le_one w.2.1
  have hb : between w ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (between_abs w)
  rw [mul_pow, mul_pow, mul_pow, mul_pow, h, sq_sqrt (by linarith)]
  nlinarith

/-- The radius of the disc without zeros. -/
def radius (s : ℝ) : ℝ := √(1 / (7 * (s + 4)))

theorem radius_pos (hs : 0 < s) : 0 < radius s := sqrt_pos.mpr (by positivity)
theorem radius_sq (hs : 0 < s) : radius s ^ 2 = 1 / (7 * (s + 4)) := sq_sqrt (by positivity)

theorem disc_sq (hs : 0 < s) (hz : ‖z‖ ≤ radius s) : ‖z‖ ^ 2 * (7 * (s + 4)) ≤ 1 := by
  have h := pow_le_pow_left₀ (norm_nonneg z) hz 2
  rwa [radius_sq hs, le_div_iff₀ (by positivity)] at h

theorem one_add_ne {x : ℂ} (h : ‖x‖ < 1) : 1 + x ≠ 0 := fun e => by
  have : x = -1 := by linear_combination e
  rw [this, norm_neg, norm_one] at h
  exact lt_irrefl _ h

theorem second_ne (hs : 0 < s) (hz : ‖z‖ ≤ radius s) (w : ℝ × ℝ × ℝ) : second w z ≠ 0 := by
  refine one_add_ne ?_
  have h := disc_sq hs hz
  have hn := norm_nonneg z
  have h₁ : ‖z‖ < 1 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    nlinarith [sq_nonneg ‖z‖]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have := abs_cos_le_one w.2.1
  norm_num
  nlinarith [abs_nonneg (cos w.2.1)]

theorem common_ne (hs : 0 < s) (hz : ‖z‖ ≤ radius s) (w : ℝ × ℝ × ℝ) : common s w z ≠ 0 := by
  unfold common
  rw [add_assoc]
  refine one_add_ne ?_
  have h := disc_sq hs hz
  have hn := norm_nonneg z
  have h₁ : 2 * √(s + 1) * ‖z‖ ≤ 4 / 5 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, mul_pow, sq_sqrt (by linarith)]
    nlinarith [sq_nonneg ‖z‖]
  have h₂ : (s + 2) * ‖z‖ ^ 2 ≤ 1 / 7 := by nlinarith [sq_nonneg ‖z‖]
  calc ‖slope s w * z + first s w * z ^ 2‖ ≤ ‖slope s w‖ * ‖z‖ + ‖first s w‖ * ‖z‖ ^ 2 := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_pow]
    _ ≤ 2 * √(s + 1) * ‖z‖ + (s + 2) * ‖z‖ ^ 2 := by
        gcongr
        · exact slope_le hs w
        · exact first_le hs w
    _ < 1 := by linarith

/-! ### An analytic function of the inverse root -/

/-- The integrand in the variable `z = 1/√t`. -/
def row (s : ℝ) (i j k : ℤ) (z : ℂ) (w : ℝ × ℝ × ℝ) : ℂ :=
  (jacobian w : ℂ) * (first s w ^ (-i) * second w z ^ (-j) * common s w z ^ (-k))

/-- The derivative of the integrand. -/
def rowD (s : ℝ) (i j k : ℤ) (z : ℂ) (w : ℝ × ℝ × ℝ) : ℂ :=
  (jacobian w : ℂ) * (first s w ^ (-i) *
      (((-j : ℤ) : ℂ) * second w z ^ (-j - 1) * (2 * Complex.I * (cos w.2.1 : ℂ))) *
        common s w z ^ (-k) +
    first s w ^ (-i) * second w z ^ (-j) *
      (((-k : ℤ) : ℂ) * common s w z ^ (-k - 1) * (slope s w + first s w * (2 * z))))

/-- The average in the variable `z = 1/√t`, without the powers of `t`. -/
def series (s : ℝ) (i j k : ℤ) (z : ℂ) : ℂ :=
  ((2 / π ^ 2 : ℝ) : ℂ) * ∫ w in angles, row s i j k z w

theorem second_deriv (w : ℝ × ℝ × ℝ) (z : ℂ) :
    HasDerivAt (second w) (2 * Complex.I * (cos w.2.1 : ℂ)) z := by
  exact (((hasDerivAt_id z).const_mul (2 * Complex.I * (cos w.2.1 : ℂ))).const_add 1).congr_deriv
    (mul_one _)

theorem common_deriv (s : ℝ) (w : ℝ × ℝ × ℝ) (z : ℂ) :
    HasDerivAt (common s w) (slope s w + first s w * (2 * z)) z := by
  have h := (((hasDerivAt_id z).const_mul (slope s w)).const_add 1).add
    ((hasDerivAt_pow 2 z).const_mul (first s w))
  exact h.congr_deriv (by simp)

theorem row_deriv (hs : 0 < s) (hz : ‖z‖ ≤ radius s) (w : ℝ × ℝ × ℝ) :
    HasDerivAt (fun z => row s i j k z w) (rowD s i j k z w) z := by
  have h₁ := (hasDerivAt_zpow (-j) _ (.inl (second_ne hs hz w))).comp z (second_deriv w z)
  have h₂ := (hasDerivAt_zpow (-k) _ (.inl (common_ne hs hz w))).comp z (common_deriv s w z)
  exact ((h₁.const_mul (first s w ^ (-i))).mul h₂).const_mul (jacobian w : ℂ)

theorem first_cont (s : ℝ) : Continuous (first s) := by unfold first; fun_prop
theorem second_cont : Continuous fun q : ℂ × (ℝ × ℝ × ℝ) => second q.2 q.1 := by
  unfold second; fun_prop
theorem slope_cont (s : ℝ) : Continuous (slope s) := by unfold slope between; fun_prop
theorem common_cont (s : ℝ) : Continuous fun q : ℂ × (ℝ × ℝ × ℝ) => common s q.2 q.1 := by
  have := first_cont s
  have := slope_cont s
  unfold common; fun_prop

/-- The closed disc times the angles. -/
def tube (s : ℝ) : Set (ℂ × (ℝ × ℝ × ℝ)) := Metric.closedBall 0 (radius s) ×ˢ angles

theorem tube_compact (s : ℝ) : IsCompact (tube s) :=
  (isCompact_closedBall _ _).prod angles_compact

theorem power_on (hs : 0 < s) (n m : ℤ) : ContinuousOn (fun q : ℂ × (ℝ × ℝ × ℝ) =>
    second q.2 q.1 ^ n * common s q.2 q.1 ^ m) (tube s) := by
  refine (second_cont.continuousOn.zpow₀ n fun q hq => ?_).mul
    ((common_cont s).continuousOn.zpow₀ m fun q hq => ?_)
  · exact .inl (second_ne hs (by simpa using hq.1) q.2)
  · exact .inl (common_ne hs (by simpa using hq.1) q.2)

theorem front_cont (hs : 0 < s) (i : ℤ) : Continuous fun q : ℂ × (ℝ × ℝ × ℝ) =>
    (jacobian q.2 : ℂ) * first s q.2 ^ (-i) :=
  (Complex.continuous_ofReal.comp (jacobian_cont.comp continuous_snd)).mul
    (((first_cont s).comp continuous_snd).zpow₀ _ fun q => .inl (first_ne hs q.2))

theorem row_on (hs : 0 < s) : ContinuousOn (fun q : ℂ × (ℝ × ℝ × ℝ) => row s i j k q.1 q.2)
    (tube s) := by
  refine ((front_cont hs i).continuousOn.mul (power_on hs (-j) (-k))).congr fun q _ => ?_
  simp only [row, Pi.mul_apply]; ring

theorem rowD_on (hs : 0 < s) : ContinuousOn (fun q : ℂ × (ℝ × ℝ × ℝ) => rowD s i j k q.1 q.2)
    (tube s) := by
  have c₁ : Continuous fun q : ℂ × (ℝ × ℝ × ℝ) =>
      ((-j : ℤ) : ℂ) * (2 * Complex.I * (cos q.2.2.1 : ℂ)) := by fun_prop
  have c₂ : Continuous fun q : ℂ × (ℝ × ℝ × ℝ) =>
      ((-k : ℤ) : ℂ) * (slope s q.2 + first s q.2 * (2 * q.1)) := by
    have := first_cont s
    have := slope_cont s
    fun_prop
  refine ((front_cont hs i).continuousOn.mul
    ((c₁.continuousOn.mul (power_on hs (-j - 1) (-k))).add
      (c₂.continuousOn.mul (power_on hs (-j) (-k - 1))))).congr fun q _ => ?_
  simp only [rowD, Pi.mul_apply, Pi.add_apply]; ring

theorem slice {f : ℂ × (ℝ × ℝ × ℝ) → ℂ} (hf : ContinuousOn f (tube s)) (hz : ‖z‖ ≤ radius s) :
    ContinuousOn (fun w => f (z, w)) angles :=
  hf.comp (by fun_prop) fun _ hw => ⟨by simpa using hz, hw⟩

theorem angles_meas : MeasurableSet angles := angles_compact.isClosed.measurableSet

theorem series_diff (hs : 0 < s) (i j k : ℤ) :
    DifferentiableOn ℂ (series s i j k) (Metric.ball 0 (radius s)) := by
  obtain ⟨C, hC⟩ := (tube_compact s).exists_bound_of_continuousOn (rowD_on hs (i := i) (j := j)
    (k := k))
  intro z hz
  have hin (x : ℂ) (hx : x ∈ Metric.ball 0 (radius s)) : ‖x‖ ≤ radius s := by
    simpa using (Metric.mem_ball.mp hx).le
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict angles)
    (F := row s i j k) (F' := rowD s i j k) (bound := fun _ => C)
    (Metric.isOpen_ball.mem_nhds hz) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact (h.const_mul _).differentiableAt.differentiableWithinAt
  · filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
    exact (slice (row_on hs) (hin x hx)).aestronglyMeasurable angles_meas
  · exact (slice (row_on hs) (hin z hz)).integrableOn_compact angles_compact
  · exact (slice (rowD_on hs) (hin z hz)).aestronglyMeasurable angles_meas
  · filter_upwards [ae_restrict_mem angles_meas] with w hw x hx
    exact hC (x, w) ⟨Metric.ball_subset_closedBall hx, hw⟩
  · exact continuousOn_const.integrableOn_compact angles_compact
  · exact .of_forall fun w x hx => row_deriv hs (hin x hx) w

/-! ### Reflection -/

/-- Reflection of the second momentum. -/
def turn (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (w.1, π - w.2.1, π - w.2.2)

theorem turn_row (w : ℝ × ℝ × ℝ) : row s i j k z (turn w) = row s i j k (-z) w := by
  have e₁ : jacobian (turn w) = jacobian w := by simp [jacobian, turn, sin_pi_sub]
  have e₂ : first s (turn w) = first s w := rfl
  have e₃ : second (turn w) z = second w (-z) := by simp [second, turn, cos_pi_sub]
  have e₄ : slope s (turn w) = -slope s w := by
    simp only [slope, between, turn, cos_pi_sub, sin_pi_sub]
    push_cast
    ring
  have e₅ : common s (turn w) z = common s w (-z) := by
    simp only [common, e₂, e₄]; ring
  simp only [row, e₁, e₂, e₃, e₅]

theorem series_even (z : ℂ) : series s i j k (-z) = series s i j k z := by
  have hm : MeasurePreserving (fun x : ℝ => π - x) := Measure.measurePreserving_sub_left volume π
  have h : MeasurePreserving turn := (MeasurePreserving.id volume).prod (hm.prod hm)
  have he : MeasurableEmbedding turn := by
    have hv : Function.Involutive turn := fun w => by simp [turn]
    exact (MeasurableEquiv.ofInvolutive turn hv h.measurable).measurableEmbedding
  have hp : turn ⁻¹' angles = angles := by
    ext w
    simp only [angles, turn, mem_preimage, mem_prod, mem_Icc]
    constructor <;> rintro ⟨a, ⟨b, c⟩, d, e⟩ <;>
      exact ⟨a, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have := h.setIntegral_preimage_emb he (row s i j k z) angles
  rw [hp] at this
  simp only [turn_row] at this
  rw [series, series, this]

/-! ### The averages -/

theorem power_eq (ht : 0 < t) (w : ℝ × ℝ × ℝ) : power i j k (point s t w) =
    (t : ℂ) ^ (-(j + k)) * (first s w ^ (-i) * second w ((1 / √t : ℝ) : ℂ) ^ (-j) *
      common s w ((1 / √t : ℝ) : ℂ) ^ (-k)) := by
  have hq := sqrt_pos.mpr ht
  have hc : ((√t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have e : (t : ℂ) = ((√t : ℝ) : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, sq_sqrt ht.le]
  have e₁ : lineA (point s t w) = first s w := rfl
  have e₂ : lineB (point s t w) = t * second w ((1 / √t : ℝ) : ℂ) := by
    simp only [lineB, point, second, Fin.isValue, Matrix.cons_val]
    push_cast
    rw [e]
    field_simp
  have e₃ : lineC (point s t w) = t * common s w ((1 / √t : ℝ) : ℂ) := by
    simp only [lineC, point, common, slope, first, between, Fin.isValue, Matrix.cons_val]
    push_cast
    rw [e]
    field_simp
    ring
  rw [power, e₁, e₂, e₃, mul_zpow, mul_zpow, neg_add, zpow_add₀ ht']
  ring

theorem average_eq (ht : 0 < t) (i j k : ℤ) : average i j k s t =
    t ^ (-(j + k)) * (series s i j k ((1 / √t : ℝ) : ℂ)).re := by
  have h : mean (power i j k) s t =
      ((t ^ (-(j + k)) : ℝ) : ℂ) * series s i j k ((1 / √t : ℝ) : ℂ) := by
    have e (w : ℝ × ℝ × ℝ) : (jacobian w : ℂ) * power i j k (point s t w) =
        (t : ℂ) ^ (-(j + k)) * row s i j k ((1 / √t : ℝ) : ℂ) w := by
      rw [power_eq ht, row]; ring
    simp only [mean, e, integral_const_mul, series]
    push_cast
    ring
  rw [average, h, Complex.re_ofReal_mul]

theorem series_zero (s : ℝ) (i j k : ℤ) (z : ℂ) : series s i j k 0 = series s i 0 0 z := by
  simp [series, row, second, common]

/-- The averages without their powers of `t` are convergent power series in `1/t`. -/
theorem even_series (hs : 0 < s) (i j k : ℤ) : ∃ (a : ℕ → ℝ) (M : ℝ), 0 ≤ M ∧
    (∀ n, |a n| ≤ M * (9 * (s + 4)) ^ n) ∧ a 0 = average i 0 0 s 1 ∧
      ∀ t : ℝ, 8 * (s + 4) < t →
        HasSum (fun n => a n / t ^ n) (series s i j k ((1 / √t : ℝ) : ℂ)).re := by
  have h₄ : 0 < s + 4 := by linarith
  let R : NNReal := ⟨√(1 / (8 * (s + 4))), sqrt_nonneg _⟩
  let r : NNReal := ⟨√(1 / (9 * (s + 4))), sqrt_nonneg _⟩
  have hR : 0 < R := sqrt_pos.mpr (by positivity)
  have hr₂ : (r : ℝ) ^ 2 = 1 / (9 * (s + 4)) := sq_sqrt (by positivity)
  have hrR : r < R := sqrt_lt_sqrt (by positivity)
    (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hRs : (R : ℝ) < radius s := sqrt_lt_sqrt (by positivity)
    (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hp := ((series_diff hs i j k).mono (Metric.closedBall_subset_ball hRs)).hasFPowerSeriesOnBall
    hR
  set P := cauchyPowerSeries (series s i j k) 0 R
  have hP (y : ℂ) (hy : ‖y‖ < R) : HasSum (fun n => y ^ n * P.coeff n) (series s i j k y) := by
    have h := hp.hasSum (y := y) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_coe_iff (norm_nonneg y)).mpr hy)
    simpa only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] using h
  obtain ⟨M, hM, hb⟩ := P.norm_mul_pow_le_of_lt_radius
    ((ENNReal.coe_lt_coe.mpr hrR).trans_le hp.r_le)
  refine ⟨fun n => (P.coeff (2 * n)).re, M, hM.le, fun n => ?_, ?_, fun t ht => ?_⟩
  · have h := hb (2 * n)
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, pow_mul, hr₂, one_div, inv_pow,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
    exact (Complex.abs_re_le_norm _).trans h
  · have h := hP 0 (by simpa using hR)
    have h₀ : HasSum (fun n => (0 : ℂ) ^ n * P.coeff n) (P.coeff 0) := by
      simpa using hasSum_ite_eq 0 (P.coeff 0) |>.congr_fun fun n => by
        rcases n with _ | n <;> simp
    change (P.coeff 0).re = _
    rw [h₀.unique h, series_zero s i j k ((1 / √(1 : ℝ) : ℝ) : ℂ), average_eq one_pos]
    simp
  · have ht₀ : 0 < t := lt_trans (by positivity) ht
    set y : ℂ := ((1 / √t : ℝ) : ℂ) with hy
    have hyn : ‖y‖ < R := by
      rw [hy, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← sqrt_one,
        ← sqrt_div one_pos.le]
      exact sqrt_lt_sqrt (by positivity) (one_div_lt_one_div_of_lt (by positivity) ht)
    have hy₂ : y ^ 2 = (t : ℂ)⁻¹ := by
      rw [hy, ← Complex.ofReal_pow, div_pow, sq_sqrt ht₀.le, one_pow, one_div, Complex.ofReal_inv]
    have h₁ := hP y hyn
    have h₂ := hP (-y) (by rwa [norm_neg])
    rw [series_even] at h₂
    have h := (h₁.add h₂).mul_left (1 / 2)
    rw [← (mul_right_injective₀ (two_ne_zero (α := ℕ))).hasSum_iff] at h
    · have e : (1 / 2 : ℂ) * (series s i j k y + series s i j k y) = series s i j k y := by ring
      rw [e] at h
      refine (Complex.hasSum_re h).congr_fun fun n => ?_
      have e₂ : 1 / 2 * (y ^ (2 * n) * P.coeff (2 * n) + (-y) ^ (2 * n) * P.coeff (2 * n)) =
          (((t ^ n)⁻¹ : ℝ) : ℂ) * P.coeff (2 * n) := by
        rw [pow_mul, pow_mul, neg_sq, hy₂]
        push_cast
        rw [inv_pow]
        ring
      rw [Function.comp_apply, e₂, Complex.re_ofReal_mul, div_eq_inv_mul]
    · intro n hn
      have : Odd n := by
        rw [← Nat.not_even_iff_odd]
        exact fun he => hn (by obtain ⟨m, hm⟩ := he; exact ⟨m, by simp only; omega⟩)
      rw [this.neg_pow]
      ring

/-- A power series in `1/t` has remainders of the size of the first omitted power. -/
theorem tail {a : ℕ → ℝ} {f M q t : ℝ} (hM : 0 ≤ M) (hq : 0 < q) (hb : ∀ n, |a n| ≤ M * q ^ n)
    (ht : 16 / 9 * q ≤ t) (h : HasSum (fun n => a n / t ^ n) f) (N : ℕ) :
    |f - ∑ n ∈ Finset.range N, a n / t ^ n| ≤ 16 / 7 * M * q ^ N / t ^ N := by
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h₁ := (hasSum_nat_add_iff' N).mpr h
  have hx₀ : 0 ≤ q / t := by positivity
  have hx : q / t ≤ 9 / 16 := by rw [div_le_iff₀ ht₀]; linarith
  have h₂ := (hasSum_geometric_of_lt_one hx₀ (by linarith)).mul_left (M * (q / t) ^ N)
  have h₃ (n : ℕ) : ‖a (n + N) / t ^ (n + N)‖ ≤ M * (q / t) ^ N * (q / t) ^ n := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht₀ _), div_le_iff₀ (pow_pos ht₀ _)]
    refine (hb _).trans_eq ?_
    rw [pow_add, pow_add, div_pow, div_pow]
    field_simp
  have h₄ := tsum_of_norm_bounded h₂ h₃
  rw [h₁.tsum_eq, Real.norm_eq_abs] at h₄
  refine h₄.trans ?_
  have h₅ : (1 - q / t)⁻¹ ≤ 16 / 7 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc M * (q / t) ^ N * (1 - q / t)⁻¹ ≤ M * (q / t) ^ N * (16 / 7) := by gcongr
    _ = _ := by rw [div_pow]; ring
end Large

open Large

/-- **The averages at large `t`**: a convergent power series in `1/t`, which begins with the power
`j + k`. -/
theorem average_series (hs : 0 < s) (i : ℤ) {j k : ℤ} (hjk : 0 ≤ j + k) :
    ∃ (A : ℕ → ℝ) (M : ℝ), 0 ≤ M ∧ (∀ n, |A n| ≤ M * (9 * (s + 4)) ^ n) ∧
      (∀ n : ℕ, (n : ℤ) < j + k → A n = 0) ∧ A (j + k).toNat = average i 0 0 s 1 ∧
      ∀ t : ℝ, 8 * (s + 4) < t → HasSum (fun n => A n / t ^ n) (average i j k s t) := by
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hjk
  obtain ⟨a, M, hM, hb, h₀, ha⟩ := even_series hs i j k
  have hT : 1 ≤ 9 * (s + 4) := by linarith
  refine ⟨fun n => if n < q then 0 else a (n - q), M, hM, fun n => ?_, fun n hn => ?_, ?_,
    fun t ht => ?_⟩
  · by_cases h : n < q
    · simp only [h, ite_true, abs_zero]
      positivity
    · simp only [h, ite_false]
      exact (hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (Nat.sub_le n q)) hM)
  · have : n < q := by omega
    simp only [this, ite_true]
  · simp [hq, h₀]
  · have ht₀ : 0 < t := lt_trans (by linarith) ht
    rw [average_eq ht₀, hq, ← hasSum_nat_add_iff' q, Finset.sum_eq_zero, sub_zero]
    · refine ((ha t ht).mul_left (t ^ (-(q : ℤ)))).congr_fun fun n => ?_
      simp only [Nat.not_lt.mpr (Nat.le_add_left q n), ite_false, Nat.add_sub_cancel]
      rw [zpow_neg, zpow_natCast, pow_add]
      field_simp
    · intro n hn
      simp [Finset.mem_range.mp hn]

/-- `A` lists the coefficients of an asymptotic expansion in `1/t` to all orders, with remainders
uniform in `t ≥ T`. -/
def Expands (f : ℝ → ℝ) (T : ℝ) (A : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ C, ∀ t, T ≤ t → |f t - ∑ n ∈ Finset.range (N + 1), A n / t ^ n| ≤ C / t ^ (N + 1)

/-- **The expansion of the averages at large `t`**, to every order. -/
theorem average_expands (hs : 0 < s) (i : ℤ) {j k : ℤ} (hjk : 0 ≤ j + k) :
    ∃ A : ℕ → ℝ, Expands (average i j k s) (16 * (s + 4)) A ∧
      (∀ n : ℕ, (n : ℤ) < j + k → A n = 0) ∧ A (j + k).toNat = average i 0 0 s 1 := by
  obtain ⟨A, M, hM, hb, h₀, h₁, h⟩ := average_series hs i hjk
  refine ⟨A, fun N => ⟨16 / 7 * M * (9 * (s + 4)) ^ (N + 1), fun t ht => ?_⟩, h₀, h₁⟩
  exact tail hM (by linarith) hb (by linarith) (h t (by linarith)) (N + 1)

/-- The coefficients of an expansion are unique. -/
theorem Expands.unique {f : ℝ → ℝ} {T T' : ℝ} {A B : ℕ → ℝ} (hA : Expands f T A)
    (hB : Expands f T' B) : A = B := by
  funext N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    obtain ⟨C, hC⟩ := hA N
    obtain ⟨C', hC'⟩ := hB N
    have hl : Tendsto (fun t : ℝ => (C + C') / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      tendsto_id
    have hb : |A N - B N| ≤ 0 := by
      refine ge_of_tendsto hl ?_
      filter_upwards [eventually_ge_atTop T, eventually_ge_atTop T', eventually_gt_atTop 0]
        with t h₁ h₂ h₃
      have e : (A N - B N) / t ^ N = (f t - ∑ n ∈ Finset.range (N + 1), B n / t ^ n) -
          (f t - ∑ n ∈ Finset.range (N + 1), A n / t ^ n) := by
        have hs : ∑ n ∈ Finset.range N, A n / t ^ n = ∑ n ∈ Finset.range N, B n / t ^ n :=
          Finset.sum_congr rfl fun n hn => by rw [ih n (Finset.mem_range.mp hn)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hs]
        ring
      have h := (abs_sub _ _).trans (add_le_add (hC' t h₂) (hC t h₁))
      rw [← e, abs_div, abs_of_pos (pow_pos h₃ N), div_le_iff₀ (pow_pos h₃ N)] at h
      refine h.trans_eq ?_
      field_simp
      ring
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)
end
end QED.ChainPilot.Twin.Space
end
