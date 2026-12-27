/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The trapezoid rule on the line for a function holomorphic in a strip

Let `f` be holomorphic in the strip `|Im z| < a`, continuous in the closed strip, and bounded there
by `G (Re z)`, where `G` is integrable and decays like a power with exponent larger than `1`.

* `integral_shift`: the integral over the line is the integral over every parallel line in the
  strip.
* `fourier_bound`: the Fourier transform at `ξ` is at most `exp (-2 π a |ξ|) ∫ G`.
* `trapezoid_error`: `h ∑ f (k h)`, over all integers `k`, differs from the integral of `f` by at
  most `2 ∫ G / (exp (2 π a / h) - 1)`.
-/

@[expose] public section

open MeasureTheory Set Filter Complex Asymptotics Topology
open scoped Real FourierTransform
namespace QED.Quadrature.Strip
noncomputable section

/-- `f` is holomorphic in the strip `|Im z| < a`, continuous up to the boundary, and bounded in the
closed strip by an integrable function of the real part, which decays like `|x| ^ (-b)`, `b > 1`. -/
structure StripBound (f : ℂ → ℂ) (a : ℝ) (G : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ a
  cont : ContinuousOn f {z | |z.im| ≤ a}
  diff : DifferentiableOn ℂ f {z | |z.im| < a}
  bound : ∀ z : ℂ, |z.im| ≤ a → ‖f z‖ ≤ G z.re
  integrable : Integrable G
  decay : ∃ b : ℝ, 1 < b ∧ G =O[cocompact ℝ] fun x => |x| ^ (-b)

variable {f : ℂ → ℂ} {a : ℝ} {G : ℝ → ℝ}

theorem StripBound.point_mem (x : ℝ) {y : ℝ} (hy : |y| ≤ a) :
    (x + y * I : ℂ) ∈ {z : ℂ | |z.im| ≤ a} := by simpa using hy

theorem StripBound.bound_line (h : StripBound f a G) (x : ℝ) {y : ℝ} (hy : |y| ≤ a) :
    ‖f (x + y * I)‖ ≤ G x := by
  simpa using h.bound (x + y * I) (by simpa using hy)

theorem StripBound.nonneg_majorant (h : StripBound f a G) (x : ℝ) : 0 ≤ G x :=
  (norm_nonneg _).trans (h.bound_line x (y := 0) (by simpa using h.nonneg))

theorem StripBound.continuous_line (h : StripBound f a G) {y : ℝ} (hy : |y| ≤ a) :
    Continuous fun x : ℝ => f (x + y * I) :=
  h.cont.comp_continuous (by fun_prop) fun x => StripBound.point_mem x hy

theorem StripBound.integrable_line (h : StripBound f a G) {y : ℝ} (hy : |y| ≤ a) :
    Integrable fun x : ℝ => f (x + y * I) :=
  h.integrable.mono' (h.continuous_line hy).aestronglyMeasurable
    (Eventually.of_forall fun x => h.bound_line x hy)

theorem StripBound.tendsto_zero (h : StripBound f a G) : Tendsto G (cocompact ℝ) (𝓝 0) := by
  obtain ⟨b, hb, hO⟩ := h.decay
  refine hO.trans_tendsto ?_
  have := (tendsto_rpow_neg_atTop (by linarith : 0 < b)).comp
    (tendsto_norm_cocompact_atTop (E := ℝ))
  simpa [Function.comp_def] using this

/-- **The line of integration can be moved inside the strip.** -/
theorem integral_shift (h : StripBound f a G) {y : ℝ} (hy : |y| ≤ a) :
    ∫ x : ℝ, f (x + y * I) = ∫ x : ℝ, f x := by
  have h0 : |(0 : ℝ)| ≤ a := by simpa using h.nonneg
  have sub {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) y) : |t| ≤ a := by
    have := abs_sub_left_of_mem_uIcc ht
    simp only [sub_zero] at this
    exact this.trans hy
  have rect (R : ℝ) : (∫ x : ℝ in (-R)..R, f x) - (∫ x : ℝ in (-R)..R, f (x + y * I)) +
      I • (∫ t : ℝ in (0 : ℝ)..y, f (R + t * I)) -
      I • (∫ t : ℝ in (0 : ℝ)..y, f ((-R : ℝ) + t * I)) = 0 := by
    have := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f ⟨-R, 0⟩ ⟨R, y⟩
      (h.cont.mono fun z hz => sub hz.2) (h.diff.mono fun z hz => ?_)
    · simpa using this
    · have h1 : z.im ∈ Ioo (min 0 y) (max 0 y) := hz.2
      have h2 : |z.im| < |y| := by
        rcases le_total 0 y with h' | h'
        · rw [min_eq_left h', max_eq_right h'] at h1
          rw [abs_of_pos h1.1, abs_of_nonneg h']; exact h1.2
        · rw [min_eq_right h', max_eq_left h'] at h1
          rw [abs_of_neg h1.2, abs_of_nonpos h']; exact neg_lt_neg h1.1
      exact h2.trans_le hy
  have side {u : ℝ → ℝ} (hu : Tendsto u atTop (cocompact ℝ)) :
      Tendsto (fun R => I • ∫ t : ℝ in (0 : ℝ)..y, f ((u R : ℝ) + t * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun R => G (u R) * |y|) (fun R => ?_) ?_
    · rw [norm_smul, norm_I, one_mul]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
        (f := fun t : ℝ => f ((u R : ℝ) + t * I)) (C := G (u R))
        fun t ht => h.bound_line (u R) (sub (uIoc_subset_uIcc ht))
      simpa using this
    · simpa using (h.tendsto_zero.comp hu).mul_const |y|
  have t1 := intervalIntegral_tendsto_integral (h.integrable_line h0) tendsto_neg_atTop_atBot
    tendsto_id
  have t2 := intervalIntegral_tendsto_integral (h.integrable_line hy) tendsto_neg_atTop_atBot
    tendsto_id
  have s1 := side (u := id) (tendsto_id.mono_right atTop_le_cocompact)
  have s2 := side (u := fun R => -R) (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  have t := ((t1.sub t2).add s1).sub s2
  have e : (∫ x : ℝ, f (x + (0 : ℝ) * I)) - (∫ x : ℝ, f (x + y * I)) + 0 - 0 = 0 :=
    tendsto_nhds_unique t ((tendsto_const_nhds (x := (0 : ℂ))).congr fun R => by
      simpa using (rect R).symm)
  simp only [ofReal_zero, zero_mul, add_zero, sub_zero] at e
  exact (sub_eq_zero.mp e).symm

/-- The exponential factor of the Fourier transform keeps the hypotheses, up to a constant. -/
theorem StripBound.mul_exp (h : StripBound f a G) (ξ : ℝ) :
    StripBound (fun z => cexp (-2 * π * ξ * z * I) * f z) a
      fun x => Real.exp (2 * π * |ξ| * a) * G x where
  nonneg := h.nonneg
  cont := (by fun_prop : Continuous fun z : ℂ => cexp (-2 * π * ξ * z * I)).continuousOn.mul h.cont
  diff := (by fun_prop : Differentiable ℂ fun z : ℂ =>
    cexp (-2 * π * ξ * z * I)).differentiableOn.mul h.diff
  bound z hz := by
    rw [norm_mul, norm_exp]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (h.bound z hz) (norm_nonneg _) (Real.exp_pos _).le
    have e : (-2 * π * ξ * z * I : ℂ).re = 2 * π * (ξ * z.im) := by simp; ring
    rw [e, mul_assoc (2 * π)]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (by positivity)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  integrable := h.integrable.const_mul _
  decay := by
    obtain ⟨b, hb, hO⟩ := h.decay
    exact ⟨b, hb, hO.const_mul_left _⟩

/-- **The Fourier transform decays exponentially.** -/
theorem fourier_bound (h : StripBound f a G) (ξ : ℝ) :
    ‖𝓕 (fun x : ℝ => f x) ξ‖ ≤ Real.exp (-2 * π * a * |ξ|) * ∫ x, G x := by
  obtain ⟨y, hy, hξ⟩ : ∃ y : ℝ, |y| ≤ a ∧ ξ * y = -(a * |ξ|) := by
    rcases le_total 0 ξ with h' | h'
    · exact ⟨-a, by rw [abs_neg, abs_of_nonneg h.nonneg], by rw [abs_of_nonneg h']; ring⟩
    · exact ⟨a, by rw [abs_of_nonneg h.nonneg], by rw [abs_of_nonpos h']; ring⟩
  have e : 𝓕 (fun x : ℝ => f x) ξ = ∫ x : ℝ, cexp (-2 * π * ξ * x * I) * f x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    congr 2
    push_cast; ring
  rw [e, ← integral_shift (h.mul_exp ξ) hy, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h.integrable.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_exp]
  have e' : (-2 * π * ξ * (x + y * I) * I : ℂ).re = 2 * π * (ξ * y) := by simp; ring
  rw [e', hξ, show 2 * π * -(a * |ξ|) = -2 * π * a * |ξ| by ring]
  exact mul_le_mul_of_nonneg_left (h.bound_line x hy) (Real.exp_pos _).le

/-! ### The rule with step one -/

theorem StripBound.summable_int (h : StripBound f a G) : Summable fun n : ℤ => G n := by
  obtain ⟨b, hb, hO⟩ := h.decay
  exact summable_of_isBigO (Real.summable_abs_int_rpow hb)
    (hO.comp_tendsto Int.tendsto_coe_cofinite)

theorem hasSum_exp_abs {t : ℝ} (ht : 0 < t) : HasSum (fun n : ℤ => Real.exp (-t * |(n : ℝ)|))
    (1 + 2 / (Real.exp t - 1)) := by
  have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 := hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le h1
  have h3 := h2.mul_left (Real.exp (-t))
  have h4 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => Real.exp (-t * |(n : ℝ)|))
    (h2.congr_fun ?_) (h3.congr_fun ?_)
  · convert h4 using 1
    have h5 : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    have h6 : 1 - Real.exp (-t) ≠ 0 := (sub_pos.mpr h1).ne'
    have h7 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    field_simp
    linear_combination (-2 : ℝ) * h7
  · intro n
    rw [← Real.exp_nat_mul]
    congr 1
    simp; ring
  · intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = n + 1 := by
      push_cast
      rw [abs_neg]
      exact abs_of_nonneg (by positivity)
    rw [this]; ring

/-- The trapezoid rule with step one. -/
theorem trapezoid_one (h : StripBound f a G) (ha : 0 < a) :
    ‖(∑' n : ℤ, f (n : ℝ)) - ∫ x : ℝ, f x‖ ≤ 2 * (∫ x, G x) / (Real.exp (2 * π * a) - 1) := by
  obtain ⟨b, hb, hO⟩ := h.decay
  have h0 : |(0 : ℝ)| ≤ a := by simpa using h.nonneg
  have hc : Continuous fun x : ℝ => f x := by simpa using h.continuous_line h0
  have hf : (fun x : ℝ => f x) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-b) :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun x => by
      simpa [abs_of_nonneg (h.nonneg_majorant x)] using h.bound_line x h0)).trans hO
  have hs := hasSum_exp_abs (t := 2 * π * a) (by positivity)
  have hC : 0 ≤ ∫ x, G x := integral_nonneg h.nonneg_majorant
  have hF (n : ℤ) : ‖𝓕 (fun x : ℝ => f x) (n : ℝ)‖ ≤
      Real.exp (-(2 * π * a) * |(n : ℝ)|) * ∫ x, G x := by
    simpa [mul_assoc] using fourier_bound h n
  have hsum : Summable fun n : ℤ => 𝓕 (fun x : ℝ => f x) (n : ℝ) :=
    Summable.of_norm_bounded (hs.summable.mul_right _) hF
  have key := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc hb hf hsum 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at key
  have z : 𝓕 (fun x : ℝ => f x) ((0 : ℤ) : ℝ) = ∫ x : ℝ, f x := by
    rw [Real.fourier_real_eq_integral_exp_smul]; simp
  rw [key, hsum.tsum_eq_add_tsum_ite 0, z, add_sub_cancel_left]
  have hd := (hs.mul_right (∫ x, G x)).update 0 0
  have hd' : HasSum (fun n : ℤ => if n = 0 then 0 else
      Real.exp (-(2 * π * a) * |(n : ℝ)|) * ∫ x, G x)
      (2 * (∫ x, G x) / (Real.exp (2 * π * a) - 1)) := by
    convert hd using 1
    · funext n
      by_cases hn : n = 0 <;> simp [hn]
    · simp; ring
  refine tsum_of_norm_bounded hd' fun n => ?_
  split_ifs with hn
  · simp
  · exact hF n

/-! ### The rule with a step -/

theorem StripBound.scale (h : StripBound f a G) {s : ℝ} (hs : 0 < s) :
    StripBound (fun z => f (s * z)) (a / s) fun x => G (s * x) := by
  have im (z : ℂ) : |((s : ℂ) * z).im| = s * |z.im| := by
    rw [im_ofReal_mul, abs_mul, abs_of_pos hs]
  exact {
    nonneg := div_nonneg h.nonneg hs.le
    cont := h.cont.comp (by fun_prop) fun z hz => by
      rw [mem_ofPred_eq, im]; exact (le_div_iff₀' hs).mp hz
    diff := h.diff.comp (by fun_prop) fun z hz => by
      rw [mem_ofPred_eq, im]; exact (lt_div_iff₀' hs).mp hz
    bound := fun z hz => by
      simpa using h.bound (s * z) (by rw [im]; exact (le_div_iff₀' hs).mp hz)
    integrable := h.integrable.comp_mul_left' hs.ne'
    decay := by
      obtain ⟨b, hb, hO⟩ := h.decay
      refine ⟨b, hb, ?_⟩
      have h1 := hO.comp_tendsto (Homeomorph.mulLeft₀ s hs.ne').isClosedEmbedding.tendsto_cocompact
      refine h1.trans (IsBigO.of_bound (s ^ (-b)) (Eventually.of_forall fun x => ?_))
      simp [abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg x),
        abs_of_nonneg (Real.rpow_nonneg hs.le (-b))] }

/-- **The error of the trapezoid rule on the line.** -/
theorem trapezoid_error (h : StripBound f a G) (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    ‖s * (∑' n : ℤ, f ((s * n : ℝ) : ℂ)) - ∫ x : ℝ, f x‖ ≤
      2 * (∫ x, G x) / (Real.exp (2 * π * a / s) - 1) := by
  have key := trapezoid_one (h.scale hs) (div_pos ha hs)
  have e1 : ∫ x : ℝ, f (s * (x : ℂ)) = s⁻¹ * ∫ x : ℝ, f x := by
    have := Measure.integral_comp_mul_left (fun x : ℝ => f x) s
    rw [abs_of_pos (inv_pos.mpr hs)] at this
    simpa using this
  have e2 : ∫ x : ℝ, G (s * x) = s⁻¹ * ∫ x : ℝ, G x := by
    have := Measure.integral_comp_mul_left G s
    rwa [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at this
  rw [e1, e2] at key
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e3 : (s : ℂ) * (∑' n : ℤ, f ((s * n : ℝ) : ℂ)) - ∫ x : ℝ, f x =
      s * ((∑' n : ℤ, f (s * ((n : ℝ) : ℂ))) - (s : ℂ)⁻¹ * ∫ x : ℝ, f x) := by
    rw [mul_sub, mul_inv_cancel_left₀ hs']
    push_cast; rfl
  rw [e3, norm_mul, norm_real, Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left (by simpa using key) hs.le).trans (le_of_eq ?_)
  rw [mul_div_assoc (2 * π)]
  field_simp

end
end QED.Quadrature.Strip
end
