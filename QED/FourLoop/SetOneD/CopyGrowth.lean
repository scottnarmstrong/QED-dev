/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyIntegral
public import QED.FourLoop.SetOneD.CopyNone

/-!
# Growth like the square root of the external momentum

`Growth U`: the function `U` and its logarithmic derivative are at most `C √s` for `s > 0`. The
integral of a family with the bounds `Rooted` has this growth (`Rooted.growth`), and so have the
three functions `parts` of the polarization (`parts_growth`), which gives `PowerBound` with the
exponent `1 / 2` (`powerBound`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.FourLoop.Nested (quadrant PowerBound)

namespace QED.FourLoop.QuenchedLoop.Copies

noncomputable section

/-- The function and its logarithmic derivative are at most `C √s`. -/
def Growth (U : ℝ → ℝ) : Prop :=
  ∃ C, ∀ s, 0 < s → DifferentiableAt ℝ U s ∧ |U s| ≤ C * √s ∧ |s * deriv U s| ≤ C * √s

theorem Growth.congr {U V : ℝ → ℝ} (h : Growth U) (e : ∀ s, 0 < s → V s = U s) : Growth V := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC s hs
  have he : V =ᶠ[𝓝 s] U := by
    filter_upwards [Ioi_mem_nhds hs] with w hw using e w hw
  exact ⟨he.differentiableAt_iff.mpr h1, by rwa [e s hs], by rwa [he.deriv_eq]⟩

theorem Growth.add {U V : ℝ → ℝ} (h : Growth U) (h' : Growth V) :
    Growth fun s => U s + V s := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun s hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC s hs
  obtain ⟨k1, k2, k3⟩ := hC' s hs
  refine ⟨h1.add k1, ?_, ?_⟩
  · linarith [abs_add_le (U s) (V s)]
  · rw [deriv_fun_add h1 k1, mul_add]
    linarith [abs_add_le (s * deriv U s) (s * deriv V s)]

theorem Growth.const_mul {U : ℝ → ℝ} (h : Growth U) (c : ℝ) : Growth fun s => c * U s := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|c| * C, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC s hs
  refine ⟨h1.const_mul c, ?_, ?_⟩
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  · rw [deriv_const_mul c h1, mul_left_comm, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg c)

/-! ### Integrals of families -/

section Family

variable {T : Type} [MeasurableSpace T] {μ : Measure T} {U : T → ℝ → ℝ} {h : T → ℝ} {s : ℝ}

theorem Rooted.nonneg (H : Rooted μ U h) : ∀ᵐ t ∂μ, 0 ≤ h t := by
  filter_upwards [H.bound] with t ht
  have := (abs_nonneg _).trans (ht 1 one_pos).2.1
  rwa [Real.sqrt_one, one_mul] at this

/-- The derivative in `s` is measurable in the parameter. -/
theorem Rooted.deriv_meas (H : Rooted μ U h) (hs : 0 < s) :
    AEStronglyMeasurable (fun t => deriv (U t) s) μ := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have e0 (n : ℕ) : 0 < e n := Nat.one_div_pos_of_nat
  have hl : Tendsto e atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (e0 n).ne'⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n t => (e n)⁻¹ * (U t (s + e n) - U t s)) (fun n => ?_) ?_
  · exact ((H.meas _ (add_pos hs (e0 n))).sub (H.meas s hs)).const_mul (e n)⁻¹
  · filter_upwards [H.bound] with t ht
    have h1 : HasDerivAt (U t) (deriv (U t) s) s := (ht s hs).1.hasDerivAt
    have h2 := (hasDerivAt_iff_tendsto_slope_zero.mp h1).comp hl
    simpa only [smul_eq_mul, Function.comp_def] using h2

/-- **The integral of a family that grows like `√s` grows like `√s`.** -/
theorem Rooted.growth (H : Rooted μ U h) : Growth fun s => ∫ t, U t s ∂μ := by
  refine ⟨∫ t, h t ∂μ, fun s hs => ?_⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Ioi (s / 2))
    (F := fun w t => U t w) (F' := fun w t => deriv (U t) w) (x₀ := s)
    (bound := fun t => (√(s / 2))⁻¹ * h t) (Ioi_mem_nhds (by linarith))
    (by filter_upwards [Ioi_mem_nhds hs] with w hw using H.meas w hw)
    (H.integrable hs) (H.deriv_meas hs) (by
      filter_upwards [H.bound, H.nonneg] with t ht h0 w hw
      have hw0 : 0 < w := lt_trans (half_pos hs) hw
      have h1 := (ht w hw0).2.2
      have h2 : 0 < √w := Real.sqrt_pos.mpr hw0
      have h3 : √(s / 2) ≤ √w := Real.sqrt_le_sqrt (le_of_lt hw)
      have h4 : 0 < √(s / 2) := Real.sqrt_pos.mpr (half_pos hs)
      rw [abs_mul, abs_of_pos hw0] at h1
      have h5 : √w * (√w * |deriv (U t) w|) ≤ √w * h t := by
        rw [← mul_assoc, Real.mul_self_sqrt hw0.le]
        exact h1
      have h6 : √w * |deriv (U t) w| ≤ h t := le_of_mul_le_mul_left h5 h2
      rw [Real.norm_eq_abs, inv_mul_eq_div, le_div_iff₀ h4, mul_comm]
      exact (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans h6)
    (H.major.const_mul _)
    (by filter_upwards [H.bound] with t ht w hw
          using (ht w (lt_trans (half_pos hs) hw)).1.hasDerivAt)
  have hb : Integrable (fun t => √s * h t) μ := H.major.const_mul _
  refine ⟨key.2.differentiableAt, ?_, ?_⟩
  · rw [mul_comm, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := fun t => U t s) hb
      (H.bound.mono fun t ht => (ht s hs).2.1)
  · rw [key.2.deriv, mul_comm _ √s, ← integral_const_mul, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := fun t => s * deriv (U t) s) hb
      (H.bound.mono fun t ht => (ht s hs).2.2)

end Family

/-! ### The three functions of the polarization -/

variable {φ : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {g : ℝ → ℝ}

theorem parts_growth (h : Remainders φ G g) (i : Fin 3) :
    Growth (parts φ i) := by
  have n1 : Growth (nonePart 1) := noneStatement 1 (Or.inl rfl)
  have n2 : Growth (nonePart 2) := noneStatement 2 (Or.inr rfl)
  have r1 := h.one.growth
  have r2 := h.two.growth
  fin_cases i
  · refine (((r2.add (r1.const_mul (-∫ a in Ioi (0 : ℝ), restShift a))).add
      (n2.const_mul ((∫ a in Ioi (0 : ℝ), restShift a) ^ 2))).add
        (n1.const_mul (∫ t in quadrant, restShiftTwo φ t))).congr fun s hs => ?_
    refine (copy_value h one_pos hs).2.trans ?_
    rw [Real.log_one]
    ring
  · exact ((r1.const_mul _).add (n2.const_mul _)).add (n1.const_mul _)
  · exact (n2.const_mul _).add (n1.const_mul _)

/-- **The bound for unit mass**, with the exponent `1 / 2`. -/
theorem powerBound (h : Remainders φ G g) : PowerBound (parts φ) := by
  choose C hC using parts_growth h
  have h0 (i : Fin 3) : 0 ≤ C i := by
    have := (abs_nonneg _).trans (hC i 1 one_pos).2.1
    rwa [Real.sqrt_one, mul_one] at this
  have hle (i : Fin 3) : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  refine ⟨∑ j, C j, 1 / 2, fun i => deriv (parts φ i), by norm_num, by norm_num, fun i t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC i t ht
  rw [← Real.sqrt_eq_rpow]
  have h4 := mul_le_mul_of_nonneg_right (hle i) (Real.sqrt_nonneg t)
  exact ⟨h1.hasDerivAt, h2.trans h4, h3.trans h4⟩

end

end QED.FourLoop.QuenchedLoop.Copies
end
