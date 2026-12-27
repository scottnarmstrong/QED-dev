/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyForm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth like the square root of `s`: sums and integrals

The condition `Rooted` on a function `U t s` says that `U` and `s ∂U/∂s` are at most `√s h t` with
an integrable function `h`.

* `Rooted.congr`, `Rooted.const_mul`, `Rooted.sum`: equal functions, multiples and finite sums.
* `Rooted.integral`: the integral over a part of the variables, with the integral of the bound.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace QED.FourLoop.QuenchedLoop.Copies

namespace Rooted

variable {T R : Type} [MeasurableSpace T] [MeasurableSpace R] {μ : Measure T} {ν : Measure R}

theorem congr {U V : T → ℝ → ℝ} {h : T → ℝ} (H : Rooted μ U h)
    (e : ∀ᵐ t ∂μ, ∀ s, 0 < s → V t s = U t s) : Rooted μ V h where
  meas s hs := (H.meas s hs).congr (e.mono fun _ ht => (ht s hs).symm)
  major := H.major
  bound := by
    filter_upwards [H.bound, e] with t ht he s hs
    have h1 : V t =ᶠ[𝓝 s] U t := eventually_of_mem (Ioi_mem_nhds hs) fun x hx => he x hx
    obtain ⟨a, b, c⟩ := ht s hs
    exact ⟨a.congr_of_eventuallyEq h1, by rwa [he s hs], by rwa [h1.deriv_eq]⟩

theorem const_mul {U : T → ℝ → ℝ} {h : T → ℝ} (H : Rooted μ U h) (c : ℝ) :
    Rooted μ (fun t s => c * U t s) fun t => |c| * h t where
  meas s hs := (H.meas s hs).const_mul c
  major := H.major.const_mul |c|
  bound := by
    filter_upwards [H.bound] with t ht s hs
    obtain ⟨h1, h2, h3⟩ := ht s hs
    refine ⟨h1.const_mul c, ?_, ?_⟩
    · rw [abs_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
    · rw [deriv_const_mul c h1, mul_left_comm, abs_mul, mul_left_comm (√s)]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg c)

theorem add {U V : T → ℝ → ℝ} {h k : T → ℝ} (H : Rooted μ U h) (H' : Rooted μ V k) :
    Rooted μ (fun t s => U t s + V t s) fun t => h t + k t where
  meas s hs := (H.meas s hs).add (H'.meas s hs)
  major := H.major.add H'.major
  bound := by
    filter_upwards [H.bound, H'.bound] with t ht ht' s hs
    obtain ⟨h1, h2, h3⟩ := ht s hs
    obtain ⟨k1, k2, k3⟩ := ht' s hs
    refine ⟨h1.add k1, ?_, ?_⟩
    · rw [mul_add]
      exact (abs_add_le _ _).trans (add_le_add h2 k2)
    · rw [deriv_fun_add h1 k1, mul_add, mul_add]
      exact (abs_add_le _ _).trans (add_le_add h3 k3)

theorem zero : Rooted μ (fun _ _ => 0) fun _ => 0 where
  meas _ _ := aestronglyMeasurable_const
  major := integrable_zero _ _ _
  bound := .of_forall fun _ s _ => ⟨differentiableAt_const _, by simp, by simp⟩

theorem sum {ι : Type*} (I : Finset ι) {U : ι → T → ℝ → ℝ} {h : ι → T → ℝ}
    (H : ∀ i ∈ I, Rooted μ (U i) (h i)) :
    Rooted μ (fun t s => ∑ i ∈ I, U i t s) fun t => ∑ i ∈ I, h i t := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (H i (Finset.mem_insert_self i I)).add
      (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

/-! ### Integrals over a part of the variables -/

/-- Measurability at all momenta from the rational ones. -/
theorem meas_all {u : R → ℝ → ℝ} (hq : ∀ q : ℚ, 0 < (q : ℝ) → AEStronglyMeasurable (u · q) ν)
    (hc : ∀ᵐ α ∂ν, ∀ s, 0 < s → ContinuousAt (u α) s) {s : ℝ} (hs : 0 < s) :
    AEStronglyMeasurable (u · s) ν := by
  have h (n : ℕ) : ∃ q : ℚ, s < q ∧ (q : ℝ) < s + 1 / ((n : ℝ) + 1) :=
    exists_rat_btwn (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  choose q h1 h2 using h
  have ht : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (h1 n).le) fun n => (h2 n).le
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => hq (q n) (hs.trans (h1 n)))
    (hc.mono fun α hα => (hα s hs).tendsto.comp ht)

/-- One function of `s` for each value of the second variable. -/
theorem integral_fibre {u : R → ℝ → ℝ} {k : R → ℝ}
    (hm : ∀ s, 0 < s → AEStronglyMeasurable (u · s) ν) (hk : Integrable k ν)
    (hu : ∀ᵐ α ∂ν, ∀ s, 0 < s → DifferentiableAt ℝ (u α) s ∧ |u α s| ≤ √s * k α ∧
      |s * deriv (u α) s| ≤ √s * k α) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (fun s => ∫ α, u α s ∂ν) s ∧ |∫ α, u α s ∂ν| ≤ √s * ∫ α, k α ∂ν ∧
      |s * deriv (fun s => ∫ α, u α s ∂ν) s| ≤ √s * ∫ α, k α ∂ν := by
  have hint {x : ℝ} (hx : 0 < x) : Integrable (u · x) ν :=
    (hk.const_mul √x).mono' (hm x hx) (hu.mono fun α hα => (hα x hx).2.1)
  have hdm : AEStronglyMeasurable (fun α => deriv (u α) s) ν := by
    have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) α => (1 / ((n : ℝ) + 1))⁻¹ * (u α (s + 1 / ((n : ℝ) + 1)) - u α s))
      (fun n => ((hm _ (add_pos hs (hpos n))).sub (hm s hs)).const_mul _) ?_
    filter_upwards [hu] with α hα
    have h := hasDerivAt_iff_tendsto_slope_zero.1 (hα s hs).1.hasDerivAt
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun n => (hpos n).ne'⟩
    exact h.comp ht
  have hU : Ioi (s / 2) ∈ 𝓝 s := Ioi_mem_nhds (half_lt_self hs)
  have hb : ∀ᵐ α ∂ν, ∀ x ∈ Ioi (s / 2), ‖deriv (u α) x‖ ≤ (√(s / 2))⁻¹ * k α := by
    refine hu.mono fun α hα x (hx : s / 2 < x) => ?_
    have hx0 : 0 < x := (half_pos hs).trans hx
    obtain ⟨-, h1, h2⟩ := hα x hx0
    have hr : 0 < √x := Real.sqrt_pos.2 hx0
    have hk0 : 0 ≤ k α := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h1) hr
    rw [abs_mul, abs_of_pos hx0] at h2
    have h3 : |deriv (u α) x| ≤ (√x)⁻¹ * k α := by
      have h4 : √x * (√x * |deriv (u α) x|) ≤ √x * k α := by
        rwa [← mul_assoc, Real.mul_self_sqrt hx0.le]
      rw [inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
      exact le_of_mul_le_mul_left h4 hr
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hk0)
    exact inv_anti₀ (Real.sqrt_pos.2 (half_pos hs)) (Real.sqrt_le_sqrt hx.le)
  obtain ⟨-, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x α => u α x) (F' := fun x α => deriv (u α) x) hU
    (eventually_of_mem hU fun x (hx : s / 2 < x) => hm x ((half_pos hs).trans hx)) (hint hs) hdm
    hb (hk.const_mul _)
    (hu.mono fun α hα x (hx : s / 2 < x) => (hα x ((half_pos hs).trans hx)).1.hasDerivAt)
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := fun α => u α s) (hk.const_mul _)
      (hu.mono fun α hα => (hα s hs).2.1)
  · rw [hd.deriv, ← integral_const_mul, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := fun α => s * deriv (u α) s) (hk.const_mul _)
      (hu.mono fun α hα => (hα s hs).2.2)

/-- **The integral over the second variable** of a function that grows like `√s`. -/
theorem integral [SFinite μ] [SFinite ν] {U : T × R → ℝ → ℝ} {h : T × R → ℝ}
    (H : Rooted (μ.prod ν) U h) :
    Rooted μ (fun a s => ∫ α, U (a, α) s ∂ν) fun a => ∫ α, h (a, α) ∂ν where
  meas s hs := (H.meas s hs).integral_prod_right'
  major := H.major.integral_prod_left
  bound := by
    have hq : ∀ᵐ a ∂μ, ∀ q : ℚ, 0 < (q : ℝ) → AEStronglyMeasurable (fun α => U (a, α) q) ν := by
      refine ae_all_iff.2 fun q => ?_
      by_cases hq : 0 < (q : ℝ)
      · filter_upwards [(H.meas q hq).prodMk_left] with a ha _ using ha
      · exact .of_forall fun a h => absurd h hq
    filter_upwards [Measure.ae_ae_of_ae_prod H.bound, H.major.prod_right_ae, hq] with a h1 h2 h3
    exact fun s hs => integral_fibre (u := fun α => U (a, α))
      (fun s hs => meas_all h3 (h1.mono fun α hα s hs => (hα s hs).1.continuousAt) hs) h2 h1 hs

end Rooted

end QED.FourLoop.QuenchedLoop.Copies
