/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group I(c), decimals: expansions in `1 / L` with logarithms

A function is small if it tends to zero at infinity after multiplication by any power of the
logarithm, and moderate if it is bounded by a constant times a power of the logarithm. Expansions
in `1 / L` with moderate coefficients and a small remainder can be multiplied and paired with a
polynomial in `L`.
-/

@[expose] public section

open Filter Topology Real

namespace QED.FourLoop.DressedLoop.Num
namespace Main

/-- `f` tends to zero at infinity after multiplication by any power of the logarithm. -/
def Small (f : ℝ → ℝ) : Prop := ∀ k : ℕ, Tendsto (fun L => f L * log L ^ k) atTop (𝓝 0)

/-- `f` is bounded at infinity by a constant times a power of the logarithm. -/
def Moderate (f : ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ L in atTop, |f L| ≤ C * log L ^ k

theorem log_large : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ log L := by
  filter_upwards [eventually_ge_atTop (exp 1)] with L hL
  have h := (exp_pos 1).trans_le hL
  exact ⟨h, (le_log_iff_exp_le h).2 hL⟩

variable {f g u v p₀ p₁ p₂ q₀ q₁ q₂ r b : ℝ → ℝ}

theorem Small.congr (hf : Small f) (h : ∀ L, 0 < L → f L = g L) : Small g := fun k =>
  (hf k).congr' (by filter_upwards [log_large] with L hL; rw [h L hL.1])

theorem Small.tendsto (hf : Small f) : Tendsto f atTop (𝓝 0) := by simpa using hf 0

theorem Small.add (hf : Small f) (hg : Small g) : Small fun L => f L + g L := fun k => by
  have h := (hf k).add (hg k)
  rw [add_zero] at h
  exact h.congr fun L => by ring

theorem Small.mul (hf : Small f) (hg : Moderate g) : Small fun L => f L * g L := fun k => by
  obtain ⟨m, C, hC, h⟩ := hg
  have h₁ := ((hf (k + m)).abs).const_mul C
  rw [abs_zero, mul_zero] at h₁
  refine squeeze_zero_norm' ?_ h₁
  filter_upwards [h, log_large] with L hL h₂
  have h₃ : 0 ≤ log L := by linarith [h₂.2]
  rw [norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h₃ k),
    abs_of_nonneg (pow_nonneg h₃ (k + m))]
  calc _ ≤ |f L| * (C * log L ^ m) * log L ^ k := by gcongr
    _ = _ := by ring

theorem Small.moderate (hf : Small f) : Moderate f := by
  refine ⟨0, 1, zero_le_one, ?_⟩
  filter_upwards [hf.tendsto.abs.eventually_le_const (by simp : |(0 : ℝ)| < 1)] with L hL
  simpa using hL

theorem Moderate.add (hf : Moderate f) (hg : Moderate g) : Moderate fun L => f L + g L := by
  obtain ⟨m, C, hC, h⟩ := hf
  obtain ⟨n, D, hD, h'⟩ := hg
  refine ⟨m + n, C + D, by positivity, ?_⟩
  filter_upwards [h, h', log_large] with L h₁ h₂ h₃
  have h₄ : log L ^ m ≤ log L ^ (m + n) := pow_le_pow_right₀ h₃.2 (by omega)
  have h₅ : log L ^ n ≤ log L ^ (m + n) := pow_le_pow_right₀ h₃.2 (by omega)
  calc _ ≤ |f L| + |g L| := abs_add_le _ _
    _ ≤ C * log L ^ (m + n) + D * log L ^ (m + n) :=
      add_le_add (h₁.trans (by gcongr)) (h₂.trans (by gcongr))
    _ = _ := by ring

theorem Moderate.mul (hf : Moderate f) (hg : Moderate g) : Moderate fun L => f L * g L := by
  obtain ⟨m, C, hC, h⟩ := hf
  obtain ⟨n, D, hD, h'⟩ := hg
  refine ⟨m + n, C * D, by positivity, ?_⟩
  filter_upwards [h, h', log_large] with L h₁ h₂ h₃
  have h₄ : 0 ≤ log L := by linarith [h₃.2]
  rw [abs_mul]
  calc _ ≤ C * log L ^ m * (D * log L ^ n) := by gcongr
    _ = _ := by ring

theorem moderate_const (c : ℝ) : Moderate fun _ => c :=
  ⟨0, |c|, abs_nonneg c, Eventually.of_forall fun _ => by simp⟩

theorem moderate_log : Moderate log := by
  refine ⟨1, 1, zero_le_one, ?_⟩
  filter_upwards [log_large] with L hL
  rw [abs_of_nonneg (by linarith [hL.2]), pow_one, one_mul]

/-- A polynomial of degree one in the logarithm is moderate. -/
theorem moderate_line (a c : ℝ) : Moderate fun L => a * log L + c :=
  ((moderate_const a).mul moderate_log).add (moderate_const c)

theorem Small.const (c : ℝ) (hf : Small f) : Small fun L => c * f L :=
  (hf.mul (moderate_const c)).congr fun L _ => by ring

theorem small_inv : Small fun L => 1 / L := fun k => by
  have h : Tendsto (fun x : ℝ => log x ^ k / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  exact h.congr fun L => by ring

theorem moderate_four : Moderate fun L => L / (L + 4) := by
  refine ⟨0, 1, zero_le_one, ?_⟩
  filter_upwards [log_large] with L hL
  have h := hL.1
  rw [abs_of_nonneg (by positivity), pow_zero, mul_one]
  exact (div_le_one (by linarith)).2 (by linarith)

theorem small_four : Small fun L => 1 / (L + 4) :=
  (small_inv.mul moderate_four).congr fun L hL => by field_simp

/-! ### Expansions -/

/-- `u = p₀ + p₁ / L + o(1 / L)`, up to powers of the logarithm. -/
structure One (u p₀ p₁ : ℝ → ℝ) : Prop where
  m₀ : Moderate p₀
  m₁ : Moderate p₁
  rest : Small fun L => (u L - p₀ L - p₁ L / L) * L

/-- `u = p₀ + p₁ / L + p₂ / L ^ 2 + o(1 / L ^ 2)`, up to powers of the logarithm. -/
structure Two (u p₀ p₁ p₂ : ℝ → ℝ) : Prop where
  m₀ : Moderate p₀
  m₁ : Moderate p₁
  m₂ : Moderate p₂
  rest : Small fun L => (u L - p₀ L - p₁ L / L - p₂ L / L ^ 2) * L ^ 2

theorem Two.one (h : Two u p₀ p₁ p₂) : One u p₀ p₁ :=
  ⟨h.m₀, h.m₁, ((small_inv.mul h.m₂).add (small_inv.mul h.rest.moderate)).congr fun L hL => by
    field_simp; ring⟩

theorem One.small (h : One u p₀ p₁) : Small fun L => u L - p₀ L :=
  ((small_inv.mul h.m₁).add (small_inv.mul h.rest.moderate)).congr fun L hL => by
    field_simp; ring

theorem One.congr (h : One u p₀ p₁) (e : ∀ L, 0 < L → u L = v L) : One v p₀ p₁ :=
  ⟨h.m₀, h.m₁, h.rest.congr fun L hL => by rw [e L hL]⟩

theorem Two.congr (h : Two u p₀ p₁ p₂) (e : ∀ L, 0 < L → u L = v L) : Two v p₀ p₁ p₂ :=
  ⟨h.m₀, h.m₁, h.m₂, h.rest.congr fun L hL => by rw [e L hL]⟩

theorem One.moderate (h : One u p₀ p₁) : Moderate u := by
  obtain ⟨k, C, hC, h'⟩ := h.small.moderate.add h.m₀
  exact ⟨k, C, hC, h'.mono fun L hL => by simpa using hL⟩

theorem One.mul (h : One u p₀ p₁) (h' : One v q₀ q₁) : One (fun L => u L * v L)
    (fun L => p₀ L * q₀ L) (fun L => p₀ L * q₁ L + p₁ L * q₀ L) := by
  refine ⟨h.m₀.mul h'.m₀, (h.m₀.mul h'.m₁).add (h.m₁.mul h'.m₀), ?_⟩
  refine (((h.rest.mul h'.moderate).add (h'.rest.mul h.m₀)).add
    ((h'.small.mul h.m₁))).congr fun L hL => ?_
  field_simp
  ring

theorem Two.mul (h : Two u p₀ p₁ p₂) (h' : Two v q₀ q₁ q₂) : Two (fun L => u L * v L)
    (fun L => p₀ L * q₀ L) (fun L => p₀ L * q₁ L + p₁ L * q₀ L)
    (fun L => p₀ L * q₂ L + p₁ L * q₁ L + p₂ L * q₀ L) := by
  refine ⟨h.m₀.mul h'.m₀, (h.m₀.mul h'.m₁).add (h.m₁.mul h'.m₀),
    ((h.m₀.mul h'.m₂).add (h.m₁.mul h'.m₁)).add (h.m₂.mul h'.m₀), ?_⟩
  refine ((((h.rest.mul h'.one.moderate).add (h'.rest.mul h.m₀)).add
    ((h'.one.rest.mul h.m₁))).add (h'.one.small.mul h.m₂)).congr fun L hL => ?_
  field_simp
  ring

/-- A function with an expansion to first order times a polynomial of degree one. -/
theorem One.poly (h : One u p₀ p₁) (c₁ c₀ : ℝ) (hr : Small r)
    (hb : ∀ L, 0 < L → b L = c₁ * L + c₀ + r L) :
    Small fun L => u L * b L - (c₁ * (L * p₀ L + p₁ L) + c₀ * p₀ L) := by
  refine (((h.rest.const c₁).add (h.small.const c₀)).add (hr.mul h.moderate)).congr
    fun L hL => ?_
  rw [hb L hL]
  field_simp
  ring

/-- A function with an expansion to second order times a polynomial of degree two. -/
theorem Two.poly (h : Two u p₀ p₁ p₂) (c₂ c₁ c₀ : ℝ) (hr : Small r)
    (hb : ∀ L, 0 < L → b L = c₂ * L ^ 2 + c₁ * L + c₀ + r L) :
    Small fun L => u L * b L -
      (c₂ * (L ^ 2 * p₀ L + L * p₁ L + p₂ L) + c₁ * (L * p₀ L + p₁ L) + c₀ * p₀ L) := by
  refine ((((h.rest.const c₂).add (h.one.rest.const c₁)).add (h.one.small.const c₀)).add
    (hr.mul h.one.moderate)).congr fun L hL => ?_
  rw [hb L hL]
  field_simp
  ring

/-- The remainder of the coefficients: a combination of `1 / L`, `1 / L ^ 2`, `1 / L ^ 3`,
`1 / (L + 4)` and `1 / (L (L + 4))`. -/
theorem small_tail (a₁ a₂ a₃ a₄ a₅ : ℝ) : Small fun L =>
    a₁ * (1 / L) + a₂ * (1 / L * (1 / L)) + a₃ * (1 / L * (1 / L) * (1 / L)) +
      a₄ * (1 / (L + 4)) + a₅ * (1 / (L + 4) * (1 / L)) :=
  ((((small_inv.const a₁).add ((small_inv.mul small_inv.moderate).const a₂)).add
    (((small_inv.mul small_inv.moderate).mul small_inv.moderate).const a₃)).add
    (small_four.const a₄)).add ((small_four.mul small_inv.moderate).const a₅)

end Main
end QED.FourLoop.DressedLoop.Num
end
