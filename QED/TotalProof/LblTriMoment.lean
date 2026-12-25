/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTriBasic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp

/-!
# Moments of `1 / D` and `x y z / D²` on the triangle, and their recursions

For `D = triD s₁ s₂ s₃` let `triJ i j = ∫ xⁱ yʲ / D` and `triK i j = ∫ x y z xⁱ yʲ / D²` over the
open triangle. Integration by parts gives linear relations between them, with coefficients linear
in `s₁, s₂, s₃`; they reduce every moment to `triJ 0 0`, the logarithms of `s₁, s₂, s₃` and `1`.

* `integral_tri_dx_log`, `integral_tri_dy_log`: `∫ (∂g ln D + g ∂D / D)` as edge integrals;
* `integral_tri_dx_div`, `integral_tri_dy_div`: `∫ ∂(x y z q / D) = 0`;
* `triJ_curl`, `triJ_curl_x`, `triJ_curl_y`, `triJ_euler`: the relations for `triJ`;
* `triK_dx`, `triK_dy`, `triK_euler`: the relations for `triK`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Nat

namespace QED.TotalProof.Lbl

/-! ### Beta integrals -/

theorem integral_pow_mul_one_sub_pow (i j : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ i * (1 - t) ^ j = (i ! * j ! : ℝ) / (i + j + 1)! := by
  induction j generalizing i with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, Nat.factorial_zero, Nat.cast_one,
      add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    rw [zero_pow (by omega)]
    have := Nat.factorial_ne_zero i
    field_simp
    ring
  | succ j ih =>
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ (i + 1) * (1 - t) ^ (j + 1))
        ((i + 1) * (t ^ i * (1 - t) ^ (j + 1)) - (j + 1) * (t ^ (i + 1) * (1 - t) ^ j)) t := by
      intro t
      have h1 := hasDerivAt_pow (i + 1) t
      have h2 := ((hasDerivAt_id t).const_sub 1).fun_pow (j + 1)
      refine (h1.mul h2).congr_deriv ?_
      simp only [id, Nat.add_sub_cancel]
      push_cast
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => hd t) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih (i + 1)] at h
    simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero, zero_mul] at h
    have e : i + (j + 1) + 1 = i + 1 + j + 1 := by ring
    rw [e]
    have hi : (i + 1 : ℝ) ≠ 0 := by positivity
    have : ((i + 1 + j + 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    refine mul_left_cancel₀ hi ?_
    rw [eq_of_sub_eq_zero h, Nat.factorial_succ i, Nat.factorial_succ j]
    push_cast
    ring

/-- `∫ xⁱ yʲ` over the triangle. -/
theorem setIntegral_tri_monomial (i j : ℕ) :
    ∫ p in tri, p.1 ^ i * p.2 ^ j = (i ! * j ! : ℝ) / (i + j + 2)! := by
  rw [setIntegral_tri_interval (integrableOn_tri_continuous (by fun_prop))]
  have h : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), x ^ i * y ^ j
      = (j + 1 : ℝ)⁻¹ * (x ^ i * (1 - x) ^ (j + 1)) := by
    intro x
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega)]
    ring
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow, Nat.factorial_succ j,
    show i + (j + 1) + 1 = i + j + 2 by ring]
  push_cast
  field_simp

variable {s₁ s₂ s₃ : ℝ}

/-! ### Derivatives of the form -/

theorem hasDerivAt_triD_x (s₁ s₂ s₃ x y : ℝ) : HasDerivAt (fun x => triD s₁ s₂ s₃ x y)
    (-2 * s₂ * x + (s₁ - s₂ - s₃) * y + s₂) x := by
  have h := hasDerivAt_id x
  have h1 := (h.mul_const y).const_mul s₁
  have h2 := (h.mul ((h.const_sub 1).sub_const y)).const_mul s₂
  have h3 := (((h.const_sub 1).sub_const y).const_mul y).const_mul s₃
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [id]; ring

theorem hasDerivAt_triD_y (s₁ s₂ s₃ x y : ℝ) : HasDerivAt (fun y => triD s₁ s₂ s₃ x y)
    ((s₁ - s₂ - s₃) * x - 2 * s₃ * y + s₃) y := by
  have h := hasDerivAt_triD_x s₁ s₃ s₂ y x
  have e : (fun y => triD s₁ s₂ s₃ x y) = fun y => triD s₁ s₃ s₂ y x := by
    funext y; unfold triD; ring
  rw [e]
  exact h.congr_deriv (by ring)

theorem triD_zero_left (s₁ s₂ s₃ t : ℝ) : triD s₁ s₂ s₃ 0 t = s₃ * (t * (1 - t)) := by
  unfold triD; ring

theorem triD_zero_right (s₁ s₂ s₃ t : ℝ) : triD s₁ s₂ s₃ t 0 = s₂ * (t * (1 - t)) := by
  unfold triD; ring

theorem triD_hyp (s₁ s₂ s₃ t : ℝ) : triD s₁ s₂ s₃ t (1 - t) = s₁ * (t * (1 - t)) := by
  unfold triD; ring

theorem triD_hyp' (s₁ s₂ s₃ t : ℝ) : triD s₁ s₂ s₃ (1 - t) t = s₁ * (t * (1 - t)) := by
  unfold triD; ring

/-! ### Integration by parts -/

/-- `∫ ∂ₓ(g ln D)` over the triangle. -/
theorem integral_tri_dx_log (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {g g' : ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) (hg' : Continuous fun p : ℝ × ℝ => g' p.1 p.2)
    (hd : ∀ x y, HasDerivAt (fun x => g x y) (g' x y) x) :
    ∫ p in tri, (g' p.1 p.2 * Real.log (triD s₁ s₂ s₃ p.1 p.2) +
        g p.1 p.2 * (-2 * s₂ * p.1 + (s₁ - s₂ - s₃) * p.2 + s₂) / triD s₁ s₂ s₃ p.1 p.2) =
      ∫ t in (0 : ℝ)..1, (g (1 - t) t * Real.log (s₁ * (t * (1 - t))) -
        g 0 t * Real.log (s₃ * (t * (1 - t)))) := by
  have h := setIntegral_tri_dx (V := fun x y => g x y * Real.log (triD s₁ s₂ s₃ x y))
    (V' := fun x y => g' x y * Real.log (triD s₁ s₂ s₃ x y) +
      g x y * (-2 * s₂ * x + (s₁ - s₂ - s₃) * y + s₂) / triD s₁ s₂ s₃ x y) ?_ ?_ ?_
  · simpa only [triD_hyp', triD_zero_left] using h
  · intro y hy
    have c1 : Continuous fun x => g x y := hg.comp (by fun_prop : Continuous fun x : ℝ => (x, y))
    have c2 : Continuous fun x => triD s₁ s₂ s₃ x y := by unfold triD; fun_prop
    exact c1.continuousOn.mul
      (c2.continuousOn.log fun x hx => (triD_pos_slice' h₁ h₂ h₃ hy hx).ne')
  · intro y hy x hx
    have hD := (triD_pos_slice' h₁ h₂ h₃ hy ⟨hx.1.le, hx.2.le⟩).ne'
    exact ((hd x y).mul ((hasDerivAt_triD_x s₁ s₂ s₃ x y).log hD)).congr_deriv (by ring)
  · exact (integrableOn_mul_log_triD h₁ h₂ h₃ hg').add
      (integrableOn_div_triD h₁ h₂ h₃ (hg.mul (by fun_prop)))

/-- `∫ ∂ᵧ(g ln D)` over the triangle. -/
theorem integral_tri_dy_log (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {g g' : ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) (hg' : Continuous fun p : ℝ × ℝ => g' p.1 p.2)
    (hd : ∀ x y, HasDerivAt (fun y => g x y) (g' x y) y) :
    ∫ p in tri, (g' p.1 p.2 * Real.log (triD s₁ s₂ s₃ p.1 p.2) +
        g p.1 p.2 * ((s₁ - s₂ - s₃) * p.1 - 2 * s₃ * p.2 + s₃) / triD s₁ s₂ s₃ p.1 p.2) =
      ∫ t in (0 : ℝ)..1, (g t (1 - t) * Real.log (s₁ * (t * (1 - t))) -
        g t 0 * Real.log (s₂ * (t * (1 - t)))) := by
  have h := setIntegral_tri_dy (V := fun x y => g x y * Real.log (triD s₁ s₂ s₃ x y))
    (V' := fun x y => g' x y * Real.log (triD s₁ s₂ s₃ x y) +
      g x y * ((s₁ - s₂ - s₃) * x - 2 * s₃ * y + s₃) / triD s₁ s₂ s₃ x y) ?_ ?_ ?_
  · simpa only [triD_hyp, triD_zero_right] using h
  · intro x hx
    have c1 : Continuous fun y => g x y := hg.comp (by fun_prop : Continuous fun y : ℝ => (x, y))
    have c2 : Continuous fun y => triD s₁ s₂ s₃ x y := by unfold triD; fun_prop
    exact c1.continuousOn.mul
      (c2.continuousOn.log fun y hy => (triD_pos_slice h₁ h₂ h₃ hx hy).ne')
  · intro x hx y hy
    have hD := (triD_pos_slice h₁ h₂ h₃ hx ⟨hy.1.le, hy.2.le⟩).ne'
    exact ((hd x y).mul ((hasDerivAt_triD_y s₁ s₂ s₃ x y).log hD)).congr_deriv (by ring)
  · exact (integrableOn_mul_log_triD h₁ h₂ h₃ hg').add
      (integrableOn_div_triD h₁ h₂ h₃ (hg.mul (by fun_prop)))

/-- `∫ ∂ₓ(x y z q / D) = 0`. -/
theorem integral_tri_dx_div (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {q r : ℝ → ℝ → ℝ}
    (hq : Continuous fun p : ℝ × ℝ => q p.1 p.2) (hr : Continuous fun p : ℝ × ℝ => r p.1 p.2)
    (hd : ∀ x y, HasDerivAt (fun x => x * y * (1 - x - y) * q x y) (r x y) x) :
    ∫ p in tri, (r p.1 p.2 / triD s₁ s₂ s₃ p.1 p.2 - p.1 * p.2 * (1 - p.1 - p.2) *
      (q p.1 p.2 * (-2 * s₂ * p.1 + (s₁ - s₂ - s₃) * p.2 + s₂)) / triD s₁ s₂ s₃ p.1 p.2 ^ 2) =
      0 := by
  have h := setIntegral_tri_dx (V := fun x y => x * y * (1 - x - y) * q x y / triD s₁ s₂ s₃ x y)
    (V' := fun x y => r x y / triD s₁ s₂ s₃ x y - x * y * (1 - x - y) *
      (q x y * (-2 * s₂ * x + (s₁ - s₂ - s₃) * y + s₂)) / triD s₁ s₂ s₃ x y ^ 2) ?_ ?_ ?_
  · simpa using h
  · intro y hy
    have c1 : Continuous fun x => q x y := hq.comp (by fun_prop : Continuous fun x : ℝ => (x, y))
    have c2 : Continuous fun x => triD s₁ s₂ s₃ x y := by unfold triD; fun_prop
    exact ContinuousOn.div (by fun_prop) c2.continuousOn
      fun x hx => (triD_pos_slice' h₁ h₂ h₃ hy hx).ne'
  · intro y hy x hx
    have hD := (triD_pos_slice' h₁ h₂ h₃ hy ⟨hx.1.le, hx.2.le⟩).ne'
    refine ((hd x y).div (hasDerivAt_triD_x s₁ s₂ s₃ x y) hD).congr_deriv ?_
    field_simp
  · exact (integrableOn_div_triD h₁ h₂ h₃ hr).sub
      (integrableOn_div_triD_sq h₁ h₂ h₃ (hq.mul (by fun_prop)))

/-- `∫ ∂ᵧ(x y z q / D) = 0`. -/
theorem integral_tri_dy_div (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {q r : ℝ → ℝ → ℝ}
    (hq : Continuous fun p : ℝ × ℝ => q p.1 p.2) (hr : Continuous fun p : ℝ × ℝ => r p.1 p.2)
    (hd : ∀ x y, HasDerivAt (fun y => x * y * (1 - x - y) * q x y) (r x y) y) :
    ∫ p in tri, (r p.1 p.2 / triD s₁ s₂ s₃ p.1 p.2 - p.1 * p.2 * (1 - p.1 - p.2) *
      (q p.1 p.2 * ((s₁ - s₂ - s₃) * p.1 - 2 * s₃ * p.2 + s₃)) / triD s₁ s₂ s₃ p.1 p.2 ^ 2) =
      0 := by
  have h := setIntegral_tri_dy (V := fun x y => x * y * (1 - x - y) * q x y / triD s₁ s₂ s₃ x y)
    (V' := fun x y => r x y / triD s₁ s₂ s₃ x y - x * y * (1 - x - y) *
      (q x y * ((s₁ - s₂ - s₃) * x - 2 * s₃ * y + s₃)) / triD s₁ s₂ s₃ x y ^ 2) ?_ ?_ ?_
  · simpa using h
  · intro x hx
    have c1 : Continuous fun y => q x y := hq.comp (by fun_prop : Continuous fun y : ℝ => (x, y))
    have c2 : Continuous fun y => triD s₁ s₂ s₃ x y := by unfold triD; fun_prop
    exact ContinuousOn.div (by fun_prop) c2.continuousOn
      fun y hy => (triD_pos_slice h₁ h₂ h₃ hx hy).ne'
  · intro x hx y hy
    have hD := (triD_pos_slice h₁ h₂ h₃ hx ⟨hy.1.le, hy.2.le⟩).ne'
    refine ((hd x y).div (hasDerivAt_triD_y s₁ s₂ s₃ x y) hD).congr_deriv ?_
    field_simp
  · exact (integrableOn_div_triD h₁ h₂ h₃ hr).sub
      (integrableOn_div_triD_sq h₁ h₂ h₃ (hq.mul (by fun_prop)))

/-! ### The moments -/

/-- The moment `∫ xⁱ yʲ / D`. -/
noncomputable def triJ (s₁ s₂ s₃ : ℝ) (i j : ℕ) : ℝ :=
  ∫ p in tri, p.1 ^ i * p.2 ^ j / triD s₁ s₂ s₃ p.1 p.2

/-- The moment `∫ x y z xⁱ yʲ / D²`. -/
noncomputable def triK (s₁ s₂ s₃ : ℝ) (i j : ℕ) : ℝ :=
  ∫ p in tri, p.1 * p.2 * (1 - p.1 - p.2) * (p.1 ^ i * p.2 ^ j) / triD s₁ s₂ s₃ p.1 p.2 ^ 2

/-- Linearity: a finite combination of monomials over `D`. -/
theorem integral_sum_div_triD (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {ι : Type*}
    (S : Finset ι) (c : ι → ℝ) (i j : ι → ℕ) :
    ∫ p in tri, (∑ k ∈ S, c k * (p.1 ^ i k * p.2 ^ j k)) / triD s₁ s₂ s₃ p.1 p.2 =
      ∑ k ∈ S, c k * triJ s₁ s₂ s₃ (i k) (j k) := by
  have e : ∀ p : ℝ × ℝ, (∑ k ∈ S, c k * (p.1 ^ i k * p.2 ^ j k)) / triD s₁ s₂ s₃ p.1 p.2 =
      ∑ k ∈ S, c k * (p.1 ^ i k * p.2 ^ j k / triD s₁ s₂ s₃ p.1 p.2) := by
    intro p
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun k _ =>
    (integrableOn_div_triD h₁ h₂ h₃ (by fun_prop)).integrable.const_mul (c k)]
  simp only [integral_const_mul, triJ]

/-- Linearity: a finite combination of monomials times `x y z / D²`. -/
theorem integral_sum_div_triD_sq (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) {ι : Type*}
    (S : Finset ι) (c : ι → ℝ) (i j : ι → ℕ) :
    ∫ p in tri, p.1 * p.2 * (1 - p.1 - p.2) * (∑ k ∈ S, c k * (p.1 ^ i k * p.2 ^ j k)) /
      triD s₁ s₂ s₃ p.1 p.2 ^ 2 = ∑ k ∈ S, c k * triK s₁ s₂ s₃ (i k) (j k) := by
  have e : ∀ p : ℝ × ℝ, p.1 * p.2 * (1 - p.1 - p.2) * (∑ k ∈ S, c k * (p.1 ^ i k * p.2 ^ j k)) /
      triD s₁ s₂ s₃ p.1 p.2 ^ 2 = ∑ k ∈ S, c k * (p.1 * p.2 * (1 - p.1 - p.2) *
        (p.1 ^ i k * p.2 ^ j k) / triD s₁ s₂ s₃ p.1 p.2 ^ 2) := by
    intro p
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun k _ =>
    (integrableOn_div_triD_sq h₁ h₂ h₃ (by fun_prop)).integrable.const_mul (c k)]
  simp only [integral_const_mul, triK]

/-! ### The relations -/

/-- `∫ xⁱ yʲ D / D`. -/
theorem triJ_euler (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (i j : ℕ) :
    -s₂ * triJ s₁ s₂ s₃ (i + 2) j - s₃ * triJ s₁ s₂ s₃ i (j + 2) +
      (s₁ - s₂ - s₃) * triJ s₁ s₂ s₃ (i + 1) (j + 1) + s₂ * triJ s₁ s₂ s₃ (i + 1) j +
      s₃ * triJ s₁ s₂ s₃ i (j + 1) = (i ! * j ! : ℝ) / (i + j + 2)! := by
  have h := integral_sum_div_triD h₁ h₂ h₃ (Finset.univ : Finset (Fin 5))
    ![-s₂, -s₃, s₁ - s₂ - s₃, s₂, s₃] ![i + 2, i, i + 1, i + 1, i] ![j, j + 2, j + 1, j, j + 1]
  simp only [Fin.sum_univ_five, Matrix.cons_val] at h
  rw [sub_eq_add_neg, ← neg_mul, ← h, ← setIntegral_tri_monomial]
  refine setIntegral_congr_fun measurableSet_tri fun p hp => ?_
  rw [div_eq_iff (triD_pos_tri h₁ h₂ h₃ hp).ne']
  unfold triD; ring

/-- `∫ x y z xⁱ yʲ D / D²`. -/
theorem triK_euler (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (i j : ℕ) :
    -s₂ * triK s₁ s₂ s₃ (i + 2) j - s₃ * triK s₁ s₂ s₃ i (j + 2) +
      (s₁ - s₂ - s₃) * triK s₁ s₂ s₃ (i + 1) (j + 1) + s₂ * triK s₁ s₂ s₃ (i + 1) j +
      s₃ * triK s₁ s₂ s₃ i (j + 1) = triJ s₁ s₂ s₃ (i + 1) (j + 1) -
      triJ s₁ s₂ s₃ (i + 2) (j + 1) - triJ s₁ s₂ s₃ (i + 1) (j + 2) := by
  have h := integral_sum_div_triD_sq h₁ h₂ h₃ (Finset.univ : Finset (Fin 5))
    ![-s₂, -s₃, s₁ - s₂ - s₃, s₂, s₃] ![i + 2, i, i + 1, i + 1, i] ![j, j + 2, j + 1, j, j + 1]
  have h' := integral_sum_div_triD h₁ h₂ h₃ (Finset.univ : Finset (Fin 3))
    ![1, -1, -1] ![i + 1, i + 2, i + 1] ![j + 1, j + 1, j + 2]
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, Matrix.cons_val] at h h'
  rw [sub_eq_add_neg, ← neg_mul, ← h, show triJ s₁ s₂ s₃ (i + 1) (j + 1) -
    triJ s₁ s₂ s₃ (i + 2) (j + 1) - triJ s₁ s₂ s₃ (i + 1) (j + 2) = _ by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_mul, ← neg_one_mul (triJ _ _ _ (i + 1) _),
        ← one_mul (triJ _ _ _ (i + 1) (j + 1)), ← h']]
  refine setIntegral_congr_fun measurableSet_tri fun p hp => ?_
  have := (triD_pos_tri h₁ h₂ h₃ hp).ne'
  rw [div_eq_div_iff (pow_ne_zero 2 this) this]
  unfold triD; ring

/-- The `x`-derivative relation for `triK`. -/
theorem triK_dx (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (i j : ℕ) :
    -2 * s₂ * triK s₁ s₂ s₃ (i + 1) j + (s₁ - s₂ - s₃) * triK s₁ s₂ s₃ i (j + 1) +
      s₂ * triK s₁ s₂ s₃ i j = (i + 1) * triJ s₁ s₂ s₃ i (j + 1) -
      (i + 2) * triJ s₁ s₂ s₃ (i + 1) (j + 1) - (i + 1) * triJ s₁ s₂ s₃ i (j + 2) := by
  have h := integral_sum_div_triD_sq h₁ h₂ h₃ (Finset.univ : Finset (Fin 3))
    ![-2 * s₂, s₁ - s₂ - s₃, s₂] ![i + 1, i, i] ![j, j + 1, j]
  have h' := integral_sum_div_triD h₁ h₂ h₃ (Finset.univ : Finset (Fin 3))
    ![(i + 1 : ℝ), -(i + 2 : ℝ), -(i + 1 : ℝ)] ![i, i + 1, i] ![j + 1, j + 1, j + 2]
  simp only [Fin.sum_univ_three, Matrix.cons_val] at h h'
  have key := integral_tri_dx_div h₁ h₂ h₃ (q := fun x y => x ^ i * y ^ j)
    (r := fun x y => (i + 1 : ℝ) * (x ^ i * y ^ (j + 1)) + -(i + 2 : ℝ) *
      (x ^ (i + 1) * y ^ (j + 1)) + -(i + 1 : ℝ) * (x ^ i * y ^ (j + 2)))
    (by fun_prop) (by fun_prop) fun x y => ?_
  · rw [integral_sub (integrableOn_div_triD h₁ h₂ h₃ (by fun_prop))
      (integrableOn_div_triD_sq h₁ h₂ h₃ (by fun_prop)), h'] at key
    rw [← h]
    have e : ∫ p in tri, p.1 * p.2 * (1 - p.1 - p.2) * (-2 * s₂ * (p.1 ^ (i + 1) * p.2 ^ j) +
        (s₁ - s₂ - s₃) * (p.1 ^ i * p.2 ^ (j + 1)) + s₂ * (p.1 ^ i * p.2 ^ j)) /
        triD s₁ s₂ s₃ p.1 p.2 ^ 2 = ∫ p in tri, p.1 * p.2 * (1 - p.1 - p.2) *
        (p.1 ^ i * p.2 ^ j * (-2 * s₂ * p.1 + (s₁ - s₂ - s₃) * p.2 + s₂)) /
        triD s₁ s₂ s₃ p.1 p.2 ^ 2 := by
      congr 1; funext p; congr 1; ring
    rw [e]; linarith
  · have a1 := (hasDerivAt_pow (i + 1) x).mul_const (y ^ (j + 1))
    have a2 := (hasDerivAt_pow (i + 2) x).mul_const (y ^ (j + 1))
    have a3 := (hasDerivAt_pow (i + 1) x).mul_const (y ^ (j + 2))
    have := (a1.fun_sub a2).fun_sub a3
    refine (this.congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
    · ring
    · rw [show i + 1 - 1 = i from rfl, show i + 2 - 1 = i + 1 from rfl]
      push_cast
      ring

/-- The reflection of the triangle exchanges `s₂` and `s₃`. -/
theorem triJ_swap (s₁ s₂ s₃ : ℝ) (i j : ℕ) : triJ s₁ s₂ s₃ i j = triJ s₁ s₃ s₂ j i := by
  unfold triJ
  rw [← setIntegral_tri_swap]
  congr 1; funext p
  simp only [Prod.fst_swap, Prod.snd_swap, triD]
  congr 1 <;> ring

theorem triK_swap (s₁ s₂ s₃ : ℝ) (i j : ℕ) : triK s₁ s₂ s₃ i j = triK s₁ s₃ s₂ j i := by
  unfold triK
  rw [← setIntegral_tri_swap]
  congr 1; funext p
  simp only [Prod.fst_swap, Prod.snd_swap, triD]
  congr 1 <;> ring

/-- The `y`-derivative relation for `triK`. -/
theorem triK_dy (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (i j : ℕ) :
    (s₁ - s₂ - s₃) * triK s₁ s₂ s₃ (i + 1) j - 2 * s₃ * triK s₁ s₂ s₃ i (j + 1) +
      s₃ * triK s₁ s₂ s₃ i j = (j + 1) * triJ s₁ s₂ s₃ (i + 1) j -
      (j + 2) * triJ s₁ s₂ s₃ (i + 1) (j + 1) - (j + 1) * triJ s₁ s₂ s₃ (i + 2) j := by
  have h := triK_dx h₁ h₃ h₂ j i
  simp only [← triK_swap s₁ s₂ s₃, ← triJ_swap s₁ s₂ s₃] at h
  linarith

private theorem log_mul_edge {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.log (s * (t * (1 - t))) = Real.log s + Real.log (t * (1 - t)) :=
  Real.log_mul hs.ne' (mul_pos ht.1 (by linarith [ht.2])).ne'

/-- The relation from the field `(yʲ ln D, 0)`. -/
theorem triJ_curl_y (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (j : ℕ) :
    -2 * s₂ * triJ s₁ s₂ s₃ 1 j + (s₁ - s₂ - s₃) * triJ s₁ s₂ s₃ 0 (j + 1) +
      s₂ * triJ s₁ s₂ s₃ 0 j = (Real.log s₁ - Real.log s₃) / (j + 1) := by
  have key := integral_tri_dx_log h₁ h₂ h₃ (g := fun _ y => y ^ j) (g' := fun _ _ => 0)
    (by fun_prop) (by fun_prop) fun x y => hasDerivAt_const x _
  have h := integral_sum_div_triD h₁ h₂ h₃ (Finset.univ : Finset (Fin 3))
    ![-2 * s₂, s₁ - s₂ - s₃, s₂] ![1, 0, 0] ![j, j + 1, j]
  simp only [Fin.sum_univ_three, Matrix.cons_val] at h
  rw [← h]
  have e : ∫ t in (0 : ℝ)..1, (t ^ j * Real.log (s₁ * (t * (1 - t))) -
      t ^ j * Real.log (s₃ * (t * (1 - t)))) = (Real.log s₁ - Real.log s₃) / (j + 1) := by
    have : ∀ t ∈ Ioo (0 : ℝ) 1, t ^ j * Real.log (s₁ * (t * (1 - t))) -
        t ^ j * Real.log (s₃ * (t * (1 - t))) = (Real.log s₁ - Real.log s₃) * t ^ j := by
      intro t ht
      rw [log_mul_edge h₁ ht, log_mul_edge h₃ ht]; ring
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo this, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_pow, one_pow, zero_pow (by omega)]
    ring
  rw [← e, ← key]
  congr 1; funext p
  ring

/-- The relation from the field `(0, xⁱ ln D)`. -/
theorem triJ_curl_x (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (i : ℕ) :
    -2 * s₃ * triJ s₁ s₂ s₃ i 1 + (s₁ - s₂ - s₃) * triJ s₁ s₂ s₃ (i + 1) 0 +
      s₃ * triJ s₁ s₂ s₃ i 0 = (Real.log s₁ - Real.log s₂) / (i + 1) := by
  have h := triJ_curl_y h₁ h₃ h₂ i
  simp only [← triJ_swap s₁ s₂ s₃] at h
  linarith

private theorem intervalIntegrable_log_edge {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun t : ℝ => Real.log (s * (t * (1 - t)))) volume 0 1 := by
  have h1 : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have h2 := h1.comp_sub_left 1
  simp only [sub_zero, sub_self] at h2
  refine (((intervalIntegrable_const (c := Real.log s)).add h1).add h2.symm).congr_ae ?_
  rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht => ?_)
  beta_reduce
  rw [log_mul_edge hs ht, Real.log_mul ht.1.ne' (by linarith [ht.2])]; ring

private theorem integral_deriv_edge {s : ℝ} (hs : 0 < s) (i j : ℕ) :
    ∫ t in (0 : ℝ)..1, ((j + 1) * ((1 - t) ^ (i + 1) * t ^ j) -
      (i + 1) * ((1 - t) ^ i * t ^ (j + 1))) * Real.log (s * (t * (1 - t))) =
      (i ! * (j + 1)! - (i + 1)! * j ! : ℝ) / (i + j + 2)! := by
  have hu : Continuous fun t : ℝ => s * (t * (1 - t)) := by fun_prop
  have hF : Continuous fun t : ℝ => (1 - t) ^ (i + 1) * t ^ (j + 1) *
      Real.log (s * (t * (1 - t))) := by
    have hp : Continuous fun t : ℝ => (1 - t) ^ i * t ^ j := by fun_prop
    have := hp.mul
      ((Real.continuous_mul_log.comp hu).const_mul s⁻¹)
    refine this.congr fun t => ?_
    simp only [Function.comp, Pi.mul_apply]
    field_simp
    ring
  have hlog := intervalIntegrable_log_edge hs
  have hint : IntervalIntegrable (fun t : ℝ => ((j + 1) * ((1 - t) ^ (i + 1) * t ^ j) -
      (i + 1) * ((1 - t) ^ i * t ^ (j + 1))) * Real.log (s * (t * (1 - t)))) volume 0 1 :=
    hlog.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hint2 : IntervalIntegrable (fun t : ℝ => t ^ j * (1 - t) ^ (i + 1) -
      t ^ (j + 1) * (1 - t) ^ i) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF.continuousOn
    (f' := fun t => ((j + 1) * ((1 - t) ^ (i + 1) * t ^ j) -
      (i + 1) * ((1 - t) ^ i * t ^ (j + 1))) * Real.log (s * (t * (1 - t))) +
      (t ^ j * (1 - t) ^ (i + 1) - t ^ (j + 1) * (1 - t) ^ i)) (fun t ht => ?_) (hint.add hint2)
  · rw [intervalIntegral.integral_add hint hint2, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow_mul_one_sub_pow,
      integral_pow_mul_one_sub_pow, show j + (i + 1) + 1 = i + j + 2 by ring,
      show j + 1 + i + 1 = i + j + 2 by ring] at key
    simp only [sub_self, sub_zero, one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, mul_one] at key
    rw [eq_neg_of_add_eq_zero_left key]
    ring
  · have h1 : (0 : ℝ) < 1 - t := by linarith [ht.2]
    have h0 := ht.1
    have a1 := ((hasDerivAt_id t).const_sub 1).fun_pow (i + 1)
    have a2 := hasDerivAt_pow (j + 1) t
    have a3 := (((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).const_mul s).log
      (by simp only [Pi.mul_apply, id]; positivity)
    refine ((a1.mul a2).mul a3).congr_deriv ?_
    simp only [Pi.mul_apply, id, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- The relation from the divergence-free field of the monomial `xⁱ⁺¹ yʲ⁺¹`. -/
theorem triJ_curl (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) (i j : ℕ) :
    (j + 1) * (-2 * s₂ * triJ s₁ s₂ s₃ (i + 2) j +
        (s₁ - s₂ - s₃) * triJ s₁ s₂ s₃ (i + 1) (j + 1) + s₂ * triJ s₁ s₂ s₃ (i + 1) j) -
      (i + 1) * ((s₁ - s₂ - s₃) * triJ s₁ s₂ s₃ (i + 1) (j + 1) -
        2 * s₃ * triJ s₁ s₂ s₃ i (j + 2) + s₃ * triJ s₁ s₂ s₃ i (j + 1)) =
      (i ! * (j + 1)! - (i + 1)! * j ! : ℝ) / (i + j + 2)! := by
  have k1 := integral_tri_dx_log h₁ h₂ h₃ (g := fun x y => (j + 1) * (x ^ (i + 1) * y ^ j))
    (g' := fun x y => (i + 1) * (j + 1) * (x ^ i * y ^ j)) (by fun_prop) (by fun_prop)
    fun x y => (((hasDerivAt_pow (i + 1) x).mul_const (y ^ j)).const_mul (j + 1 : ℝ)).congr_deriv
      (by simp only [Nat.add_sub_cancel]; push_cast; ring)
  have k2 := integral_tri_dy_log h₁ h₂ h₃ (g := fun x y => (i + 1) * (x ^ i * y ^ (j + 1)))
    (g' := fun x y => (i + 1) * (j + 1) * (x ^ i * y ^ j)) (by fun_prop) (by fun_prop)
    fun x y => (((hasDerivAt_pow (j + 1) y).const_mul (x ^ i)).const_mul (i + 1 : ℝ)).congr_deriv
      (by simp only [Nat.add_sub_cancel]; push_cast; ring)
  have h := integral_sum_div_triD h₁ h₂ h₃ (Finset.univ : Finset (Fin 3))
    ![-2 * s₂, s₁ - s₂ - s₃, s₂] ![i + 2, i + 1, i + 1] ![j, j + 1, j]
  have h' := integral_sum_div_triD h₁ h₂ h₃ (Finset.univ : Finset (Fin 3))
    ![s₁ - s₂ - s₃, -(2 * s₃), s₃] ![i + 1, i, i] ![j + 1, j + 2, j + 1]
  simp only [Fin.sum_univ_three, Matrix.cons_val] at h h'
  have hl := integrableOn_mul_log_triD h₁ h₂ h₃
    (f := fun p => (i + 1) * (j + 1) * (p.1 ^ i * p.2 ^ j)) (by fun_prop)
  rw [integral_add hl (integrableOn_div_triD h₁ h₂ h₃ (by fun_prop))] at k1 k2
  simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, sub_zero] at k1 k2
  have k4 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ => (i + 1) * (t ^ i * (1 - t) ^ (j + 1)) * Real.log (s₁ * (t * (1 - t)))) 1
  simp only [sub_sub_cancel, sub_zero, sub_self] at k4
  rw [← k4] at k2
  have e1 : ∫ p in tri, (j + 1) * (p.1 ^ (i + 1) * p.2 ^ j) *
      (-2 * s₂ * p.1 + (s₁ - s₂ - s₃) * p.2 + s₂) / triD s₁ s₂ s₃ p.1 p.2 = (j + 1) *
      (-2 * s₂ * triJ s₁ s₂ s₃ (i + 2) j + (s₁ - s₂ - s₃) * triJ s₁ s₂ s₃ (i + 1) (j + 1) +
        s₂ * triJ s₁ s₂ s₃ (i + 1) j) := by
    rw [← h, ← integral_const_mul]
    congr 1; funext p; ring
  have e2 : ∫ p in tri, (i + 1) * (p.1 ^ i * p.2 ^ (j + 1)) *
      ((s₁ - s₂ - s₃) * p.1 - 2 * s₃ * p.2 + s₃) / triD s₁ s₂ s₃ p.1 p.2 = (i + 1) *
      ((s₁ - s₂ - s₃) * triJ s₁ s₂ s₃ (i + 1) (j + 1) + -(2 * s₃) * triJ s₁ s₂ s₃ i (j + 2) +
        s₃ * triJ s₁ s₂ s₃ i (j + 1)) := by
    rw [← h', ← integral_const_mul]
    congr 1; funext p; ring
  rw [e1] at k1
  rw [e2] at k2
  have k3 := integral_deriv_edge h₁ i j
  have hlog := intervalIntegrable_log_edge h₁
  have i1 : IntervalIntegrable (fun t : ℝ => (j + 1) * ((1 - t) ^ (i + 1) * t ^ j) *
      Real.log (s₁ * (t * (1 - t)))) volume 0 1 :=
    hlog.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have i2 : IntervalIntegrable (fun t : ℝ => (i + 1) * ((1 - t) ^ i * t ^ (j + 1)) *
      Real.log (s₁ * (t * (1 - t)))) volume 0 1 :=
    hlog.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  simp only [sub_mul] at k3
  rw [intervalIntegral.integral_sub i1 i2] at k3
  have e3 : ∫ t in (0 : ℝ)..1, (i + 1) * ((1 - t) ^ i * t ^ (j + 1)) *
      Real.log (s₁ * ((1 - t) * t)) = ∫ t in (0 : ℝ)..1, (i + 1) * ((1 - t) ^ i * t ^ (j + 1)) *
      Real.log (s₁ * (t * (1 - t))) := by
    simp only [mul_comm (1 - _ : ℝ) _]
  rw [e3] at k2
  linarith

end QED.TotalProof.Lbl
