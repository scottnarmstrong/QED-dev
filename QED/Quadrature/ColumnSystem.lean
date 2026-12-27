/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear equations whose errors are linear in the unknowns

The unknowns `x c`, `c < C`, are real numbers. Row `k` is an equation
`∑ c, x c * M k c = b k` up to the error `β k + ∑ c, |x c| * δ k c`. All data are integers.

* `System.le_bound`: an approximate inverse gives a bound of all unknowns.
* `System.form`: the value of a linear form, from an approximate combination of the rows.

There can be more rows than unknowns. An unknown with a known value is an unknown with a row of its
own.
-/

@[expose] public section

open Finset

namespace QED.Quadrature.ComplexPanel

/-- The rows of a system: `∑ c, x c * M k c` is `b k`, up to `β k + ∑ c, |x c| * δ k c`. -/
def IsSystem (K C : ℕ) (x : ℕ → ℝ) (M : ℕ → ℕ → ℤ) (b : ℕ → ℤ) (β : ℕ → ℕ) (δ : ℕ → ℕ → ℕ) : Prop :=
  ∀ k < K, |∑ c ∈ range C, x c * M k c - b k| ≤ β k + ∑ c ∈ range C, |x c| * δ k c

/-- The error of the combination `y / 2 ^ g` of the rows at the unknown `c`, for the linear form `l`,
in units of `2 ^ (-g)`. -/
def combErr (K g : ℕ) (M : ℕ → ℕ → ℤ) (δ : ℕ → ℕ → ℕ) (y l : ℕ → ℤ) (c : ℕ) : ℕ :=
  (2 ^ g * l c - ∑ k ∈ range K, y k * M k c).natAbs + ∑ k ∈ range K, (y k).natAbs * δ k c

/-- **A combination of the rows** gives the value of a linear form, up to an error that is linear in
the unknowns. -/
theorem IsSystem.combine {K C : ℕ} {x : ℕ → ℝ} {M : ℕ → ℕ → ℤ} {b : ℕ → ℤ} {β : ℕ → ℕ}
    {δ : ℕ → ℕ → ℕ} (h : IsSystem K C x M b β δ) (g : ℕ) (y l : ℕ → ℤ) :
    |2 ^ g * ∑ c ∈ range C, x c * l c - (∑ k ∈ range K, y k * b k : ℤ)| ≤
      (∑ k ∈ range K, (y k).natAbs * β k : ℕ) + ∑ c ∈ range C, |x c| * combErr K g M δ y l c := by
  have e1 : (2 : ℝ) ^ g * ∑ c ∈ range C, x c * l c - (∑ k ∈ range K, y k * b k : ℤ) =
      ∑ c ∈ range C, x c * ((2 ^ g * l c - ∑ k ∈ range K, y k * M k c : ℤ) : ℝ) +
      ∑ k ∈ range K, (y k : ℝ) * (∑ c ∈ range C, x c * M k c - b k) := by
    have e2 : ∑ k ∈ range K, (y k : ℝ) * ∑ c ∈ range C, x c * M k c =
        ∑ c ∈ range C, x c * ∑ k ∈ range K, (y k : ℝ) * M k c := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun k _ => by ring
    push_cast
    simp only [mul_sub, sum_sub_distrib, e2]
    rw [mul_sum, ← sub_eq_zero]
    have e3 : ∑ c ∈ range C, x c * (2 ^ g * (l c : ℝ)) = ∑ c ∈ range C, 2 ^ g * (x c * l c) :=
      sum_congr rfl fun c _ => by ring
    rw [e3]; ring
  have k1 : |∑ c ∈ range C, x c * ((2 ^ g * l c - ∑ k ∈ range K, y k * M k c : ℤ) : ℝ)| ≤
      ∑ c ∈ range C, |x c| * ((2 ^ g * l c - ∑ k ∈ range K, y k * M k c).natAbs : ℕ) :=
    (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun c _ => by
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs])
  have k2 : |∑ k ∈ range K, (y k : ℝ) * (∑ c ∈ range C, x c * M k c - b k)| ≤
      ∑ k ∈ range K, ((y k).natAbs : ℝ) * (β k + ∑ c ∈ range C, |x c| * δ k c) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => by
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (h k (mem_range.1 hk)) (abs_nonneg _))
  have e4 : ∑ k ∈ range K, ((y k).natAbs : ℝ) * (β k + ∑ c ∈ range C, |x c| * δ k c) =
      (∑ k ∈ range K, (y k).natAbs * β k : ℕ) +
        ∑ c ∈ range C, |x c| * (∑ k ∈ range K, (y k).natAbs * δ k c : ℕ) := by
    push_cast
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun k _ => by ring
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans_eq ?_)
  rw [e4]
  simp only [combErr, Nat.cast_add, mul_add, sum_add_distrib]
  ring

/-- **The test of a bound of the unknowns.** The matrix `R / 2 ^ g` is an approximate left inverse of
the matrix of the system, and `X` is the bound. -/
def boundTest (K C g : ℕ) (M : ℕ → ℕ → ℤ) (b : ℕ → ℤ) (β : ℕ → ℕ) (δ : ℕ → ℕ → ℕ)
    (R : ℕ → ℕ → ℤ) (X : ℕ → ℕ) (c : ℕ) : Prop :=
  (∑ k ∈ range K, R c k * b k).natAbs + ∑ k ∈ range K, (R c k).natAbs * β k +
      ∑ d ∈ range C, combErr K g M δ (R c) (fun d => if d = c then 1 else 0) d * X d ≤ 2 ^ g * X c ∧
    ∑ d ∈ range C, combErr K g M δ (R c) (fun d => if d = c then 1 else 0) d * X d < 2 ^ g * X c

/-- **The bound of the unknowns.** -/
theorem IsSystem.le_bound {K C : ℕ} {x : ℕ → ℝ} {M : ℕ → ℕ → ℤ} {b : ℕ → ℤ} {β : ℕ → ℕ}
    {δ : ℕ → ℕ → ℕ} (h : IsSystem K C x M b β δ) {g : ℕ} {R : ℕ → ℕ → ℤ} {X : ℕ → ℕ}
    (hR : ∀ c < C, boundTest K C g M b β δ R X c) : ∀ c < C, |x c| ≤ X c := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · exact fun c hc => absurd hc (Nat.not_lt_zero _)
  have hX : ∀ c < C, (0 : ℝ) < X c := fun c hc => by
    have h1 := (hR c hc).2
    have h2 : 0 < 2 ^ g * X c := lt_of_le_of_lt (Nat.zero_le _) h1
    exact_mod_cast Nat.pos_of_mul_pos_left h2
  -- the largest quotient
  obtain ⟨c, hc, hmax⟩ := exists_max_image (range C) (fun c => |x c| / X c) ⟨0, mem_range.2 hC⟩
  have hc' := mem_range.1 hc
  set Θ : ℝ := |x c| / X c with hΘ
  have hall : ∀ d < C, |x d| ≤ Θ * X d := fun d hd => by
    have := hmax d (mem_range.2 hd)
    rwa [div_le_iff₀ (hX d hd)] at this
  suffices hle : Θ ≤ 1 by
    intro d hd
    exact (hall d hd).trans (mul_le_of_le_one_left (hX d hd).le hle)
  by_contra hgt
  replace hgt := lt_of_not_ge hgt
  obtain ⟨t1, t2⟩ := hR c hc'
  set T : ℕ → ℕ := combErr K g M δ (R c) (fun d => if d = c then 1 else 0) with hT
  have key := h.combine g (R c) (fun d => if d = c then 1 else 0)
  have e1 : ∑ d ∈ range C, x d * ((if d = c then 1 else 0 : ℤ) : ℝ) = x c := by
    rw [sum_eq_single c (fun d _ hd => by simp [hd]) (fun h => absurd hc h)]; simp
  rw [e1] at key
  set B : ℤ := ∑ k ∈ range K, R c k * b k with hB
  set v : ℕ := ∑ k ∈ range K, (R c k).natAbs * β k with hv
  have k1 : (2 : ℝ) ^ g * |x c| ≤ |(B : ℝ)| + v + ∑ d ∈ range C, |x d| * T d := by
    have h1 := abs_sub_abs_le_abs_sub ((2 : ℝ) ^ g * x c) B
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ g)] at h1
    linarith
  have k2 : ∑ d ∈ range C, |x d| * (T d : ℝ) ≤ Θ * (∑ d ∈ range C, T d * X d : ℕ) := by
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have := mul_le_mul_of_nonneg_right (hall d (mem_range.1 hd)) (Nat.cast_nonneg (α := ℝ) (T d))
    linarith
  have k3 : |x c| = Θ * X c := by rw [hΘ, div_mul_cancel₀ _ (hX c hc').ne']
  have t1' : |(B : ℝ)| + v + (∑ d ∈ range C, T d * X d : ℕ) ≤ 2 ^ g * X c := by
    have h1 : ((B.natAbs + v + ∑ d ∈ range C, T d * X d : ℕ) : ℝ) ≤ (2 ^ g * X c : ℕ) := by
      exact_mod_cast t1
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs] at h1
    push_cast at h1 ⊢
    exact h1
  have t2' : ((∑ d ∈ range C, T d * X d : ℕ) : ℝ) < 2 ^ g * X c := by exact_mod_cast t2
  set s : ℝ := ((∑ d ∈ range C, T d * X d : ℕ) : ℝ)
  rw [k3] at k1
  nlinarith

/-- **The value of a linear form.** The number `v` is the value of the form `l` up to an error of the
same kind, and `y / 2 ^ g` is an approximate combination of the rows. Then `v` is known up to
`e / 2 ^ g`. -/
theorem IsSystem.form {K C : ℕ} {x : ℕ → ℝ} {M : ℕ → ℕ → ℤ} {b : ℕ → ℤ} {β : ℕ → ℕ}
    {δ : ℕ → ℕ → ℕ} (h : IsSystem K C x M b β δ) {X : ℕ → ℕ} (hx : ∀ c < C, |x c| ≤ X c) {v : ℝ}
    {l : ℕ → ℤ} {β₀ : ℕ} {δ₀ : ℕ → ℕ}
    (hv : |∑ c ∈ range C, x c * l c - v| ≤ β₀ + ∑ c ∈ range C, |x c| * δ₀ c) (g : ℕ) (y : ℕ → ℤ)
    {e : ℕ} (he : ∑ k ∈ range K, (y k).natAbs * β k + 2 ^ g * β₀ +
      ∑ c ∈ range C, (combErr K g M δ y l c + 2 ^ g * δ₀ c) * X c ≤ e) :
    |v - (∑ k ∈ range K, y k * b k : ℤ) / 2 ^ g| ≤ e / 2 ^ g := by
  have hg : (0 : ℝ) < 2 ^ g := by positivity
  have key := h.combine g y l
  set B : ℤ := ∑ k ∈ range K, y k * b k
  set s : ℝ := ∑ c ∈ range C, x c * l c
  have k1 : ∑ c ∈ range C, |x c| * (combErr K g M δ y l c : ℝ) + 2 ^ g * ∑ c ∈ range C, |x c| * δ₀ c ≤
      (∑ c ∈ range C, (combErr K g M δ y l c + 2 ^ g * δ₀ c) * X c : ℕ) := by
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun c hc => ?_
    have h1 : (0 : ℝ) ≤ combErr K g M δ y l c + 2 ^ g * δ₀ c := by positivity
    have := mul_le_mul_of_nonneg_left (hx c (mem_range.1 hc)) h1
    linarith
  have he' : ((∑ k ∈ range K, (y k).natAbs * β k : ℕ) : ℝ) + 2 ^ g * β₀ +
      (∑ c ∈ range C, (combErr K g M δ y l c + 2 ^ g * δ₀ c) * X c : ℕ) ≤ e := by exact_mod_cast he
  have k2 : |2 ^ g * v - B| ≤ e := by
    have h1 : 2 ^ g * v - B = (2 ^ g * s - B) - 2 ^ g * (s - v) := by ring
    have h2 := mul_le_mul_of_nonneg_left hv hg.le
    have h3 : |2 ^ g * (s - v)| = 2 ^ g * |s - v| := by rw [abs_mul, abs_of_pos hg]
    rw [h1]
    refine (abs_sub _ _).trans ?_
    rw [h3]
    linarith
  have h2 : v - B / 2 ^ g = (2 ^ g * v - B) / 2 ^ g := by field_simp
  rw [h2, abs_div, abs_of_pos hg]
  exact div_le_div_of_nonneg_right k2 hg.le

end QED.Quadrature.ComplexPanel
end
