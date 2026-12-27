/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.EndRowTerms
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rows at a singular end from polynomials in `x` and `log x`

The system is `x U' = A(x) U`, where the matrix `A` is bounded on `(0, 1]`. For each power `k c`
one list of functions `q c 0, q c 1, …, q c (J - 1)` is given, and for the combination `f₀` of the
functions, times `x ^ (-h)`,

  `x ^ (-h) * ∑ m, (log x) ^ m * q c m`

is the row of the term `x ^ (k c)` without logarithm. The row of the term `x ^ (k c) (log x) ^ j`
is `(-1) ^ j / j!` times its `j`-th derivative with respect to `log x`. So only the functions `q`
are needed, and the sum of all terms is `∑ c, x ^ (k c - h) * q c 0`.

`ChainData` has the hypotheses, and `ChainData.conditions` is the result for the values at `x = 1`.
-/

public section

open Filter Set
open scoped Topology

namespace QED.Quadrature

/-- **Rows given by functions `q c m`**, `m < J`, for the powers `k c`. The number `b c i` bounds
the residual of the adjoint equation, and `S c i` bounds the functions `q c m i`. -/
structure ChainData {n N : ℕ} (A : ℝ → Fin n → Fin n → ℝ) (f₀ : Fin n → ℝ) (h J : ℕ)
    (k : Fin N → ℤ) (q q' : Fin N → ℕ → ℝ → Fin n → ℝ) (w : Fin n → ℝ) (κ : ℝ)
    (b S : Fin N → Fin n → ℝ) (C : ℝ) : Prop where
  weight : ∀ i, 0 < w i
  rate : 0 ≤ κ
  growth : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, ∑ l, |A x i l| * w l ≤ κ * w i
  injective : Function.Injective k
  deriv : ∀ c m, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, HasDerivAt (fun x => q c m x i) (q' c m x i) x
  zero : ∀ c m, J ≤ m → ∀ x i, q c m x i = 0
  residual : ∀ c m, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, |x * q' c m x i - h * q c m x i +
    (m + 1) * q c (m + 1) x i + ∑ l, q c m x l * A x l i| ≤ b c i * x ^ (κ + h + 1 - k c)
  bound : ∀ c m, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, |q c m x i| ≤ S c i
  expand : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i,
    |f₀ i - ∑ c, x ^ k c * q c 0 x i| ≤ C * x ^ (κ + h + 1)

/-- A bound for the powers of the logarithm. -/
theorem abs_log_pow_le {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (m : ℕ) :
    |Real.log x| ^ m ≤ 2 ^ m * m.factorial * x ^ (-(1 / 2) : ℝ) := by
  have h0 : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
  have h1 := Real.pow_div_factorial_le_exp (-Real.log x / 2) (by linarith) m
  have h2 : Real.exp (-Real.log x / 2) = x ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_def_of_pos hx.1]
    ring_nf
  rw [h2, div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
  rw [abs_of_nonpos h0]
  linarith

/-- The factor for the sum over the logarithms. -/
@[expose] noncomputable def logFactor (J : ℕ) : ℝ := 2 ^ J * (J - 1).factorial

/-- The bound for a combination of the powers of the logarithm. -/
theorem sum_log_le {J : ℕ} {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (j : ℕ) {R : ℕ → ℝ} {β : ℝ}
    (hR : ∀ m, |R m| ≤ β) (h0 : ∀ m, J ≤ m → R m = 0) :
    |∑ m ∈ Finset.range J, ((m + j).choose j : ℝ) * Real.log x ^ m * R (m + j)| ≤
      logFactor J * β * x ^ (-(1 / 2) : ℝ) := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hR 0)
  have hp : 0 ≤ x ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx.1.le _
  have key : ∀ m ∈ Finset.range J, |((m + j).choose j : ℝ) * Real.log x ^ m * R (m + j)| ≤
      2 ^ m * ((J - 1).factorial * β * x ^ (-(1 / 2) : ℝ)) := by
    intro m _
    by_cases hm : J ≤ m + j
    · rw [h0 _ hm, mul_zero, abs_zero]
      positivity
    · have e1 : (m + j).choose j * m.factorial ≤ (J - 1).factorial := by
        have e2 : (m + j).choose j * j.factorial * m.factorial = (m + j).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j m)
          rwa [Nat.add_sub_cancel] at this
        calc (m + j).choose j * m.factorial ≤ (m + j).choose j * j.factorial * m.factorial :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ j.factorial_pos)
          _ = (m + j).factorial := e2
          _ ≤ (J - 1).factorial := Nat.factorial_le (by omega)
      have e2 : ((m + j).choose j : ℝ) * m.factorial ≤ (J - 1).factorial := by exact_mod_cast e1
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow]
      calc _ ≤ ((m + j).choose j : ℝ) * (2 ^ m * m.factorial * x ^ (-(1 / 2) : ℝ)) * β :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_log_pow_le hx m) (Nat.cast_nonneg _))
              (hR _) (abs_nonneg _) (by positivity)
        _ = ((m + j).choose j : ℝ) * m.factorial * (2 ^ m * β * x ^ (-(1 / 2) : ℝ)) := by ring
        _ ≤ (J - 1).factorial * (2 ^ m * β * x ^ (-(1 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_right e2 (by positivity)
        _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [← Finset.sum_mul, logFactor]
  have e3 : ∑ m ∈ Finset.range J, (2 : ℝ) ^ m ≤ 2 ^ J := by
    have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) J
    rw [this]
    norm_num
  calc _ ≤ 2 ^ J * ((J - 1).factorial * β * x ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right e3 (by positivity)
    _ = _ := by ring

/-- The derivative of a combination of the powers of the logarithm. -/
theorem hasDerivAt_sum_log {J : ℕ} {Q Q' : ℕ → ℝ → ℝ} {x : ℝ} (hx : 0 < x) (j : ℕ)
    (hQ : ∀ m, HasDerivAt (Q m) (Q' m x) x) (h0 : ∀ m, J ≤ m → Q m x = 0) :
    HasDerivAt (fun x => ∑ m ∈ Finset.range J, ((m + j).choose j : ℝ) * Real.log x ^ m *
      Q (m + j) x) (∑ m ∈ Finset.range J, ((m + j).choose j : ℝ) * Real.log x ^ m *
        (Q' (m + j) x + x⁻¹ * ((m + j + 1) * Q (m + j + 1) x))) x := by
  have hL := Real.hasDerivAt_log hx.ne'
  refine (HasDerivAt.fun_sum fun m _ =>
    ((hL.pow m).const_mul ((m + j).choose j : ℝ)).mul (hQ (m + j))).congr_deriv ?_
  simp only [Pi.pow_apply, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rcases J with _ | J
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_range_succ (n := J)]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [h0 (J + j + 1) (by omega), mul_zero, mul_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e1 : ((m + 1 + j).choose j : ℝ) * (m + 1) = (m + j).choose j * (m + j + 1) := by
      have e2 := Nat.add_one_mul_choose_eq (m + j) m
      have e3 : (m + 1 + j).choose j = (m + j + 1).choose (m + 1) := by
        rw [show m + 1 + j = m + j + 1 by omega]
        exact (Nat.choose_symm_of_eq_add (by omega)).symm
      have e4 : (m + j).choose j = (m + j).choose m := (Nat.choose_symm_of_eq_add (by omega)).symm
      rw [e3, e4]
      have : (m + j + 1).choose (m + 1) * (m + 1) = (m + j).choose m * (m + j + 1) := by
        rw [mul_comm ((m + j).choose m)]
        exact e2.symm
      exact_mod_cast this
    rw [show m + 1 + j = m + j + 1 by omega, Nat.add_sub_cancel] at *
    push_cast
    linear_combination Real.log x ^ m * x⁻¹ * Q (m + j + 1) x * e1

/-! ### The rows of all terms -/

section

variable {n N : ℕ} {A : ℝ → Fin n → Fin n → ℝ} {f₀ : Fin n → ℝ} {h J : ℕ} {k : Fin N → ℤ}
  {q q' : Fin N → ℕ → ℝ → Fin n → ℝ} {w : Fin n → ℝ} {κ : ℝ} {b S : Fin N → Fin n → ℝ} {C : ℝ}

/-- The row of the term with the power `k c` and `j` logarithms. -/
noncomputable def chainRow (h J : ℕ) (q : Fin N → ℕ → ℝ → Fin n → ℝ) (a : Fin N × Fin J) (x : ℝ)
    (i : Fin n) : ℝ :=
  (-1) ^ (a.2 : ℕ) * (x ^ (-(h : ℤ)) * ∑ m ∈ Finset.range J,
    ((m + (a.2 : ℕ)).choose a.2 : ℝ) * Real.log x ^ m * q a.1 (m + a.2) x i)

/-- The derivative of a row. -/
noncomputable def chainRow' (h J : ℕ) (q q' : Fin N → ℕ → ℝ → Fin n → ℝ) (a : Fin N × Fin J)
    (x : ℝ) (i : Fin n) : ℝ :=
  (-1) ^ (a.2 : ℕ) * (x ^ (-(h : ℤ)) * ∑ m ∈ Finset.range J,
    ((m + (a.2 : ℕ)).choose a.2 : ℝ) * Real.log x ^ m * (q' a.1 (m + a.2) x i +
      x⁻¹ * ((m + (a.2 : ℕ) + 1) * q a.1 (m + a.2 + 1) x i) - h * x⁻¹ * q a.1 (m + a.2) x i))

/-- The terms of a chain add up to the function without logarithm. -/
theorem sum_chain {J : ℕ} (hJ : 0 < J) {L : ℝ} {Q : ℕ → ℝ} (h0 : ∀ m, J ≤ m → Q m = 0) :
    ∑ j ∈ Finset.range J, L ^ j * ((-1) ^ j * ∑ m ∈ Finset.range J,
      ((m + j).choose j : ℝ) * L ^ m * Q (m + j)) = Q 0 := by
  have e1 : ∀ j ∈ Finset.range J, L ^ j * ((-1) ^ j * ∑ m ∈ Finset.range J,
      ((m + j).choose j : ℝ) * L ^ m * Q (m + j)) =
      ∑ m ∈ Finset.range J, if j ≤ m then (-1) ^ j * (m.choose j : ℝ) * (L ^ m * Q m) else 0 := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    have e2 : ∑ m ∈ Finset.range J, ((m + j).choose j : ℝ) * L ^ m * Q (m + j) =
        ∑ m ∈ Finset.range (J - j), ((m + j).choose j : ℝ) * L ^ m * Q (m + j) := by
      refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun m _ hm => ?_).symm
      rw [h0 _ (by have := Finset.mem_range.not.1 hm; omega), mul_zero]
    have e3 : ∑ m ∈ Finset.range J, (if j ≤ m then
        (-1) ^ j * (m.choose j : ℝ) * (L ^ m * Q m) else 0) =
        ∑ m ∈ Finset.range (J - j), (-1) ^ j * ((m + j).choose j : ℝ) *
          (L ^ (m + j) * Q (m + j)) := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_nbij' (fun m => m - j) (fun m => m + j) ?_ ?_ ?_ ?_ ?_)
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        omega
      · intro m hm
        simp only [Finset.mem_filter] at hm
        omega
      · intro m _
        simp
      · intro m hm
        simp only [Finset.mem_filter] at hm
        rw [Nat.sub_add_cancel hm.2]
    rw [e2, e3, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have e4 : ∀ m ∈ Finset.range J, ∑ j ∈ Finset.range J,
      (if j ≤ m then (-1) ^ j * (m.choose j : ℝ) * (L ^ m * Q m) else 0) =
      if m = 0 then Q 0 else 0 := by
    intro m hm
    have hm := Finset.mem_range.1 hm
    rw [← Finset.sum_filter, show (Finset.range J).filter (fun j => j ≤ m) =
      Finset.range (m + 1) by ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      ← Finset.sum_mul]
    have e5 : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) =
        if m = 0 then 1 else 0 := by
      exact_mod_cast Int.alternating_sum_range_choose (n := m)
    rw [e5]
    split_ifs with h
    · simp [h]
    · simp
  rw [Finset.sum_congr rfl e4]
  simp [hJ]

/-- The functions give the hypotheses `EndTerms`. -/
theorem ChainData.endTerms (H : ChainData A f₀ h J k q q' w κ b S C) (hJ : 0 < J) :
    EndTerms (fun x i l => x⁻¹ * A x i l) (fun x i => x ^ (-(h : ℤ)) * f₀ i)
      (chainRow h J q) (chainRow' h J q q') (fun a => k a.1) (fun a => a.2) w (fun _ => 0) κ
      (fun a => 1 / 2 - k a.1) 1 (fun a i => logFactor J * b a.1 i) C where
  weight := H.weight
  rate := H.rate
  order a h0 := by
    have h1 : (1 : ℝ) = 2 * k a.1 := by linarith
    have h2 : (1 : ℤ) = 2 * k a.1 := by exact_mod_cast h1
    omega
  rest := one_pos
  above a := by norm_num
  terms := by
    rintro ⟨c, j⟩ ⟨c', j'⟩ h1
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext (H.injective h1.1) (Fin.ext h1.2)
  growth x hx i := by
    rw [Nat.cast_zero, zero_mul, zero_add]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) (H.growth x hx i)
    have := hx.1
    rw [abs_mul, abs_of_pos (inv_pos.2 hx.1)]
    simp only [CharP.cast_eq_zero, sub_self, zpow_zero, mul_one]
    field_simp
  deriv a x hx i := by
    have h1 := hasDerivAt_sum_log (J := J) (Q := fun m x => q a.1 m x i)
      (Q' := fun m x => q' a.1 m x i) hx.1 a.2 (fun m => H.deriv a.1 m x hx i)
      fun m hm => H.zero a.1 m hm x i
    have h2 := (hasDerivAt_zpow (-(h : ℤ)) x (Or.inl hx.1.ne')).mul h1
    refine (h2.const_mul ((-1 : ℝ) ^ (a.2 : ℕ))).congr_deriv ?_
    rw [chainRow', zpow_sub_one₀ hx.1.ne']
    congr 1
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    push_cast
    have e : ∀ m, -(h : ℝ) * (x ^ (-(h : ℤ)) * x⁻¹) * (((m + (a.2 : ℕ)).choose a.2 : ℝ) *
        Real.log x ^ m * q a.1 (m + a.2) x i) = -(x ^ (-(h : ℤ)) *
          (((m + (a.2 : ℕ)).choose a.2 : ℝ) * Real.log x ^ m *
            (h * x⁻¹ * q a.1 (m + a.2) x i))) := fun m => by ring
    simp only [e, Finset.sum_neg_distrib]
    ring
  residual a x hx i := by
    have hx0 := hx.1
    have e1 : chainRow' h J q q' a x i + ∑ l, chainRow h J q a x l * (x⁻¹ * A x l i) =
        (-1) ^ (a.2 : ℕ) * (x ^ (-(h : ℤ)) * x⁻¹ * ∑ m ∈ Finset.range J,
          ((m + (a.2 : ℕ)).choose a.2 : ℝ) * Real.log x ^ m *
            (x * q' a.1 (m + a.2) x i - h * q a.1 (m + a.2) x i +
              (((m + a.2 : ℕ) : ℝ) + 1) * q a.1 (m + a.2 + 1) x i +
                ∑ l, q a.1 (m + a.2) x l * A x l i)) := by
      have e2 : ∑ l, chainRow h J q a x l * (x⁻¹ * A x l i) = (-1) ^ (a.2 : ℕ) *
          (x ^ (-(h : ℤ)) * x⁻¹ * ∑ m ∈ Finset.range J, ((m + (a.2 : ℕ)).choose a.2 : ℝ) *
            Real.log x ^ m * ∑ l, q a.1 (m + a.2) x l * A x l i) := by
        simp only [chainRow, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [e2, chainRow', ← mul_add]
      congr 1
      simp only [mul_assoc (x ^ (-(h : ℤ))) x⁻¹]
      rw [← mul_add]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      field_simp
      ring
    rw [e1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
      abs_of_pos (by positivity)]
    have h1 := sum_log_le (J := J) hx a.2 (R := fun m => x * q' a.1 m x i - h * q a.1 m x i +
        ((m : ℝ) + 1) * q a.1 (m + 1) x i + ∑ l, q a.1 m x l * A x l i)
      (fun m => H.residual a.1 m x hx i) fun m hm => by
        have e3 : q' a.1 m x i = 0 := by
          have h2 := H.deriv a.1 m x hx i
          have h3 : (fun x => q a.1 m x i) = fun _ => 0 := funext fun x => H.zero a.1 m hm x i
          rw [h3] at h2
          exact h2.unique (hasDerivAt_const x 0)
        simp [e3, H.zero a.1 m hm, H.zero a.1 (m + 1) (by omega)]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    have e4 : x ^ (κ + ((0 : ℕ) : ℝ) + (1 / 2 - k a.1) - 1) =
        x ^ (-(h : ℤ)) * x⁻¹ * (x ^ (κ + h + 1 - k a.1) * x ^ (-(1 / 2) : ℝ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_neg_one, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
        ← Real.rpow_add hx0]
      congr 1
      push_cast
      ring
    rw [e4]
    ring
  expand x hx i := by
    have hx0 := hx.1
    have e1 : ∑ a : Fin N × Fin J, x ^ k a.1 * Real.log x ^ (a.2 : ℕ) * chainRow h J q a x i =
        x ^ (-(h : ℤ)) * ∑ c, x ^ k c * q c 0 x i := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← sum_chain hJ (L := Real.log x) (Q := fun m => q c m x i)
        fun m hm => H.zero c m hm x i, Finset.mul_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
        (fun j : ℕ => x ^ (-(h : ℤ)) * (x ^ k c * (Real.log x ^ j *
            ((-1) ^ j * ∑ m ∈ Finset.range J,
          ((m + j).choose j : ℝ) * Real.log x ^ m * q c (m + j) x i))))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [chainRow]
      ring
    rw [e1, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (H.expand x hx i) (by positivity)).trans_eq ?_
    have e4 : x ^ (κ + ((0 : ℕ) : ℝ) + 1) = x ^ (-(h : ℤ)) * x ^ (κ + h + 1) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hx0]
      congr 1
      push_cast
      ring
    rw [e4]
    ring

/-- **The conditions at a singular end** for the rows of a chain. The solution `U` of the system
`x U' = A(x) U + x r` has the size `M` at `x = 1`, and `x ^ (-h) * ∑ i, f₀ i * U i` tends to `ζ`.
Then the functions `q c j` with `k c ≤ 0` at `x = 1` give the value `ζ` for `k c = 0`, `j = 0`,
and `0` otherwise. -/
theorem ChainData.conditions (H : ChainData A f₀ h J k q q' w κ b S C) {U r : ℝ → Fin n → ℝ}
    {M ρ τ ζ : ℝ} (hU : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i,
      HasDerivAt (fun x => U x i) (x⁻¹ * ∑ l, A x i l * U x l + r x i) x)
    (hr : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ i, |r x i| ≤ w i * (ρ * x ^ (τ - 1)))
    (h1 : ∀ i, |U 1 i| ≤ w i * M)
    (hf : Tendsto (fun x => x ^ (-(h : ℤ)) * ∑ i, f₀ i * U x i) (𝓝[>] 0) (𝓝 ζ))
        (hτ : ∀ c, h + 1 - k c ≤ τ)
    (c : Fin N) (hc : k c ≤ 0) {j : ℕ} (hj : j < J) :
    |∑ i, q c j 1 i * U 1 i - if k c = 0 ∧ j = 0 then ζ else 0| ≤
      2 * logFactor J * ((∑ i, b c i * w i) * (M + ρ) + (∑ i, S c i * w i) * ρ) := by
  have hJ : 0 < J := by omega
  have h01 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by simp
  have hτ1 : 1 ≤ τ := by
    have h2 := hτ c
    have h3 : (k c : ℝ) ≤ 0 := by exact_mod_cast hc
    have h4 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    linarith
  have hτ0 : 0 < κ + τ := by linarith [H.rate]
  have hl : 0 ≤ logFactor J := by rw [logFactor]; positivity
  have key := (H.endTerms hJ).conditions (Y := U) (r := r) (M := M) (ρ := ρ) (τ := τ) (ζ := ζ)
    (lam := fun a i => logFactor J * S a.1 i) hτ0 (fun a x hx i => ?_) (fun x hx i => ?_)
    (fun x hx i => ?_) h1 ?_ (c, ⟨j, hj⟩) hc
  · -- the row at `x = 1`
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
    · have h2 : ζ = 0 := by
        simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at hf
        exact tendsto_nhds_unique hf tendsto_const_nhds
      simp [h2]
    have hρ : 0 ≤ ρ := by
      have h2 := (abs_nonneg _).trans (hr 1 h01 i₀)
      rw [Real.one_rpow, mul_one] at h2
      exact nonneg_of_mul_nonneg_right h2 (H.weight i₀)
    have hM : 0 ≤ M := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h1 i₀)) (H.weight i₀)
    have e1 : ∀ i, chainRow h J q (c, ⟨j, hj⟩) 1 i = (-1) ^ j * q c j 1 i := by
      intro i
      rw [chainRow, one_zpow, one_mul]
      congr 1
      obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun m _ => by rw [Real.log_one]; simp]
      simp
    have hb : 0 ≤ ∑ i, b c i * w i := Finset.sum_nonneg fun i _ => by
      have h2 := (abs_nonneg _).trans (H.residual c j 1 h01 i)
      rw [Real.one_rpow, mul_one] at h2
      exact mul_nonneg h2 (H.weight i).le
    have hS : 0 ≤ ∑ i, S c i * w i := Finset.sum_nonneg fun i _ =>
      mul_nonneg ((abs_nonneg _).trans (H.bound c j 1 h01 i)) (H.weight i).le
    have hs : (1 : ℝ) / 2 ≤ 1 / 2 - k c := by
      have h3 : (k c : ℝ) ≤ 0 := by exact_mod_cast hc
      linarith
    have e2 : |∑ i, q c j 1 i * U 1 i - if k c = 0 ∧ j = 0 then ζ else 0| =
        |∑ i, chainRow h J q (c, ⟨j, hj⟩) 1 i * U 1 i - if k c = 0 ∧ j = 0 then ζ else 0| := by
      simp only [e1, mul_assoc, ← Finset.mul_sum]
      by_cases hj0 : j = 0
      · simp [hj0]
      · rw [ite_eq_right fun h => hj0 h.2, sub_zero, sub_zero, abs_mul]
        simp
    rw [e2]
    refine key.trans ?_
    rw [div_le_iff₀ (by linarith)]
    simp only [mul_assoc, ← Finset.mul_sum]
    have e3 : ρ / (κ + τ) ≤ ρ := div_le_self hρ (by linarith [H.rate])
    have e4 : (∑ i, b c i * w i) * (M + ρ / (κ + τ)) ≤ (∑ i, b c i * w i) * (M + ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) hb
    have e5 : 0 ≤ (∑ i, b c i * w i) * (M + ρ) + (∑ i, S c i * w i) * ρ := by positivity
    calc _ = logFactor J * ((∑ i, b c i * w i) * (M + ρ / (κ + τ)) + (∑ i, S c i * w i) * ρ) := by
          ring
      _ ≤ logFactor J * ((∑ i, b c i * w i) * (M + ρ) + (∑ i, S c i * w i) * ρ) :=
          mul_le_mul_of_nonneg_left (by linarith) hl
      _ = 2 * (logFactor J * ((∑ i, b c i * w i) * (M + ρ) + (∑ i, S c i * w i) * ρ)) *
            (1 / 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  · -- the bound of the rows
    have hx0 := hx.1
    have h2 := sum_log_le (J := J) hx a.2 (R := fun m => q a.1 m x i)
      (fun m => H.bound a.1 m x hx i) fun m hm => H.zero a.1 m hm x i
    rw [chainRow, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
      abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have hS : 0 ≤ S a.1 i := (abs_nonneg _).trans (H.bound a.1 0 x hx i)
    have e4 : x ^ (-(h : ℤ)) * x ^ (-(1 / 2) : ℝ) ≤ x ^ (((0 : ℕ) : ℝ) + (1 / 2 - k a.1) - τ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hx0]
      refine Real.rpow_le_rpow_of_exponent_ge hx0 hx.2 ?_
      push_cast
      linarith [hτ a.1]
    calc _ = logFactor J * S a.1 i * (x ^ (-(h : ℤ)) * x ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e4 (by positivity)
  · refine (hU x hx i).congr_deriv ?_
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  · simpa using hr x hx i
  · refine hf.congr fun x => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end

end QED.Quadrature
end
