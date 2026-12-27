/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Statement
public import QED.FourLoop.SetOneD.Num.Ends
public import QED.Quadrature.RegularEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The leading terms at `y = 0`

* `Input G V`: the thirty functions `G` belong to the function `V` of `s`: they solve the system in
  `y`, the function 0 is `V` times a polynomial, and the function 29 is the primitive of
  the integrand times a polynomial.
* `HasSeries.remainder`: the remainder of a power series after `n` terms.
* `first_terms`: the function 0 at `y = x / 32` up to `O(x ^ 21)`, from nine coefficients of the
  power series of `V`.
* `last_terms`: the function 29 is `O(x ^ 4)`.
-/

@[expose] public section

open Set Filter Topology Asymptotics MeasureTheory
namespace QED.FourLoop.QuenchedLoop.Num
noncomputable section
open QED.Quadrature.Residual (lval lval_cons lval_nil plus times raised same same_sound lval_plus
  lval_times lval_raised lval_range)
open QED.Quadrature.RegularEnd (term)
open QED.TwoLoop.UnitVPLink (photonVar)
open QED.FourLoop.QuenchedLoop.Copies

/-- The factor of the function 0. -/
def firstFactor (y : ℝ) : ℝ := y ^ 4 * (1 - y) ^ 2 * (y ^ 2 - y + 1) * (2 - y) ^ 2
/-- The factor of the function 29. -/
def lastFactor (y : ℝ) : ℝ := y ^ 3 * (2 - y)

/-- The primitive of the integrand. -/
def primitive (V : ℝ → ℝ) (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, (1 - t) * V (photonVar t)

/-- **The thirty functions `G` belong to the function `V`.** -/
structure Input (G : ℝ → Fin 30 → ℝ) (V : ℝ → ℝ) : Prop where
  sol : IsSol G
  first : ∀ y ∈ Ioo (0 : ℝ) 1, G y 0 = firstFactor y * V (photonVar y)
  last : ∀ y ∈ Ioo (0 : ℝ) 1, G y 29 = lastFactor y * primitive V y
  growth : Growth V

/-! ### The integrand -/

/-- The integrand is bounded. -/
theorem weighted_bound {V : ℝ → ℝ} (h : Growth V) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ Ioo (0 : ℝ) 1, |(1 - y) * V (photonVar y)| ≤ C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg _, fun y hy => ?_⟩
  have h0 : 0 < 1 - y := sub_pos.mpr hy.2
  have h1 := (hC _ (photonVar_pos hy)).2.1
  have h2 : (1 - y) * √(photonVar y) ≤ 1 := by
    have e : photonVar y = (y / (1 - y)) ^ 2 * (1 - y) := by unfold photonVar; field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hy.1 h0).le, ← mul_assoc,
      mul_div_cancel₀ _ h0.ne']
    exact (mul_le_of_le_one_right hy.1.le (Real.sqrt_le_one.mpr (by linarith [hy.1]))).trans
      hy.2.le
  rw [abs_mul, abs_of_pos h0]
  calc _ ≤ (1 - y) * (|C| * √(photonVar y)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) h0.le
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
    _ = |C| * ((1 - y) * √(photonVar y)) := by ring
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    _ = |C| := mul_one _

/-- A piece of the integral is at most a constant times its length. -/
theorem primitive_piece {V : ℝ → ℝ} (h : Growth V) : ∃ C, 0 ≤ C ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    b ≤ 1 → |∫ t in a..b, (1 - t) * V (photonVar t)| ≤ C * (b - a) := by
  obtain ⟨C, hC, hb⟩ := weighted_bound h
  refine ⟨C, hC, fun a b ha hab hb' => ?_⟩
  have key := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b) (C := C)
    (f := fun t => (1 - t) * V (photonVar t)) ?_
  · rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at key
  · have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h1] with t ht hx
    rw [uIoc_of_le hab] at hx
    exact hb t ⟨ha.trans_lt hx.1, lt_of_le_of_ne (hx.2.trans hb') ht⟩

/-! ### The remainder of the power series -/

theorem HasSeries.remainder {f : ℝ → ℝ} {u : ℕ → ℝ} (h : HasSeries f u) (n : ℕ) :
    ∃ C, ∀ᶠ s in 𝓝[>] (0 : ℝ), |f s - ∑ k ∈ Finset.range n, u k * s ^ k| ≤ C * s ^ n := by
  obtain ⟨ρ, hρ, hs⟩ := h
  have h₁ : 0 < ρ / 2 := by positivity
  obtain ⟨B, hB⟩ := ((hs (ρ / 2) h₁ (by linarith)).summable.tendsto_atTop_zero.norm).bddAbove_range
  have hB' (k : ℕ) : |u k * (ρ / 2) ^ k| ≤ B := hB ⟨k, rfl⟩
  refine ⟨B * 2 / (ρ / 2) ^ n, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρ / 4 by positivity)] with s hx
  have h₂ := (hasSum_nat_add_iff' n).mpr (hs s hx.1 (by linarith [hx.2]))
  have h₃ := hasSum_geometric_two.mul_left (B * (s / (ρ / 2)) ^ n)
  have h₄ := h₂.norm_le_of_bounded h₃ fun k => ?_
  · refine h₄.trans (le_of_eq ?_)
    rw [div_pow]; ring
  · have q₀ : 0 ≤ s / (ρ / 2) := div_nonneg hx.1.le h₁.le
    have q₁ : s / (ρ / 2) ≤ 1 / 2 := by rw [div_le_iff₀ h₁]; linarith [hx.2]
    have e : u (k + n) * s ^ (k + n) =
        u (k + n) * (ρ / 2) ^ (k + n) * ((s / (ρ / 2)) ^ n * (s / (ρ / 2)) ^ k) := by
      rw [← pow_add, add_comm n k, mul_assoc, ← mul_pow, mul_div_cancel₀ _ h₁.ne']
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (s / (ρ / 2)) ^ n * (s / (ρ / 2)) ^ k), mul_assoc]
    exact mul_le_mul (hB' _) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q₀ q₁ k)
      (pow_nonneg q₀ n)) (by positivity) ((abs_nonneg _).trans (hB' 0))

/-! ### The function 0 -/

/-- The first coefficients of the powers of `s`, times the factor of the function 0, in `y`. -/
def powerList : List (List ℤ) :=
    [[0, 0, 0, 0, 4, -16, 29, -31, 20, -7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
    4, -12, 17, -14, 6, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 4, -8, 9, -5, 1,
    0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4, 5, 0, 1, 1, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 5, 5, 6, 7, 8, 9, 10], [0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 4, 4, 9, 14, 20, 27, 35], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
    8, 17, 31, 51], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 12, 29], [0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]]

/-- The remainders, divided by `y ^ 21` and multiplied by the powers of `1 - y`. -/
def powerRest : List (List ℤ) :=
    [[], [0], [0, 0], [1, -2, 1], [11, -32, 31, -10], [44, -166, 235, -148, 35], [78, -355, 649,
    -596, 275, -51], [60, -309, 672, -790, 529, -191, 29], [16, -83, 193, -260, 217, -111, 32,
    -4]]

/-- A power of a polynomial. -/
def powerOf (l : List ℤ) (n : ℕ) : List ℤ := Nat.rec [1] (fun _ a => times l a) n

theorem lval_powerOf (l : List ℤ) (y : ℝ) : ∀ n, lval (powerOf l n) y = lval l y ^ n
  | 0 => by simp [powerOf]
  | n + 1 => by
    have h : powerOf l (n + 1) = times l (powerOf l n) := rfl
    rw [h, lval_times, lval_powerOf l y n, pow_succ']

/-- The polynomial `firstFactor`, divided by `y ^ 4`. -/
def firstList : List ℤ := times (powerOf [1, -1] 2) (times [1, -1, 1] (powerOf [2, -1] 2))

theorem power_test : ∀ k : Fin 9, same 1 1
    (plus (times (powerOf [1, -1] k) (powerList.getD k [])) (raised 21 (powerRest.getD k [])))
    (raised (4 + 2 * k) firstList) = true := by decide +kernel

theorem power_length : ∀ k : Fin 9, (powerList.getD k []).length ≤ 21 := by decide +kernel

/-- **A power of `s` times the factor**, up to `y ^ 21`. -/
theorem power_eq {y : ℝ} (hy : y < 1) (k : Fin 9) : firstFactor y * photonVar y ^ (k : ℕ) =
    lval (powerList.getD k []) y + y ^ 21 * (lval (powerRest.getD k []) y / (1 - y) ^ (k : ℕ)) := by
  have h₀ : (1 - y) ≠ 0 := (sub_pos.mpr hy).ne'
  have h := same_sound (power_test k) y
  rw [lval_plus, lval_times, lval_raised, lval_raised, lval_powerOf] at h
  have e₁ : lval [1, -1] y = 1 - y := by simp; ring
  have e₂ : lval firstList y = (1 - y) ^ 2 * (y ^ 2 - y + 1) * (2 - y) ^ 2 := by
    rw [firstList, lval_times, lval_times, lval_powerOf, lval_powerOf, e₁]
    simp only [lval_cons, lval_nil]; push_cast; ring
  rw [e₁, e₂] at h
  push_cast at h
  rw [photonVar, firstFactor, div_pow, ← mul_right_inj' (pow_ne_zero (k : ℕ) h₀)]
  field_simp
  rw [pow_add, pow_mul] at h
  linear_combination -h

/-- The coefficient of `y ^ j` in the function 0. -/
def firstCoef (u : ℕ → ℝ) (j : Fin 21) : ℝ :=
  ∑ k : Fin 9, u k * ((powerList.getD k []).getD j 0 : ℝ)

theorem first_sum (u : ℕ → ℝ) (y : ℝ) : ∑ j : Fin 21, firstCoef u j * y ^ (j : ℕ) =
    ∑ k : Fin 9, u k * lval (powerList.getD k []) y := by
  simp only [firstCoef, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lval_range y _ 21 (power_length k), Finset.sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The function `y ^ 21`. -/
theorem first_rest {V : ℝ → ℝ} {u : ℕ → ℝ} (h : HasSeries V u) :
    (fun y => firstFactor y * V (photonVar y) - ∑ j : Fin 21, firstCoef u j * y ^ (j : ℕ))
      =O[𝓝[>] 0] fun y : ℝ => y ^ 21 := by
  obtain ⟨C, hC⟩ := h.remainder 9
  have t₀ : ContinuousAt photonVar 0 := by
    unfold photonVar
    exact (continuousAt_id.pow 2).div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have near : ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have t₁ : Tendsto photonVar (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, near.mono fun y hy => photonVar_pos hy⟩
    have := t₀.tendsto
    rw [show photonVar 0 = 0 by simp [photonVar]] at this
    exact this.mono_left nhdsWithin_le_nhds
  have b₁ : (fun y => firstFactor y * (V (photonVar y) -
      ∑ k ∈ Finset.range 9, u k * photonVar y ^ k)) =O[𝓝[>] 0] fun y : ℝ => y ^ 21 := by
    have r₁ : (fun y => V (photonVar y) - ∑ k ∈ Finset.range 9, u k * photonVar y ^ k)
        =O[𝓝[>] 0] fun y => photonVar y ^ 9 := by
      refine IsBigO.of_bound C ?_
      filter_upwards [t₁.eventually hC, near] with y h₁ h₂
      rwa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (photonVar_pos h₂).le 9)]
    have r₂ := (isBigO_refl firstFactor (𝓝[>] 0)).mul r₁
    refine r₂.trans ?_
    have c : ContinuousAt (fun y : ℝ => y * ((1 - y) ^ 2 * (y ^ 2 - y + 1) * (2 - y) ^ 2) /
        (1 - y) ^ 9) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have r₃ := (isBigO_refl (fun y : ℝ => y ^ 21) (𝓝[>] 0)).mul
      ((c.isBigO_one ℝ).mono nhdsWithin_le_nhds)
    simp only [mul_one] at r₃
    refine r₃.congr' ?_ .rfl
    filter_upwards [near] with y hy
    have : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
    rw [firstFactor, photonVar]; field_simp
  have b₂ (k : Fin 9) : (fun y => u k * (y ^ 21 * (lval (powerRest.getD k []) y /
      (1 - y) ^ (k : ℕ)))) =O[𝓝[>] 0] fun y : ℝ => y ^ 21 := by
    refine IsBigO.const_mul_left ?_ _
    have c : ContinuousAt (fun y : ℝ => lval (powerRest.getD k []) y / (1 - y) ^ (k : ℕ)) 0 := by
      refine ContinuousAt.div ?_ (by fun_prop) (by norm_num)
      have e : lval (powerRest.getD k []) = _ :=
        funext fun y => lval_range y _ _ le_rfl
      rw [e]
      fun_prop
    have r₃ := (isBigO_refl (fun y : ℝ => y ^ 21) (𝓝[>] 0)).mul
      ((c.isBigO_one ℝ).mono nhdsWithin_le_nhds)
    simpa only [mul_one] using r₃
  refine (b₁.add (IsBigO.sum fun k (_ : k ∈ Finset.univ) => b₂ k)).congr' ?_ .rfl
  filter_upwards [near] with y hy
  rw [first_sum, mul_sub, Finset.sum_range, Finset.mul_sum, Finset.sum_apply, sub_add,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := power_eq hy.2 k
  linear_combination u k * this

/-- The exponents of the terms. -/
def firstTerm (j : Fin 21) : ℝ × ℕ := (((j : ℕ) : ℝ), 0)

theorem scaled_nhds : Tendsto (endVar 0 1 5) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : ContinuousAt (endVar 0 1 5) 0 := by unfold endVar; fun_prop
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := h.tendsto
    rw [show endVar 0 1 5 0 = 0 by simp [endVar]] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have : (0 : ℝ) < x := hx
    simp [endVar, this]

/-- **The function 0** at `y = x / 32`, up to `O(x ^ 21)`. -/
theorem first_terms {G : ℝ → Fin 30 → ℝ} {V : ℝ → ℝ} {u : ℕ → ℝ} (hG : Input G V)
    (h : HasSeries V u) : ∃ C, ∀ᶠ x in 𝓝[>] (0 : ℝ),
    |G (endVar 0 1 5 x) 0 - ∑ j, firstCoef u j / 32 ^ (j : ℕ) * term (firstTerm j) x| ≤
      C * x ^ (21 : ℝ) := by
  obtain ⟨C, hC⟩ := (first_rest h).bound
  refine ⟨C / 32 ^ 21, ?_⟩
  filter_upwards [scaled_nhds.eventually hC, scaled_nhds.eventually (Ioo_mem_nhdsGT one_pos),
    self_mem_nhdsWithin] with x h₁ h₂ h₃
  have h₃ : 0 < x := h₃
  have e : endVar 0 1 5 x = x / 32 := by norm_num [endVar]
  rw [hG.first _ h₂]
  have e₁ : ∑ j, firstCoef u j / 32 ^ (j : ℕ) * term (firstTerm j) x =
      ∑ j : Fin 21, firstCoef u j * endVar 0 1 5 x ^ (j : ℕ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [term, firstTerm, pow_zero, mul_one, Real.rpow_natCast, e, div_pow]
    ring
  rw [e₁]
  refine h₁.trans (le_of_eq ?_)
  rw [Real.norm_of_nonneg (pow_nonneg h₂.1.le _), e, div_pow]
  rw [show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- **The function 29** at `y = x / 32` is `O(x ^ 4)`. -/
theorem last_terms {G : ℝ → Fin 30 → ℝ} {V : ℝ → ℝ} (hG : Input G V) : ∃ C,
    ∀ᶠ x in 𝓝[>] (0 : ℝ), |G (endVar 0 1 5 x) 29| ≤ C * x ^ (4 : ℝ) := by
  obtain ⟨C, hC, hp⟩ := primitive_piece hG.growth
  refine ⟨2 * C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  have e : endVar 0 1 5 x = x / 32 := by norm_num [endVar]
  have hy : x / 32 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h₁ := hp 0 (x / 32) le_rfl hy.1.le hy.2.le
  rw [e, hG.last _ hy, abs_mul, lastFactor, abs_of_nonneg (mul_nonneg (pow_nonneg hy.1.le 3)
    (by linarith [hy.2]))]
  have h₂ : (x / 32) ^ 3 * (2 - x / 32) ≤ x ^ 3 * 2 :=
    mul_le_mul (pow_le_pow_left₀ hy.1.le (by linarith [hx.1]) 3) (by linarith [hy.1])
      (by linarith [hy.2]) (pow_nonneg hx.1.le 3)
  have h₃ : |primitive V (x / 32)| ≤ C * x := by
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hC)
    linarith [hx.1]
  calc _ ≤ x ^ 3 * 2 * (C * x) := mul_le_mul h₂ h₃ (abs_nonneg _)
        (mul_nonneg (pow_nonneg hx.1.le 3) (by norm_num))
    _ = _ := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

end
end QED.FourLoop.QuenchedLoop.Num
end
