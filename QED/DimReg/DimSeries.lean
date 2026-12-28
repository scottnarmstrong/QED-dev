/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Power series in the dimension with a bound for the coefficients

`SerLe r F M` says that `F h` is a power series in `h` for `|h| ≤ r` and that the sum of the
absolute values of its coefficients, times the powers of `r`, is at most `M`.

* `SerLe.add`, `SerLe.const_mul`, `SerLe.pow_mul`: the rules for sums and products;
* `SerLe.le`, `SerLe.sub_le`: bounds for the function and for its differences;
* `serLe_integral`: **the integral of `W U ^ (-h / 2)`** is such a series if the integrals of
  `|W| U ^ (r / 2)` and `|W| U ^ (-r / 2)` are finite.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace QED.DimReg

/-- **A power series with a bound** for the sum of the absolute values of its terms at `r`. -/
def SerLe (r : ℝ) (F : ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, (∀ s : Finset ℕ, ∑ i ∈ s, |f i| * r ^ i ≤ M) ∧
    ∀ h : ℝ, |h| ≤ r → HasSum (fun i => f i * h ^ i) (F h)

namespace SerLe

variable {r M M' : ℝ} {F G : ℝ → ℝ}

theorem nonneg (h : SerLe r F M) : 0 ≤ M := by
  obtain ⟨f, h1, -⟩ := h
  simpa using h1 ∅

theorem mono (h : SerLe r F M) (hM : M ≤ M') : SerLe r F M' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, fun s => (h1 s).trans hM, h2⟩

theorem congr (h : SerLe r F M) (hF : ∀ h, |h| ≤ r → F h = G h) : SerLe r G M := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, h1, fun h hh => hF h hh ▸ h2 h hh⟩

theorem zero (r : ℝ) : SerLe r (fun _ => 0) 0 :=
  ⟨0, fun s => by simp, fun h _ => by simp⟩

theorem add (h : SerLe r F M) (h' : SerLe r G M') (hr : 0 ≤ r) :
    SerLe r (fun h => F h + G h) (M + M') := by
  obtain ⟨f, h1, h2⟩ := h
  obtain ⟨g, h3, h4⟩ := h'
  refine ⟨fun i => f i + g i, fun s => ?_, fun h hh => ?_⟩
  · refine le_trans ?_ (add_le_add (h1 s) (h3 s))
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr i)
  · simpa only [add_mul] using (h2 h hh).add (h4 h hh)

theorem const_mul (h : SerLe r F M) (c : ℝ) : SerLe r (fun h => c * F h) (|c| * M) := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨fun i => c * f i, fun s => ?_, fun h hh => ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h1 s) (abs_nonneg c))
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [abs_mul, mul_assoc]
  · simpa only [mul_assoc] using (h2 h hh).mul_left c

/-- The product with the variable. -/
theorem mul_self (h : SerLe r F M) (hr : 0 ≤ r) : SerLe r (fun h => h * F h) (r * M) := by
  obtain ⟨f, h1, h2⟩ := h
  let g : ℕ → ℝ := fun i => Nat.casesOn i 0 f
  have hg0 : g 0 = 0 := rfl
  have hg (i : ℕ) : g (i + 1) = f i := rfl
  refine ⟨g, fun s => ?_, fun h hh => ?_⟩
  · have h3 : s ⊆ range ((s.sup id) + 1) := fun i hi =>
      mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hi))
    refine (sum_le_sum_of_subset_of_nonneg h3 fun i _ _ =>
      mul_nonneg (abs_nonneg _) (pow_nonneg hr i)).trans ?_
    rw [sum_range_succ']
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h1 (range (s.sup id))) hr)
    simp only [hg0, hg, abs_zero, zero_mul, add_zero, mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
  · rw [← hasSum_nat_add_iff' 1]
    have h4 := (h2 h hh).mul_left h
    simp only [sum_range_one, hg0, hg, zero_mul, sub_zero]
    refine h4.congr_fun fun i => ?_
    rw [pow_succ]
    ring

/-- The bound for the function. -/
theorem le (h : SerLe r F M) {x : ℝ} (hx : |x| ≤ r) : |F x| ≤ M := by
  obtain ⟨f, h1, h2⟩ := h
  refine le_of_tendsto ((h2 x hx).abs) (Filter.Eventually.of_forall fun s => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun i _ => ?_) (h1 s))
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx i) (abs_nonneg _)

/-- **The bound for the differences**, in the half of the interval. -/
theorem sub_le (h : SerLe r F M) (hr : 0 < r) {x y : ℝ} (hx : |x| ≤ r / 2) (hy : |y| ≤ r / 2) :
    |F x - F y| ≤ M / r * |x - y| := by
  obtain ⟨f, h1, h2⟩ := h
  have h3 (i : ℕ) : |x ^ i - y ^ i| ≤ r ^ i / r * |x - y| := by
    rcases i with _ | i
    · simp only [pow_zero, sub_self, abs_zero]
      positivity
    have h4 : (((i + 1 : ℕ) : ℝ)) * (r / 2) ^ i ≤ r ^ i := by
      have h5 : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self (n := i)
      calc _ ≤ 2 ^ i * (r / 2) ^ i := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = r ^ i := by rw [← mul_pow, mul_div_cancel₀ _ two_ne_zero]
    rw [pow_succ r, mul_div_cancel_right₀ _ hr.ne', ← geom_sum₂_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h4) (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← card_range (i + 1), ← nsmul_eq_mul, card_range]
    refine (sum_le_card_nsmul _ _ ((r / 2) ^ i) fun j hj => ?_).trans_eq (by rw [card_range])
    have h6 : j + (i + 1 - 1 - j) = i := by have := mem_range.1 hj; omega
    rw [abs_mul, abs_pow, abs_pow]
    calc _ ≤ (r / 2) ^ j * (r / 2) ^ (i + 1 - 1 - j) := mul_le_mul
          (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_le_pow_left₀ (abs_nonneg _) hy _)
          (by positivity) (by positivity)
      _ = _ := by rw [← pow_add, h6]
  have h7 := (h2 x (hx.trans (by linarith))).sub (h2 y (hy.trans (by linarith)))
  refine le_of_tendsto h7.abs (Filter.Eventually.of_forall fun s => ?_)
  calc _ ≤ ∑ i ∈ s, |f i| * r ^ i * (|x - y| / r) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [← mul_sub, abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((h3 i).trans_eq ?_) (abs_nonneg _)
        ring
    _ ≤ M * (|x - y| / r) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (h1 s) (by positivity)
    _ = _ := by ring

/-- The bound for one coefficient. -/
theorem exists_coeff (h : SerLe r F M) (hr : 0 < r) : ∃ f : ℕ → ℝ, (∀ i, |f i| ≤ M / r ^ i) ∧
    (∀ s : Finset ℕ, ∑ i ∈ s, |f i| * r ^ i ≤ M) ∧
      ∀ h : ℝ, |h| ≤ r → HasSum (fun i => f i * h ^ i) (F h) := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨f, fun i => ?_, h1, h2⟩
  rw [le_div_iff₀ (by positivity)]
  simpa using h1 {i}

end SerLe

/-! ### Integrals -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **The integral of `W U ^ (-h / 2)`** as a power series in `h`. -/
theorem serLe_integral {W U : α → ℝ} (hW : Measurable W) (hU : Measurable U)
    (hU0 : ∀ x, 0 < U x) {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (h : ∫⁻ x, ENNReal.ofReal (|W x| * U x ^ (r / 2)) ∂μ +
      ∫⁻ x, ENNReal.ofReal (|W x| * U x ^ (-(r / 2))) ∂μ ≤ ENNReal.ofReal M) :
    SerLe r (fun h => ∫ x, W x * U x ^ (-(h / 2)) ∂μ) M := by
  let T : ℕ → α → ℝ := fun i x => W x * ((-(Real.log (U x) / 2)) ^ i / i.factorial)
  have hTm (i : ℕ) : Measurable (T i) := by fun_prop
  have hexp (x : α) (h : ℝ) : HasSum (fun i => T i x * h ^ i) (W x * U x ^ (-(h / 2))) := by
    have h1 := NormedSpace.expSeries_div_hasSum_exp (-(Real.log (U x) / 2) * h)
    rw [← Real.exp_eq_exp_ℝ] at h1
    have h2 : U x ^ (-(h / 2)) = Real.exp (-(Real.log (U x) / 2) * h) := by
      rw [Real.rpow_def_of_pos (hU0 x)]
      congr 1
      ring
    rw [h2]
    refine (h1.mul_left (W x)).congr_fun fun i => ?_
    simp only [T, mul_pow]
    ring
  have hfin (s : Finset ℕ) (x : α) : ∑ i ∈ s, |T i x| * r ^ i ≤
      |W x| * U x ^ (r / 2) + |W x| * U x ^ (-(r / 2)) := by
    have h1 := NormedSpace.expSeries_div_hasSum_exp (|Real.log (U x) / 2| * r)
    rw [← Real.exp_eq_exp_ℝ] at h1
    have h2 := sum_le_hasSum s (fun i _ => by positivity) h1
    have h3 : Real.exp (|Real.log (U x) / 2| * r) ≤ U x ^ (r / 2) + U x ^ (-(r / 2)) := by
      rw [Real.rpow_def_of_pos (hU0 x), Real.rpow_def_of_pos (hU0 x)]
      rcases abs_cases (Real.log (U x) / 2) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4]
      · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 (le_of_eq ?_)) (Real.exp_pos _).le
        ring
      · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (le_of_eq ?_))
        ring
    rw [← mul_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg _))
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [T, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast, mul_pow]
    ring
  have hbd (s : Finset ℕ) :
      ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal (|T i x| * r ^ i) ∂μ ≤ ENNReal.ofReal M := by
    rw [← lintegral_finsetSum _ fun i _ => by fun_prop]
    refine le_trans (lintegral_mono fun x => ?_) ((lintegral_add_left (by fun_prop) _).trans_le h)
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity,
      ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hU0 x).le _))
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hU0 x).le _))]
    exact ENNReal.ofReal_le_ofReal (hfin s x)
  have hint (i : ℕ) (h : ℝ) (hh : |h| ≤ r) : Integrable (fun x => T i x * h ^ i) μ := by
    refine ⟨by fun_prop, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
      (((sum_singleton _ i).symm.trans_le (hbd {i})).trans_lt ENNReal.ofReal_lt_top)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg h) hh i) (abs_nonneg _))
  have hnorm (s : Finset ℕ) : ∑ i ∈ s, ∫ x, |T i x| * r ^ i ∂μ ≤ M := by
    rw [← ENNReal.ofReal_le_ofReal_iff hM, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      integral_nonneg fun x => by positivity]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (hbd s)
    refine ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall fun x => by
      positivity)
    have h1 := (hint i r (abs_of_nonneg hr).le).abs
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [abs_mul, abs_pow, abs_of_nonneg hr]
  refine ⟨fun i => ∫ x, T i x ∂μ, fun s => (sum_le_sum fun i _ => ?_).trans (hnorm s),
    fun h hh => ?_⟩
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (pow_nonneg hr i)
  · have h1 : HasSum (fun i => ∫ x, T i x * h ^ i ∂μ) (∫ x, ∑' i, T i x * h ^ i ∂μ) := by
      refine hasSum_integral_of_summable_integral_norm (fun i => hint i h hh)
        (summable_of_sum_le (c := M) (fun i => integral_nonneg fun x => norm_nonneg _) fun s => ?_)
      refine (sum_le_sum fun i _ => ?_).trans (hnorm s)
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) ?_
        (Filter.Eventually.of_forall fun x => ?_)
      · have h1 := (hint i r (abs_of_nonneg hr).le).abs
        refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [abs_mul, abs_pow, abs_of_nonneg hr]
      · simp only [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg h) hh i) (abs_nonneg _)
    simp only [integral_mul_const] at h1
    rwa [integral_congr_ae (Filter.Eventually.of_forall fun x => (hexp x h).tsum_eq)] at h1

/-- The integrals in `serLe_integral` converge. -/
theorem integrable_mul_rpow {W U : α → ℝ} (hW : Measurable W) (hU : Measurable U)
    (hU0 : ∀ x, 0 < U x) {r M h : ℝ} (hh : |h| ≤ r)
    (hM : ∫⁻ x, ENNReal.ofReal (|W x| * U x ^ (r / 2)) ∂μ +
      ∫⁻ x, ENNReal.ofReal (|W x| * U x ^ (-(r / 2))) ∂μ ≤ ENNReal.ofReal M) :
    Integrable (fun x => W x * U x ^ (-(h / 2))) μ := by
  refine ⟨by fun_prop, lt_of_le_of_lt (lintegral_mono fun x => ?_)
    ((lintegral_add_left (by fun_prop) _).trans_le hM |>.trans_lt ENNReal.ofReal_lt_top)⟩
  have h1 (y : ℝ) : 0 ≤ U x ^ y := Real.rpow_nonneg (hU0 x).le y
  obtain ⟨h2, h3⟩ := abs_le.1 hh
  rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h1 _),
    ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (h1 _)) (mul_nonneg (abs_nonneg _) (h1 _)),
    ← mul_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  rcases le_total 1 (U x) with h4 | h4
  · exact (Real.rpow_le_rpow_of_exponent_le h4 (by linarith)).trans
      (le_add_of_nonneg_right (h1 _))
  · exact (Real.rpow_le_rpow_of_exponent_ge (hU0 x) h4 (by linarith)).trans
      (le_add_of_nonneg_left (h1 _))

end QED.DimReg

end
