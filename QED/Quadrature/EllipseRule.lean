/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.EllipseSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadrature rules for functions holomorphic in an ellipse

A rule is a finite family of nodes `x i` in `[-1, 1]` with weights `w i`. Nothing is assumed about
their origin: `Rule` states how well the rule integrates the first `N` Chebyshev polynomials. For
the exact Gauss rule with `n` nodes, `N = 2 n` and the defects `η` are zero; for rounded nodes and
weights the defects are small numbers which can be computed from the rule.

* `integral_chebyshev`: the integrals of the Chebyshev polynomials.
* `rule_error`: the error on `[-1, 1]` for a function which is at most `B` on the boundary of the
  ellipse.
* `rule_error_interval`: the same on `[α, β]`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real
namespace QED.Quadrature.Ellipse
noncomputable section
open Polynomial (Chebyshev.T Chebyshev.U)

/-- The integral of the Chebyshev polynomial of index `n` over `[-1, 1]`. -/
def moment (n : ℕ) : ℚ := if n % 2 = 0 then 2 / (1 - (n : ℚ) ^ 2) else 0

theorem integral_chebyshev (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ n).eval x = moment n := by
  have sub : ∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ n).eval x =
      ∫ θ in (0 : ℝ)..π, Real.cos (n * θ) * Real.sin θ := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
      (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := fun x => (Chebyshev.T ℝ n).eval x)
      (fun θ _ => Real.hasDerivAt_cos θ) (by fun_prop) (by fun_prop)
    rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at h
    rw [← neg_eq_iff_eq_neg.mpr h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [Polynomial.Chebyshev.T_real_cos]
  rw [sub]
  have sine (k : ℤ) (hk : k ≠ 0) :
      ∫ θ in (0 : ℝ)..π, Real.sin (k * θ) = (1 - Real.cos (k * π)) / k := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hk', integral_sin]
    simp [div_eq_inv_mul]
  have split (θ : ℝ) : Real.cos (n * θ) * Real.sin θ =
      (Real.sin (((n + 1 : ℤ) : ℝ) * θ) - Real.sin (((n - 1 : ℤ) : ℝ) * θ)) / 2 := by
    push_cast
    rw [add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]; ring
  simp_rw [split]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sine _ (by omega)]
  have cosine (k : ℤ) : Real.cos (k * π) = (-1) ^ k := Real.cos_int_mul_pi k
  by_cases h1 : n = 1
  · subst h1
    rw [cosine]
    norm_num [moment]
  · rw [sine _ (by omega), cosine, cosine, zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num),
      zpow_natCast]
    have a : ((n : ℝ) + 1) ≠ 0 := by positivity
    have b : ((n : ℝ) - 1) ≠ 0 := fun h => h1 (by
      have : (n : ℝ) = 1 := by linarith
      exact_mod_cast this)
    have c : (1 - (n : ℝ) ^ 2) ≠ 0 := by
      rw [show (1 - (n : ℝ) ^ 2) = -((n + 1) * (n - 1)) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero a b)
    rw [moment]
    split_ifs with h
    · rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
      push_cast
      field_simp
      ring
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
      push_cast
      simp

/-- **A quadrature rule on `[-1, 1]` with its defects.** The weights have at most the total size
`W`, and the rule integrates the Chebyshev polynomial of index `n < N` with an error of at
most `η n`. -/
structure Rule {ι : Type*} (S : Finset ι) (x w : ι → ℝ) (N : ℕ) (η : ℕ → ℝ) (W : ℝ) : Prop where
  mem : ∀ i ∈ S, x i ∈ Icc (-1 : ℝ) 1
  weight : ∑ i ∈ S, |w i| ≤ W
  defect : ∀ n < N, |∑ i ∈ S, w i * (Chebyshev.T ℝ n).eval (x i) - moment n| ≤ η n

/-- The relative error of a rule for functions holomorphic in the ellipse with the parameter `ρ`. -/
def ruleError (ρ : ℝ) (N : ℕ) (η : ℕ → ℝ) (W : ℝ) : ℝ :=
  2 * (∑ n ∈ Finset.range N, ρ⁻¹ ^ n * η n + (W + 2) * (ρ⁻¹ ^ N / (1 - ρ⁻¹)))

variable {ι : Type*} {S : Finset ι} {x w : ι → ℝ} {N : ℕ} {η : ℕ → ℝ} {W ρ B : ℝ} {f : ℂ → ℂ}

theorem eval_abs_le (n : ℤ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(Chebyshev.T ℝ n).eval t| ≤ 1 :=
  Polynomial.Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr ht)

theorem eval_natAbs (n : ℤ) (t : ℝ) :
    (Chebyshev.T ℝ (n.natAbs : ℤ)).eval t = (Chebyshev.T ℝ n).eval t := by
  rcases Int.natAbs_eq n with h | h
  · rw [← h]
  · conv_rhs => rw [h, Polynomial.Chebyshev.T_neg]

/-- The defect of a rule on a Chebyshev polynomial, small for `n < N` and bounded for all `n`. -/
theorem Rule.defect_all (h : Rule S x w N η W) (n : ℤ) :
    |∑ i ∈ S, w i * (Chebyshev.T ℝ n).eval (x i) -
      ∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ n).eval t| ≤
        if n.natAbs < N then η n.natAbs else W + 2 := by
  split_ifs with hn
  · have := h.defect _ hn
    rw [← integral_chebyshev] at this
    simpa only [eval_natAbs] using this
  · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i hi => ?_)
        h.weight)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (eval_abs_le n (h.mem i hi))
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
        (f := fun t => (Chebyshev.T ℝ n).eval t) (C := 1) fun t ht => by
          rw [uIoc_of_le (by norm_num)] at ht
          exact eval_abs_le n ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs] at this
      refine this.trans (by norm_num)

/-- The sum of the defects against the coefficients of the Chebyshev series. -/
theorem defect_sum (hρ : 1 < ρ) (hW : 0 ≤ W) (hη : ∀ n < N, 0 ≤ η n) :
    ∃ s ≤ ruleError ρ N η W, HasSum (fun n : ℤ =>
      ρ⁻¹ ^ n.natAbs * if n.natAbs < N then η n.natAbs else W + 2) s := by
  have h₀ : 0 < ρ⁻¹ := by positivity
  have h₁ : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  set e : ℕ → ℝ := fun n => ρ⁻¹ ^ n * if n < N then η n else W + 2 with he
  set A := ∑ n ∈ Finset.range N, ρ⁻¹ ^ n * η n + (W + 2) * (ρ⁻¹ ^ N / (1 - ρ⁻¹)) with hA
  have t : HasSum (fun n => e (n + N)) ((W + 2) * (ρ⁻¹ ^ N / (1 - ρ⁻¹))) := by
    have := (hasSum_geometric_of_lt_one h₀.le h₁).mul_left ((W + 2) * ρ⁻¹ ^ N)
    rw [mul_assoc, ← div_eq_mul_inv] at this
    refine this.congr_fun fun n => ?_
    simp only [he, Nat.not_lt.mpr (Nat.le_add_left N n), ite_false, pow_add]
    ring
  have s : HasSum e A := by
    have := (hasSum_nat_add_iff N).mp t
    rw [add_comm] at this
    convert this using 1
    rw [hA]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [he, Finset.mem_range.mp hn]
  have s' : HasSum (fun n => e (n + 1)) (A - e 0) := by
    have := (hasSum_nat_add_iff' 1).mpr s
    simpa using this
  refine ⟨A + (A - e 0), ?_, HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ => ρ⁻¹ ^ n.natAbs * if n.natAbs < N then η n.natAbs else W + 2)
    (by simpa [he] using s) (s'.congr_fun fun n => ?_)⟩
  · have : 0 ≤ e 0 := by
      by_cases hN : 0 < N
      · simpa [he, hN] using hη 0 hN
      · simpa [he, hN] using by linarith
    rw [ruleError, ← hA]; linarith
  · have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    simp only [this, he]

/-- **The error of a rule on `[-1, 1]`** for a function which is holomorphic in the ellipse with
the parameter `ρ`, continuous up to the boundary, and at most `B` on its boundary. -/
theorem rule_error (h : Rule S x w N η W) (hρ : 1 < ρ) (hf : Holomorphic f ρ)
    (hB : ∀ z : ℂ, ‖z‖ = ρ → ‖f (joukowski z)‖ ≤ B) :
    ‖∑ i ∈ S, (w i : ℂ) * f (x i) - ∫ t in (-1 : ℝ)..1, f t‖ ≤ B * ruleError ρ N η W := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB ρ (by simp [abs_of_pos (by linarith : 0 < ρ)]))
  have hW : 0 ≤ W := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans h.weight
  obtain ⟨c, hc, hs⟩ := chebyshev_series hρ hf hB
  have h₀ : 0 < ρ⁻¹ := by positivity
  have h₁ : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have geometric := (hasSum_natAbs h₀.le h₁).summable.mul_left B
  set T : ℤ → ℝ → ℝ := fun n t => (Chebyshev.T ℝ n).eval t with hT
  have cT (n : ℤ) : Continuous (T n) := (Chebyshev.T ℝ n).continuous
  have interval : HasSum (fun n : ℤ => c n * ((∫ t in (-1 : ℝ)..1, T n t : ℝ) : ℂ))
      (∫ t in (-1 : ℝ)..1, f t) := by
    have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := -1) (b := 1) (F := fun (n : ℤ) (t : ℝ) => c n * (T n t : ℂ)) (f := fun t : ℝ => f t)
      (fun n _ => B * ρ⁻¹ ^ n.natAbs)
      (fun n => (continuous_const.mul
        (Complex.continuous_ofReal.comp (cT n))).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun t ht => ?_)
      (Filter.Eventually.of_forall fun t _ => geometric)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t ht => ?_)
    · refine key.congr_fun fun n => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    · rw [uIoc_of_le (by norm_num)] at ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg _) (eval_abs_le n ⟨ht.1.le, ht.2⟩)).trans (hc n)
    · rw [uIoc_of_le (by norm_num)] at ht
      exact hs t ⟨ht.1.le, ht.2⟩
  have nodes : HasSum (fun n : ℤ => ∑ i ∈ S, (w i : ℂ) * (c n * (T n (x i) : ℂ)))
      (∑ i ∈ S, (w i : ℂ) * f (x i)) :=
    hasSum_sum fun i hi => (hs (x i) (h.mem i hi)).mul_left _
  obtain ⟨s, hs₁, hs₂⟩ := defect_sum (W := W) hρ hW
    fun n hn => (abs_nonneg _).trans (h.defect n hn)
  have total := nodes.sub interval
  rw [← total.tsum_eq]
  refine (tsum_of_norm_bounded (hs₂.mul_left B) fun n => ?_).trans
    (mul_le_mul_of_nonneg_left hs₁ hB₀)
  have e : ∑ i ∈ S, (w i : ℂ) * (c n * (T n (x i) : ℂ)) -
      c n * ((∫ t in (-1 : ℝ)..1, T n t : ℝ) : ℂ) =
        c n * ((∑ i ∈ S, w i * T n (x i) - ∫ t in (-1 : ℝ)..1, T n t : ℝ) : ℂ) := by
    push_cast
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul (hc n) (h.defect_all n) (abs_nonneg _) (by positivity)

/-- The point of `[α, β]` which belongs to the point `z` of `[-1, 1]`. -/
def affine (α β : ℝ) (z : ℂ) : ℂ := (α + β) / 2 + (β - α) / 2 * z

theorem affine_ofReal (α β t : ℝ) :
    affine α β t = (((α + β) / 2 + (β - α) / 2 * t : ℝ) : ℂ) := by
  rw [affine]; push_cast; ring

theorem affine_mem {α β t : ℝ} (h : α ≤ β) (ht : t ∈ Icc (-1 : ℝ) 1) :
    (α + β) / 2 + (β - α) / 2 * t ∈ Icc α β := by
  constructor <;> nlinarith [ht.1, ht.2]

/-- **The error of a rule on `[α, β]`** for a function which is holomorphic in the ellipse about
`[α, β]`, continuous up to the boundary, and at most `B` on its boundary. -/
theorem rule_error_interval (h : Rule S x w N η W) (hρ : 1 < ρ) {α β : ℝ} (hαβ : α ≤ β)
    (hf : Holomorphic (fun z => f (affine α β z)) ρ)
    (hB : ∀ z : ℂ, ‖z‖ = ρ → ‖f (affine α β (joukowski z))‖ ≤ B) :
    ‖∑ i ∈ S, (((β - α) / 2 * w i : ℝ) : ℂ) *
        f (((α + β) / 2 + (β - α) / 2 * x i : ℝ) : ℂ) - ∫ t in α..β, f t‖ ≤
      (β - α) / 2 * (B * ruleError ρ N η W) := by
  have key := rule_error (f := fun z => f (affine α β z)) h hρ hf hB
  have e : ∫ t in α..β, f t = (((β - α) / 2 : ℝ) : ℂ) * ∫ t in (-1 : ℝ)..1, f (affine α β t) := by
    simp_rw [affine_ofReal]
    have := intervalIntegral.smul_integral_comp_add_mul (a := -1) (b := 1)
      (fun t : ℝ => f t) ((β - α) / 2) ((α + β) / 2)
    rw [Complex.real_smul] at this
    rw [this]
    congr 1 <;> ring
  have e' : ∑ i ∈ S, (((β - α) / 2 * w i : ℝ) : ℂ) *
      f (((α + β) / 2 + (β - α) / 2 * x i : ℝ) : ℂ) =
        (((β - α) / 2 : ℝ) : ℂ) * ∑ i ∈ S, (w i : ℂ) * f (affine α β (x i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [affine_ofReal]; push_cast; ring
  have hl : 0 ≤ (β - α) / 2 := by linarith
  rw [e, e', ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left key hl

/-- For a rule without defects and with the weight `2`, for example the exact Gauss rule with
`N = 2 n`, the error on `[α, β]` is at most the length times `B` times
`4 ρ ^ (-N) / (1 - 1 / ρ)`. -/
theorem exact_ruleError : ruleError ρ N (fun _ => 0) 2 = 2 * (4 * ρ⁻¹ ^ N / (1 - ρ⁻¹)) := by
  simp [ruleError]; ring

end
end QED.Quadrature.Ellipse
end
