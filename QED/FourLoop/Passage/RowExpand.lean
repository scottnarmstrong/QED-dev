/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowTable
public import QED.FourLoop.Passage.RowSingular
public import QED.FourLoop.Passage.RowRelations

/-!
# The coefficients of expansions at a rational point

* `tcoef_add`, `tcoef_mul`, `tcoef_deriv`: the coefficients of sums, products and derivatives;
* `tcoef_evp`: the coefficients of a polynomial in `b x - a` at the point `a / b`.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Packed

open Filter Topology Set Matrix QED.Quadrature.ComplexPanel

/-! ### Coefficients of expansions -/

variable {p : ℝ} {f g : ℝ → ℝ}

theorem tcoef_mul (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) (k : ℕ) :
    tcoef p k (fun x => f x * g x) =
      ∑ n ∈ Finset.range (k + 1), tcoef p (k - n) f * tcoef p n g := by
  rw [tcoef, iteratedDeriv_mul_eq hf hg (Nat.lt_succ_self k), Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h1 : n ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have h2 : (k.choose (k - n) : ℝ) * (k - n).factorial * n.factorial = k.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le k n)
    rw [Nat.sub_sub_self h1] at this
    exact_mod_cast this
  have h3 : ((k - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h4 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h5 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [ite_eq_left h1, tcoef, tcoef]
  field_simp
  linear_combination iteratedDeriv (k - n) f p * iteratedDeriv n g p * h2

theorem tcoef_add (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) (k : ℕ) :
    tcoef p k (fun x => f x + g x) = tcoef p k f + tcoef p k g := by
  rw [tcoef, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]; rfl

theorem tcoef_const (c : ℝ) (k : ℕ) : tcoef p k (fun _ => c) = if k = 0 then c else 0 := by
  rw [tcoef, iteratedDeriv_const]
  split_ifs with h
  · simp [h]
  · simp

theorem tcoef_div (f : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    tcoef p k (fun x => f x / c) = tcoef p k f / c := by
  rw [tcoef, tcoef, iteratedDeriv_div_const, div_right_comm]

theorem tcoef_deriv (k : ℕ) : tcoef p k (deriv f) = (k + 1 : ℕ) * tcoef p (k + 1) f := by
  rw [tcoef, tcoef, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  field_simp

variable {a : ℤ} {b : ℕ}

theorem tcoef_line (hp : (b : ℝ) * p = a) (k : ℕ) :
    tcoef p k (fun x => (b : ℝ) * x - a) = if k = 1 then (b : ℝ) else 0 := by
  rcases k with _ | k
  · simp [tcoef, hp]
  · have h1 : deriv (fun x : ℝ => (b : ℝ) * x - a) = fun _ => (b : ℝ) := by
      funext x
      simp
    have h2 := tcoef_deriv (p := p) (f := fun x : ℝ => (b : ℝ) * x - a) k
    rw [h1, tcoef_const] at h2
    have h3 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rcases k with _ | k
    · simpa using h2.symm
    · simpa using (mul_eq_zero.1 (by simpa using h2.symm)).resolve_left h3

theorem analyticAt_evp (l : List ℤ) : AnalyticAt ℝ (fun x => evp l ((b : ℝ) * x - a)) p := by
  induction l with
  | nil => exact analyticAt_const
  | cons c l ih =>
    exact analyticAt_const.add (((analyticAt_const.mul analyticAt_id).sub analyticAt_const).mul ih)

/-- The coefficients of a polynomial in `b x - a`. -/
theorem tcoef_evp (hp : (b : ℝ) * p = a) (l : List ℤ) (k : ℕ) :
    tcoef p k (fun x => evp l ((b : ℝ) * x - a)) = (b : ℝ) ^ k * l.getD k 0 := by
  induction l generalizing k with
  | nil =>
    have h1 : (fun x => evp [] ((b : ℝ) * x - a)) = fun _ => (0 : ℝ) := rfl
    rw [h1, tcoef_const]; simp
  | cons c l ih =>
    have h1 : AnalyticAt ℝ (fun x : ℝ => (b : ℝ) * x - a) p :=
      (analyticAt_const.mul analyticAt_id).sub analyticAt_const
    have h2 : (fun x => evp (c :: l) ((b : ℝ) * x - a)) =
        fun x => (c : ℝ) + ((b : ℝ) * x - a) * evp l ((b : ℝ) * x - a) := rfl
    rw [h2, tcoef_add (f := fun _ => (c : ℝ)) (g := fun x => ((b : ℝ) * x - a) *
      evp l ((b : ℝ) * x - a)) analyticAt_const (h1.mul (analyticAt_evp l)), tcoef_const,
      tcoef_mul h1 (analyticAt_evp l)]
    simp only [tcoef_line hp, ih]
    rcases k with _ | k
    · simp
    · rw [Finset.sum_eq_single_of_mem k (by simp) fun n hn hk => by
        rw [ite_eq_right (by have := Finset.mem_range.1 hn; omega), zero_mul]]
      simp only [Nat.add_sub_cancel_left, ite_true, Nat.succ_ne_zero, ite_false, zero_add,
        List.getD_cons_succ]
      ring

end QED.FourLoop.Passage.Packed
