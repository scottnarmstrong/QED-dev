/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.Row
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The start at infinity from finite checks

On the last leg the row is given by polynomials `W s`. One function `s₀`, the start function, is
known exactly: it is `c₀ / x ^ m`. For the other functions only bounds `C x ^ (-θ s)` are known,
with constants that need not be explicit. The product of the row and the functions has a limit if

* the polynomial of the start function has at most the degree `m`: its coefficient at `x ^ m` gives
  the limit;
* the polynomial of each other function is zero, or its degree is smaller than `θ s`.

The second condition is a finite check. If `s` is a higher order in `d - 4` of the start function,
then the function is a polynomial in `log x` divided by `x ^ m`, and `θ s` can be any number below
`m`. So the condition says that the coefficient at `x ^ m` is exactly zero there: the row has the
weight zero at infinity on the higher orders of the start function, and their constants, for
example the constant of Euler and Mascheroni and `ζ(2)`, do not enter.

* `tendsto_start_of_growth`: the statement for rows with a bound for their growth;
* `tendsto_start_of_degree`: the statement for polynomials.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Matrix Polynomial

variable {ι : Type*} [Fintype ι] {G : ℝ → ι → ℝ}

/-- **The start at infinity.** The entry of the start function `s₀` gives the limit. The entries of
the other functions grow at most like `x ^ n s`, and the functions decay at least like
`x ^ (-θ s)` with `n s < θ s`. -/
theorem tendsto_start_of_growth {lam : ℝ → ι → ℝ} {s₀ : ι} {n θ : ι → ℝ} {c : ℝ}
    (h0 : Tendsto (fun x => lam x s₀ * G x s₀) atTop (𝓝 c))
    (hG : ∀ s, s ≠ s₀ → ∃ C, ∀ᶠ x in atTop, |G x s| ≤ C * x ^ (-θ s))
    (hl : ∀ s, s ≠ s₀ → ∃ C, ∀ᶠ x in atTop, |lam x s| ≤ C * x ^ n s)
    (hn : ∀ s, s ≠ s₀ → n s < θ s) :
    Tendsto (fun x => lam x ⬝ᵥ G x) atTop (𝓝 c) := by
  classical
  have h1 (s : ι) (hs : s ∈ Finset.univ.erase s₀) :
      Tendsto (fun x => lam x s * G x s) atTop (𝓝 0) := by
    have hs := Finset.ne_of_mem_erase hs
    obtain ⟨C, hC⟩ := hG s hs
    obtain ⟨C', hC'⟩ := hl s hs
    have h2 := (tendsto_rpow_neg_atTop (sub_pos.2 (hn s hs))).const_mul (C' * C)
    rw [mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hC, hC', eventually_gt_atTop 0] with x h3 h4 h5
    rw [Real.norm_eq_abs, abs_mul]
    calc |lam x s| * |G x s| ≤ (C' * x ^ n s) * (C * x ^ (-θ s)) :=
          mul_le_mul h4 h3 (abs_nonneg _) ((abs_nonneg _).trans h4)
      _ = C' * C * x ^ (-(θ s - n s)) := by
          rw [show -(θ s - n s) = n s + -θ s by ring, Real.rpow_add h5]
          ring
  have h3 := h0.add (tendsto_finsetSum _ h1)
  rw [Finset.sum_const_zero, add_zero] at h3
  exact h3.congr fun x => Finset.add_sum_erase _ (fun s => lam x s * G x s) (Finset.mem_univ s₀)

/-- A polynomial grows at most like a power with its degree. -/
theorem exists_eval_le (p : ℝ[X]) : ∃ C, ∀ᶠ x in atTop, |p.eval x| ≤ C * x ^ (p.natDegree : ℝ) := by
  have h := isBigO_atTop_of_degree_le (P := p) (Q := X ^ p.natDegree) (by
    rw [degree_X_pow]
    exact degree_le_natDegree)
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 0] with x h1 h2
  rwa [eval_pow, eval_X, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h2 _),
    ← Real.rpow_natCast] at h1

/-- **The start at infinity from finite checks**: the degrees of the polynomials of the last leg.
For a higher order `s` of the start function `hW` says that the weight at infinity is zero. -/
theorem tendsto_start_of_degree {W : ι → ℝ[X]} {s₀ : ι} {m : ℕ} {c₀ : ℝ} {θ : ι → ℝ}
    (h0 : ∀ᶠ x in atTop, G x s₀ = c₀ / x ^ m) (hd : (W s₀).natDegree ≤ m)
    (hG : ∀ s, s ≠ s₀ → ∃ C, ∀ᶠ x in atTop, |G x s| ≤ C * x ^ (-θ s))
    (hW : ∀ s, s ≠ s₀ → W s = 0 ∨ ((W s).natDegree : ℝ) < θ s) :
    Tendsto (fun x => (fun s => (W s).eval x) ⬝ᵥ G x) atTop (𝓝 ((W s₀).coeff m * c₀)) := by
  classical
  refine tendsto_start_of_growth (n := fun s => if W s = 0 then θ s - 1 else (W s).natDegree)
    (s₀ := s₀) ?_ hG (fun s _ => ?_) fun s hs => ?_
  · have h2 : Tendsto (fun x : ℝ => (W s₀).eval x / x ^ m) atTop (𝓝 ((W s₀).coeff m)) := by
      have h3 (x : ℝ) (hx : 0 < x) : (W s₀).eval x / x ^ m =
          ∑ i ∈ Finset.range (m + 1), (W s₀).coeff i * (x⁻¹) ^ (m - i) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [inv_pow, mul_div_assoc, div_eq_mul_inv, ← pow_sub_mul_pow x
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
        field_simp
      have h4 := tendsto_finsetSum (Finset.range (m + 1)) fun i _ =>
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (m - i)).const_mul ((W s₀).coeff i)
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
        rw [zero_pow (by have := Finset.mem_range.1 hi; omega), mul_zero]] at h4
      simp only [Nat.sub_self, pow_zero, mul_one, zero_add] at h4
      exact h4.congr' ((eventually_gt_atTop 0).mono fun x hx => (h3 x hx).symm)
    refine (h2.mul_const c₀).congr' ?_
    filter_upwards [h0] with x hx
    rw [hx]
    ring
  · split_ifs with h
    · exact ⟨0, .of_forall fun x => by simp [h]⟩
    · exact exists_eval_le (W s)
  · split_ifs with h
    · linarith
    · exact (hW s hs).resolve_left h

end QED.FourLoop.Passage
