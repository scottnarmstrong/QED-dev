/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.System
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Relations between the derivatives of a solution at a singular point

An analytic solution `G` of `e i * G i' = ∑ j, m i j * G j` satisfies linear relations between the
derivatives of its components at a point `p`: the equations and their derivatives at `p`. If a
leading coefficient vanishes at `p`, then these relations restrict the values of the derivatives.

A row `q` with analytic entries is applied to `G`. If the derivative of the order `k` of `q ⬝ᵥ G` at
`p`, as a combination of the derivatives of `G`, is a combination of these relations, then it
vanishes for every analytic solution. This is an identity between finitely many numbers, which are
rational if the coefficients are polynomials with rational coefficients and `p` is rational.

* `sysRel`, `rowRel`: the coefficients of the relations and of the derivatives of the row;
* `map_sysRel`, `map_rowRel`: they are compatible with ring maps, so they can be computed over `ℚ`;
* `Solution.sysRel_eq`, `rowRel_eq`: their meaning;
* `Solution.iteratedDeriv_row_eq_zero`: the criterion.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Set Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The derivative of the order `k` of the equation `i`: the coefficient of the derivative of the
order `n` of the component `j`. The numbers `E l i` and `M l i j` are the derivatives of the order
`l` of the coefficients. -/
def sysRel (E : ℕ → ι → R) (M : ℕ → ι → ι → R) (k : ℕ) (i : ι) (n : ℕ) (j : ι) : R :=
  (if j = i ∧ 1 ≤ n ∧ n ≤ k + 1 then (k.choose (k + 1 - n) : R) * E (k + 1 - n) i else 0) -
    if n ≤ k then (k.choose (k - n) : R) * M (k - n) i j else 0

omit [Fintype ι] in
theorem map_sysRel {R' : Type*} [CommRing R'] (f : R →+* R') (E : ℕ → ι → R) (M : ℕ → ι → ι → R)
    (k : ℕ) (i : ι) (n : ℕ) (j : ι) : f (sysRel E M k i n j) =
      sysRel (fun l i => f (E l i)) (fun l i j => f (M l i j)) k i n j := by
  unfold sysRel
  split_ifs <;> simp

/-- The derivative of the order `k` of the product with a row `q`: the coefficient of the derivative
of the order `n` of the component `j`. The numbers `Q l j` are the derivatives of the order `l` of
the entries of the row. -/
def rowRel (Q : ℕ → ι → R) (k n : ℕ) (j : ι) : R :=
  if n ≤ k then (k.choose (k - n) : R) * Q (k - n) j else 0

omit [Fintype ι] [DecidableEq ι] in
theorem map_rowRel {R' : Type*} [CommRing R'] (f : R →+* R') (Q : ℕ → ι → R) (k n : ℕ) (j : ι) :
    f (rowRel Q k n j) = rowRel (fun l j => f (Q l j)) k n j := by
  unfold rowRel
  split_ifs <;> simp

variable {e : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ} {G : ℝ → ι → ℝ} {q : ℝ → ι → ℝ} {p : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem iteratedDeriv_mul_eq {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p)
    {k N : ℕ} (hN : k < N) : iteratedDeriv k (fun x => f x * g x) p = ∑ n ∈ Finset.range N,
      (if n ≤ k then (k.choose (k - n) : ℝ) * iteratedDeriv (k - n) f p else 0) *
        iteratedDeriv n g p := by
  have h := iteratedDeriv_fun_mul (n := k) hf.contDiffAt hg.contDiffAt
  rw [h, ← Finset.sum_subset (Finset.range_mono hN)]
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 : n ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    rw [ite_eq_left h1, show k + 1 - 1 - n = k - n by omega, show k - (k - n) = n by omega]
  · intro n _ hn
    rw [ite_eq_right (by simpa using hn), zero_mul]

/-- **The equations and their derivatives at the point.** -/
theorem Solution.sysRel_eq (hG : Solution e m G) (hp : 0 < p) (he : ∀ i, AnalyticAt ℝ (e i) p)
    (hm : ∀ i j, AnalyticAt ℝ (m i j) p) {k N : ℕ} (hN : k + 1 < N) (i : ι) :
    ∑ n ∈ Finset.range N, ∑ j, sysRel (fun l i => iteratedDeriv l (e i) p)
      (fun l i j => iteratedDeriv l (m i j) p) k i n j *
        iteratedDeriv n (fun x => G x j) p = 0 := by
  have hGj (j : ι) : AnalyticAt ℝ (fun x => G x j) p := analyticAt_pi_iff.1 (hG.smooth p hp) j
  have h1 : (fun x => e i x * deriv (fun y => G y i) x) =ᶠ[𝓝 p] fun x => ∑ j, m i j x * G x j := by
    filter_upwards [lt_mem_nhds hp] with x hx
    rw [← hG.eqn x hx i,
      deriv_pi fun j => ((analyticAt_pi_iff.1 (hG.smooth x hx) j).differentiableAt)]
  have h2 := h1.iteratedDeriv_eq k
  rw [iteratedDeriv_mul_eq (he i) (hGj i).deriv (show k < N - 1 by omega),
    iteratedDeriv_fun_sum (f := fun j x => m i j x * G x j)
      fun j _ => ((hm i j).mul (hGj j)).contDiffAt] at h2
  simp only [iteratedDeriv_mul_eq (hm i _) (hGj _) (show k < N by omega)] at h2
  simp only [sysRel, sub_mul, Finset.sum_sub_distrib]
  refine sub_eq_zero.2 (Eq.trans ?_ (h2.trans Finset.sum_comm))
  rw [Finset.sum_comm]
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun n _ => by simp [hj]) (by simp),
    Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.add_sub_add_right, add_le_add_iff_right, true_and,
    Nat.le_add_left, nonpos_iff_eq_zero, one_ne_zero, false_and, and_false, ite_false, zero_mul,
    add_zero, iteratedDeriv_succ']

omit [DecidableEq ι] in
/-- **The derivatives of the row applied to the solution.** -/
theorem rowRel_eq (hG : AnalyticAt ℝ G p) (hq : AnalyticAt ℝ q p) {k N : ℕ} (hN : k < N) :
    iteratedDeriv k (fun x => q x ⬝ᵥ G x) p = ∑ n ∈ Finset.range N, ∑ j,
      rowRel (fun l j => iteratedDeriv l (fun x => q x j) p) k n j *
        iteratedDeriv n (fun x => G x j) p := by
  have h1 (j : ι) := analyticAt_pi_iff.1 hG j
  have h2 (j : ι) := analyticAt_pi_iff.1 hq j
  simp only [dotProduct]
  rw [iteratedDeriv_fun_sum (f := fun j x => q x j * G x j)
    fun j _ => ((h2 j).mul (h1 j)).contDiffAt, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => iteratedDeriv_mul_eq (h2 j) (h1 j) hN

/-- **The criterion.** If the derivative of the order `k` of the row is a combination of the
equations and their derivatives of the orders below `K`, then it vanishes on every analytic
solution. -/
theorem Solution.iteratedDeriv_row_eq_zero (hG : Solution e m G) (hp : 0 < p)
    (he : ∀ i, AnalyticAt ℝ (e i) p) (hm : ∀ i j, AnalyticAt ℝ (m i j) p) (hq : AnalyticAt ℝ q p)
    {k K N : ℕ} (hk : k < N) (hK : K < N) (c : ℕ → ι → ℝ)
    (h : ∀ n < N, ∀ j, rowRel (fun l j => iteratedDeriv l (fun x => q x j) p) k n j =
      ∑ k' ∈ Finset.range K, ∑ i, c k' i * sysRel (fun l i => iteratedDeriv l (e i) p)
        (fun l i j => iteratedDeriv l (m i j) p) k' i n j) :
    iteratedDeriv k (fun x => q x ⬝ᵥ G x) p = 0 := by
  rw [rowRel_eq (hG.smooth p hp) hq hk]
  have h1 : ∀ n ∈ Finset.range N,
      ∑ j, rowRel (fun l j => iteratedDeriv l (fun x => q x j) p) k n j *
        iteratedDeriv n (fun x => G x j) p = ∑ k' ∈ Finset.range K, ∑ i, c k' i * ∑ j,
          sysRel (fun l i => iteratedDeriv l (e i) p) (fun l i j => iteratedDeriv l (m i j) p)
            k' i n j * iteratedDeriv n (fun x => G x j) p := fun n hn => by
    simp only [h n (Finset.mem_range.1 hn), Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun k' hk' => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := Finset.mem_range.1 hk'
  rw [← Finset.mul_sum, hG.sysRel_eq hp he hm (by omega) i, mul_zero]

end QED.FourLoop.Passage
