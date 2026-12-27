/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Statement
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Taylor coefficients at rest from a linear system

Functions with an expansion in powers of `s` at `s = 0` from the right, that solve a linear system
of differential equations with polynomial coefficients for `s > 0`. The expansions solve the
system too, and the coefficients follow from the values at `s = 0` if the system determines them.

* `Agrees f p M`: `f s = p s + o(s ^ M)` for `s → 0`, `s > 0`;
* `agrees_unique`: the coefficients of `p` up to `s ^ M` are unique;
* `row_of_deriv`: a differential equation gives an identity of polynomials modulo `X ^ (M + 1)`;
* `rows_zero`, `rows_unique`: two solutions of the identities with the same values at `s = 0`
  agree, for one block of functions, if the functions of the other blocks are known;
* `agrees_of_series`: a power series gives an expansion to every order;
* `series_coeff`: the coefficients of a power series of a linear combination of the functions.
-/

public section

open Filter Topology Polynomial Asymptotics Set

namespace QED.FourLoop.QuenchedLoop.Num

/-- **The expansion of `f` at `0` from the right** is the polynomial `p`, up to `o(s ^ M)`. -/
@[expose] def Agrees (f : ℝ → ℝ) (p : ℝ[X]) (M : ℕ) : Prop :=
  (fun s => f s - p.eval s) =o[𝓝[>] 0] fun s : ℝ => s ^ M

variable {f g : ℝ → ℝ} {p q r : ℝ[X]} {M : ℕ}

private theorem eval_tendsto (p : ℝ[X]) : Tendsto (fun s => p.eval s) (𝓝[>] 0) (𝓝 (p.eval 0)) :=
  (p.continuous.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem pow_pos_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin

/-- A polynomial that is `o(s ^ M)` is divisible by `X ^ (M + 1)`. -/
theorem dvd_of_isLittleO : ∀ {M : ℕ} {r : ℝ[X]},
    (fun s => r.eval s) =o[𝓝[>] 0] (fun s : ℝ => s ^ M) → X ^ (M + 1) ∣ r
  | M, r, h => by
    have h0 : r.eval 0 = 0 := by
      have h1 : (fun s : ℝ => s ^ M) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
        ((continuous_pow M).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.isBigO_one ℝ
      exact tendsto_nhds_unique (eval_tendsto r) ((isLittleO_one_iff ℝ).1 (h.trans_isBigO h1))
    obtain ⟨t, rfl⟩ : X ∣ r := X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero])
    cases M with
    | zero => simp
    | succ M =>
      have h1 : (fun s => t.eval s) =o[𝓝[>] 0] fun s : ℝ => s ^ M := by
        have h2 := (isBigO_refl (fun s : ℝ => s⁻¹) (𝓝[>] 0)).mul_isLittleO h
        refine h2.congr' ?_ ?_ <;> filter_upwards [pow_pos_ev] with s hs
        · simp only [eval_mul, eval_X]
          field_simp
        · rw [pow_succ]
          field_simp
      rw [pow_succ' X (M + 1)]
      exact mul_dvd_mul_left X (dvd_of_isLittleO h1)

/-- **The coefficients of an expansion are unique.** -/
theorem agrees_unique (h : Agrees f p M) (h' : Agrees f q M) : X ^ (M + 1) ∣ p - q :=
  dvd_of_isLittleO ((h'.sub h).congr_left fun s => by simp)

theorem Agrees.mul (q : ℝ[X]) (h : Agrees f p M) :
    Agrees (fun s => q.eval s * f s) (q * p) M := by
  have := ((eval_tendsto q).isBigO_one ℝ).mul_isLittleO h
  refine (this.congr_left fun s => ?_).congr_right fun s => one_mul _
  simp only [eval_mul]
  ring

theorem Agrees.sum {ι : Type*} (T : Finset ι) {f : ι → ℝ → ℝ} {p : ι → ℝ[X]}
    (h : ∀ i ∈ T, Agrees (f i) (p i) M) :
    Agrees (fun s => ∑ i ∈ T, f i s) (∑ i ∈ T, p i) M := by
  refine (IsLittleO.sum h).congr_left fun s => ?_
  rw [eval_finsetSum, Finset.sum_apply, Finset.sum_sub_distrib]

theorem Agrees.congr (h : Agrees f p M) (e : ∀ᶠ s in 𝓝[>] 0, f s = g s) : Agrees g p M :=
  h.congr' (e.mono fun s hs => by simp only [hs]) .rfl

/-- An expansion may be changed in the powers above `M`. -/
theorem Agrees.of_dvd (h : Agrees f p M) (e : X ^ (M + 1) ∣ p - q) : Agrees f q M := by
  obtain ⟨t, ht⟩ := e
  have h1 : (fun s => (p - q).eval s) =o[𝓝[>] 0] fun s : ℝ => s ^ M := by
    have h2 : Tendsto (fun s => s * t.eval s) (𝓝[>] 0) (𝓝 0) := by
      have h3 := eval_tendsto (X * t)
      simp only [eval_mul, eval_X, zero_mul] at h3
      exact h3
    refine ((isLittleO_one_iff ℝ).2 h2).mul_isBigO (isBigO_refl (fun s : ℝ => s ^ M) _)
      |>.congr (fun s => ?_) fun s => one_mul _
    rw [ht]
    simp only [eval_mul, eval_pow, eval_X]
    ring
  refine (h.add h1).congr_left fun s => ?_
  simp only [eval_sub]
  ring

/-! ### Differential equations -/

/-- If `h = o(s ^ M)` and `s h' = e(s) + o(s ^ M)` with a polynomial `e`, then `e` has no
coefficient up to `s ^ M`. -/
private theorem dvd_of_deriv {h h' : ℝ → ℝ} {e : ℝ[X]} (hd : ∀ᶠ s in 𝓝[>] 0, HasDerivAt h (h' s) s)
    (h0 : h =o[𝓝[>] 0] fun s : ℝ => s ^ M)
    (h1 : (fun s => s * h' s - e.eval s) =o[𝓝[>] 0] fun s : ℝ => s ^ M) : X ^ (M + 1) ∣ e := by
  -- a positive lowest coefficient is not possible
  have key : ∀ {j : ℕ} {t : ℝ[X]} {h h' : ℝ → ℝ}, j ≤ M → 0 < t.eval 0 →
      (∀ᶠ s in 𝓝[>] 0, HasDerivAt h (h' s) s) → (h =o[𝓝[>] 0] fun s : ℝ => s ^ M) →
      ((fun s => s * h' s - (X ^ j * t).eval s) =o[𝓝[>] 0] fun s : ℝ => s ^ M) → False := by
    intro j t h h' hj ht hd h0 h1
    have hle : (fun s : ℝ => s ^ M) =O[𝓝[>] 0] fun s : ℝ => s ^ j := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [pow_pos_ev, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with s h0 h1
      have h1 : s < 1 := h1
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_of_le_one h0.le h1.le hj
    set c := t.eval 0
    have a1 := (h1.trans_isBigO hle).def (show 0 < c / 4 by positivity)
    have a2 := (h0.trans_isBigO hle).def (show 0 < c / 2 ^ (j + 5) by positivity)
    have a3 := (eval_tendsto t).eventually (lt_mem_nhds (show c / 2 < c by linarith))
    obtain ⟨ρ, hρ, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((hd.and a1).and (a2.and (a3.and pow_pos_ev)))
    have hρ : 0 < ρ := hρ
    have hs : 0 < ρ / 4 := by positivity
    set s := ρ / 4 with hsd
    have hI : ∀ x ∈ Icc s (2 * s), x ∈ Ioo 0 ρ := fun x hx =>
      ⟨hs.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope h h' (show s < 2 * s by linarith)
      (fun x hx => (H (hI x hx)).1.1.continuousAt.continuousWithinAt)
      fun x hx => (H (hI x (Ioo_subset_Icc_self hx))).1.1
    obtain ⟨⟨-, b1⟩, -, b3, b4⟩ := H (hI ξ (Ioo_subset_Icc_self hξ))
    have c1 := (H (hI s ⟨le_rfl, by linarith⟩)).2.1
    have c2 := (H (hI (2 * s) ⟨by linarith, le_rfl⟩)).2.1
    simp only [eval_mul, eval_pow, eval_X, Real.norm_eq_abs] at b1 c1 c2
    have b4 : 0 < ξ := b4
    have pξ : 0 < ξ ^ j := pow_pos b4 j
    have ps : 0 < s ^ j := pow_pos hs j
    rw [abs_of_pos pξ] at b1
    rw [abs_of_pos ps] at c1
    rw [abs_of_pos (pow_pos (show 0 < 2 * s by positivity) j), mul_pow] at c2
    have b5 : c / 4 * ξ ^ j ≤ ξ * h' ξ := by
      have := (abs_le.1 b1).1
      have b3 : c / 2 < t.eval ξ := b3
      have := mul_lt_mul_of_pos_left b3 pξ
      linarith
    have b6 : s ^ j ≤ ξ ^ j := pow_le_pow_left₀ hs.le hξ.1.le j
    have b7 : h (2 * s) - h s = s * h' ξ := by
      rw [e]
      field_simp
      ring
    have b8 : c / 8 * s ^ j ≤ h (2 * s) - h s := by
      have b9 : c / 4 * s ^ j ≤ ξ * h' ξ := le_trans (by gcongr) b5
      have b10 : 0 < h' ξ := by
        by_contra hn
        have := mul_nonpos_of_nonneg_of_nonpos b4.le (not_lt.1 hn)
        have : 0 < c / 4 * s ^ j := by positivity
        linarith
      rw [b7]
      nlinarith [mul_lt_mul_of_pos_right hξ.2 b10]
    have d1 := (abs_le.1 c1).1
    have d2 := (abs_le.1 c2).2
    have d3 : c / 2 ^ (j + 5) * (2 ^ j * s ^ j) = c / 32 * s ^ j := by
      rw [pow_add]
      field_simp
      norm_num
    have d4 : c / 2 ^ (j + 5) * s ^ j ≤ c / 32 * s ^ j := by
      rw [← d3]
      gcongr
      exact le_mul_of_one_le_left ps.le (one_le_pow₀ (by norm_num))
    have : 0 < c * s ^ j := by positivity
    linarith
  by_contra hn
  have he : e ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  obtain ⟨t, ht, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd e he 0
  rw [map_zero, sub_zero] at ht h2
  set j := rootMultiplicity 0 e
  have hj : j ≤ M := by
    by_contra hj
    exact hn (ht ▸ Dvd.dvd.mul_right (pow_dvd_pow X (by omega)) t)
  have h3 : t.eval 0 ≠ 0 := fun h => h2 (X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero]))
  rw [ht] at h1
  rcases h3.lt_or_gt with h3 | h3
  · refine key (t := -t) (h := fun s => -h s) (h' := fun s => -h' s) hj (by simpa using h3)
      (hd.mono fun s hs => hs.neg) h0.neg_left (h1.neg_left.congr_left fun s => ?_)
    simp only [eval_mul, eval_neg]
    ring
  · exact key hj h3 hd h0 h1

variable {ι : Type*} [Fintype ι]

/-- **A differential equation for the functions gives an identity for the expansions.** The
equation is `s q f' = ∑ b, N b * g b`, with polynomials `q` and `N b`. -/
theorem row_of_deriv {f' : ℝ → ℝ} {g : ι → ℝ → ℝ} {p q : ℝ[X]} {P N : ι → ℝ[X]}
    (hf : Agrees f p M) (hg : ∀ b, Agrees (g b) (P b) M)
    (h : ∀ᶠ s in 𝓝[>] 0, HasDerivAt f (f' s) s ∧
      s * q.eval s * f' s = ∑ b, (N b).eval s * g b s) :
    X ^ (M + 1) ∣ X * q * derivative p - ∑ b, N b * P b := by
  have h1 : Agrees (fun s => ∑ b, (N b).eval s * g b s) (∑ b, N b * P b) M :=
    Agrees.sum _ fun b _ => (hg b).mul (N b)
  have h2 : (fun s => q.eval s * f s - (q * p).eval s) =o[𝓝[>] 0] fun s : ℝ => s ^ M := hf.mul q
  have h3 : Agrees (fun s => (X * derivative q).eval s * f s) (X * derivative q * p) M := hf.mul _
  refine (dvd_neg.1 (dvd_of_deriv (h := fun s => q.eval s * f s - (q * p).eval s)
    (h' := fun s => (derivative q).eval s * f s + q.eval s * f' s - (derivative (q * p)).eval s)
    (e := -(X * q * derivative p - ∑ b, N b * P b)) (h.mono fun s hs => ?_) h2 ?_))
  · exact ((q.hasDerivAt s).mul hs.1).sub ((q * p).hasDerivAt s)
  · refine (h1.add h3).congr' ?_ .rfl
    filter_upwards [h] with s hs
    rw [← hs.2]
    simp only [derivative_mul, eval_add, eval_neg, eval_sub, eval_mul, eval_X]
    ring

/-- **The homogeneous identities have only the solution zero.** If the `D a` satisfy the
identities and vanish at `s = 0`, they vanish up to `s ^ M`, provided that for `1 ≤ k ≤ M` the
matrix `k q(0) - N(0)` has no kernel. -/
theorem rows_zero {q : ι → ℝ[X]} {N : ι → ι → ℝ[X]} {D : ι → ℝ[X]}
    (hD : ∀ a, X ^ (M + 1) ∣ X * q a * derivative (D a) - ∑ b, N a b * D b)
    (h0 : ∀ a, (D a).eval 0 = 0)
    (hk : ∀ k : ℕ, 1 ≤ k → k ≤ M → ∀ v : ι → ℝ,
      (∀ a, k * (q a).eval 0 * v a = ∑ b, (N a b).eval 0 * v b) → v = 0) (a : ι) :
    X ^ (M + 1) ∣ D a := by
  suffices H : ∀ k, 1 ≤ k → k ≤ M + 1 → ∀ a, X ^ k ∣ D a from H _ (by omega) le_rfl a
  intro k h1
  induction k, h1 using Nat.le_induction with
  | base =>
    intro _ a
    rw [pow_one, X_dvd_iff, coeff_zero_eq_eval_zero, h0]
  | succ k h1 ih =>
    intro hM
    choose r hr using ih (by omega)
    have e : (fun a => (r a).eval 0) = 0 := by
      refine hk k h1 (by omega) _ fun a => ?_
      have h2 : X ^ k * X ∣ X ^ k * ((k : ℝ[X]) * q a * r a + X * q a * derivative (r a) -
          ∑ b, N a b * r b) := by
        have h3 := (pow_dvd_pow X hM).trans (hD a)
        rw [pow_succ] at h3
        convert h3 using 1
        simp only [hr, derivative_mul, derivative_X_pow, mul_sub, Finset.mul_sum]
        congr 1
        · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel, map_natCast]
          ring
        · exact Finset.sum_congr rfl fun b _ => by ring
      have h4 := X_dvd_iff.1 ((mul_dvd_mul_iff_left (pow_ne_zero k X_ne_zero)).1 h2)
      rw [coeff_zero_eq_eval_zero] at h4
      simp only [eval_sub, eval_add, eval_mul, eval_X, eval_natCast, eval_finsetSum, zero_mul,
        add_zero] at h4
      linarith
    intro a
    rw [hr a, pow_succ]
    refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
    rw [coeff_zero_eq_eval_zero]
    exact congrFun e a

/-- **The identities determine the coefficients of one block.** The rows of the block `ι` contain
functions `P'` of other blocks, which are known already, and may have a common power `X ^ w` in
front of the part of the block; then the known functions are needed to a higher order. Two
solutions with the same values at `s = 0` agree up to `s ^ M`. -/
theorem rows_unique {κ : Type*} [Fintype κ] {w : ι → ℕ} {q : ι → ℝ[X]} {N : ι → ι → ℝ[X]}
    {N' : ι → κ → ℝ[X]} {P T : ι → ℝ[X]} {P' T' : κ → ℝ[X]}
    (hP : ∀ a, X ^ (w a + (M + 1)) ∣ X * (X ^ w a * q a) * derivative (P a) -
      (∑ b, X ^ w a * N a b * P b + ∑ c, N' a c * P' c))
    (hT : ∀ a, X ^ (w a + (M + 1)) ∣ X * (X ^ w a * q a) * derivative (T a) -
      (∑ b, X ^ w a * N a b * T b + ∑ c, N' a c * T' c))
    (h' : ∀ a c, X ^ (w a + (M + 1)) ∣ N' a c * (P' c - T' c))
    (h0 : ∀ a, (P a).eval 0 = (T a).eval 0)
    (hk : ∀ k : ℕ, 1 ≤ k → k ≤ M → ∀ v : ι → ℝ,
      (∀ a, k * (q a).eval 0 * v a = ∑ b, (N a b).eval 0 * v b) → v = 0) (a : ι) :
    X ^ (M + 1) ∣ P a - T a := by
  refine rows_zero (D := fun a => P a - T a) (fun a => ?_) (fun a => by simp [h0 a]) hk a
  have h1 := dvd_add (dvd_sub (hP a) (hT a)) (Finset.dvd_sum fun c (_ : c ∈ Finset.univ) => h' a c)
  rw [pow_add] at h1
  refine (mul_dvd_mul_iff_left (pow_ne_zero (w a) (X_ne_zero (R := ℝ)))).1 ?_
  convert h1 using 1
  simp only [derivative_sub, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  ring

/-- An expansion to a lower order. -/
theorem Agrees.mono {M' : ℕ} (h : Agrees f p M) (hM : M' ≤ M) : Agrees f p M' := by
  refine h.trans_isBigO (IsBigO.of_bound 1 ?_)
  filter_upwards [pow_pos_ev, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with s h0 h1
  have h1 : s < 1 := h1
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_of_le_one h0.le h1.le hM

/-! ### Power series -/

/-- **A power series gives an expansion to every order.** -/
theorem agrees_of_series {u : ℕ → ℝ} (h : HasSeries f u) (M : ℕ) :
    Agrees f (∑ k ∈ Finset.range (M + 1), C (u k) * X ^ k) M := by
  obtain ⟨ρ, h0, h⟩ := h
  obtain ⟨r, hr, hr'⟩ := exists_between h0
  obtain ⟨K, hK⟩ : ∃ K, ∀ k, |u k * r ^ k| ≤ K := by
    obtain ⟨K, hK⟩ := (h r hr hr').summable.tendsto_atTop_zero.abs
      |>.bddAbove_range
    exact ⟨K, fun k => hK ⟨k, rfl⟩⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hO : (fun s => f s - (∑ k ∈ Finset.range (M + 1), C (u k) * X ^ k).eval s) =O[𝓝[>] 0]
      fun s : ℝ => s ^ (M + 1) := by
    refine IsBigO.of_bound (2 * K / r ^ (M + 1)) ?_
    filter_upwards [pow_pos_ev, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show 0 < r / 2 by positivity))] with s hs hs'
    have hs' : s < r / 2 := hs'
    have h1 := (hasSum_nat_add_iff' (M + 1)).2 (h s hs (by linarith))
    have hx : s / r ≤ 1 / 2 := by
      rw [div_le_iff₀ hr]
      linarith
    have hx0 : 0 ≤ s / r := by positivity
    have b (k : ℕ) : ‖u (k + (M + 1)) * s ^ (k + (M + 1))‖ ≤
        K * (s / r) ^ (M + 1) * (1 / 2) ^ k := by
      have e : u (k + (M + 1)) * s ^ (k + (M + 1)) =
          u (k + (M + 1)) * r ^ (k + (M + 1)) * (s / r) ^ (k + (M + 1)) := by
        rw [div_pow]
        field_simp
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 _), pow_add (s / r)]
      calc _ ≤ K * ((1 / 2) ^ k * (s / r) ^ (M + 1)) := by
            gcongr
            · exact hK _
        _ = _ := by ring
    have h2 := tsum_of_norm_bounded (hasSum_geometric_two.mul_left (K * (s / r) ^ (M + 1))) b
    rw [h1.tsum_eq] at h2
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine h2.trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (by positivity), div_pow]
    ring
  refine hO.trans_isLittleO ?_
  have h2 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact (((isLittleO_one_iff ℝ).2 h2).mul_isBigO (isBigO_refl (fun s : ℝ => s ^ M) _)).congr
    (fun s => (pow_succ' s M).symm) fun s => one_mul _

/-- **The coefficients of the power series of a linear combination.** Let `s ^ m * q * F` be the
combination `∑ b, N b * g b` of functions with the expansions `T b`, where `q(0) ≠ 0`. If the
polynomial `U` satisfies the same identity up to `s ^ M`, then the power series of `F` has the
coefficients of `U` up to `s ^ (M - m)`. -/
theorem series_coeff {F : ℝ → ℝ} {u : ℕ → ℝ} {g : ι → ℝ → ℝ} {q U : ℝ[X]} {N T : ι → ℝ[X]} {m : ℕ}
    (hF : HasSeries F u) (hg : ∀ b, Agrees (g b) (T b) M) (hq : q.eval 0 ≠ 0)
    (h : ∀ᶠ s in 𝓝[>] 0, s ^ m * q.eval s * F s = ∑ b, (N b).eval s * g b s)
    (hU : X ^ (M + 1) ∣ X ^ m * q * U - ∑ b, N b * T b) {k : ℕ} (hk : k + m ≤ M) :
    u k = U.coeff k := by
  set V := ∑ k ∈ Finset.range (M + 1), C (u k) * X ^ k
  have h1 : Agrees (fun s => ∑ b, (N b).eval s * g b s) (∑ b, N b * T b) M :=
    Agrees.sum _ fun b _ => (hg b).mul (N b)
  have h2 : Agrees (fun s => ∑ b, (N b).eval s * g b s) (X ^ m * q * V) M :=
    ((agrees_of_series hF M).mul (X ^ m * q)).congr (h.mono fun s hs => by
      rw [← hs]
      simp)
  have h3 : X ^ (M + 1) ∣ X ^ m * (q * (V - U)) := by
    have := dvd_sub (agrees_unique h2 h1) hU
    convert this using 1
    ring
  obtain ⟨n, hn⟩ : ∃ n, M + 1 = m + (n + 1) := ⟨M - m, by omega⟩
  rw [hn, pow_add, mul_dvd_mul_iff_left (pow_ne_zero m X_ne_zero)] at h3
  have h4 : IsCoprime (X ^ (n + 1) : ℝ[X]) q := by
    refine IsCoprime.pow_left ((irreducible_X.coprime_iff_not_dvd).2 fun hd => hq ?_)
    rwa [X_dvd_iff, coeff_zero_eq_eval_zero] at hd
  have h5 := X_pow_dvd_iff.1 (h4.dvd_of_dvd_mul_left h3) k (by omega)
  rw [coeff_sub, sub_eq_zero] at h5
  rw [← h5]
  simp only [V, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by omega))]

end QED.FourLoop.QuenchedLoop.Num

end
