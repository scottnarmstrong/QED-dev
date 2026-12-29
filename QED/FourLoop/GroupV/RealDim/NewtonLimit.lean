/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limits at the integer exponents give limits at every real exponent

A family of integrals depends on the dimension `d` by powers `x ^ ((d - 4) / 2)` with `0 ≤ x ≤ 1`
and by polynomial coefficients. If it tends to zero in the dimensions `4, 6, 8, ...`, it tends to
zero in every real dimension from `4` on (`tendsto_sum_integral_rpow`).

For a polynomial `p` and `0 < x ≤ 1` the binomial series gives Newton's expansion
`p s * x ^ s = ∑ k, (s choose k) * Δᵏ`, where `Δᵏ` is the forward difference of order `k` of
`m ↦ p m * x ^ m` at `0`. The differences are bounded uniformly in `k` and `x`, and the binomial
coefficients are absolutely summable for `s > 0`. So the limit can be taken term by term, and each
term is a finite combination of integrals with integer exponents.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Set Topology

namespace QED.FourLoop.GroupV.RealDim

noncomputable section

/-- Beyond the exponent, the absolute binomial coefficients are consecutive differences. -/
private theorem abs_choose_step {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (hn : s ≤ (n : ℝ) + 1) :
    |Ring.choose s (n + 1)| =
      |Ring.choose (s - 1) n| - |Ring.choose (s - 1) (n + 1)| := by
  have hmul := Ring.choose_smul_choose s (n := n + 1) (k := 1) (by omega)
  simp only [nsmul_eq_mul, Nat.choose_one_right, Nat.cast_add, Nat.cast_one,
    Ring.choose_one_right, Nat.add_sub_cancel] at hmul
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  have heq : Ring.choose s (n + 1) = s / ((n : ℝ) + 1) * Ring.choose (s - 1) n := by
    rw [div_mul_eq_mul_div, eq_div_iff hnpos.ne', mul_comm (Ring.choose s (n + 1))]
    exact hmul
  have hpascal := Ring.choose_succ_succ (s - 1) n
  rw [sub_add_cancel] at hpascal
  have hnext : Ring.choose (s - 1) (n + 1) =
      (s / ((n : ℝ) + 1) - 1) * Ring.choose (s - 1) n := by
    rw [sub_mul, one_mul, ← heq, hpascal, add_sub_cancel_left]
  rw [heq, hnext, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hs hnpos.le),
    abs_of_nonpos (sub_nonpos.mpr ((div_le_one hnpos).mpr hn))]
  ring

/-- The coefficients of the binomial series are absolutely summable for positive exponent. -/
private theorem summable_abs_choose {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ => |Ring.choose s k|) := by
  obtain ⟨N, hN⟩ := exists_nat_gt s
  apply (summable_nat_add_iff (N + 1)).mp
  have hstep (k : ℕ) : |Ring.choose s (k + (N + 1))| =
      |Ring.choose (s - 1) (k + N)| - |Ring.choose (s - 1) ((k + 1) + N)| := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simpa only [Nat.add_assoc, Nat.add_comm 1 N] using
      abs_choose_step hs.le (k + N) (by push_cast; linarith)
  refine summable_of_sum_range_le (c := |Ring.choose (s - 1) N|) (fun _ => abs_nonneg _) ?_
  intro m
  have hsum : (∑ k ∈ range m, |Ring.choose s (k + (N + 1))|) =
      |Ring.choose (s - 1) N| - |Ring.choose (s - 1) (m + N)| := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, hstep]; ring
  rw [hsum]
  exact sub_le_self _ (abs_nonneg _)

/-- The real binomial series evaluated at a positive point of the unit interval. -/
private theorem hasSum_choose_rpow {s x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => Ring.choose s k * (x - 1) ^ k) (x ^ s) := by
  have hnorm : ‖x - 1‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    linarith [hx.1]
  have hball : x - 1 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, ← ENNReal.coe_one, enorm_lt_coe,
      ← NNReal.coe_lt_coe]
    simpa only [coe_nnnorm, NNReal.coe_one] using hnorm
  simpa [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := s)).hasSum hball

/-- The scalar multiplying the value at `m` in a forward difference of order `k`. -/
private def differenceWeight (k m : ℕ) : ℝ := (-1) ^ (k - m) * (k.choose m : ℝ)

/-- The forward difference of `m ↦ p(m) x^m`, taken at zero. -/
private def newtonCoeff (p : ℝ[X]) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ range (k + 1), differenceWeight k m * (p.eval (m : ℝ) * x ^ m)

/-- The forward difference is a polynomial in the base. -/
private theorem continuous_newtonCoeff (p : ℝ[X]) (k : ℕ) : Continuous (newtonCoeff p k) := by
  unfold newtonCoeff
  fun_prop

/-- A descending factorial is a binomial coefficient times a factorial. -/
private theorem eval_descPochhammer_choose (s : ℝ) (j : ℕ) :
    (descPochhammer ℝ j).eval s = (j.factorial : ℝ) * Ring.choose s j := by
  rw [descPochhammer_eval_eq_ascPochhammer, ← ascPochhammer_smeval_eq_eval,
    ← descPochhammer_smeval_eq_ascPochhammer, Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul]

/-- The coefficients of a power of a linear polynomial. -/
private theorem coeff_linear_pow (x y : ℝ) (k j : ℕ) :
    ((C x * X + C y) ^ k : ℝ[X]).coeff j = (k.choose j : ℝ) * x ^ j * y ^ (k - j) := by
  rw [add_pow, finsetSum_coeff]
  simp only [mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  rw [sum_eq_single j]
  · simp only [ite_true, mul_one]
    ring
  · intro m _ hm
    simp [Ne.symm hm]
  · intro hj
    have hlt : k < j := by simpa [Finset.mem_range] using hj
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

/-- The forward difference of a descending factorial times a geometric sequence. -/
private theorem newtonCoeff_descPochhammer (j k : ℕ) (x : ℝ) :
    newtonCoeff (descPochhammer ℝ j) k x =
      (j.factorial : ℝ) * ((k.choose j : ℝ) * x ^ j * (x - 1) ^ (k - j)) := by
  calc
    _ = (j.factorial : ℝ) * ((C x * (X + 1) + C (-1)) ^ k : ℝ[X]).coeff j := by
      rw [newtonCoeff, add_pow, finsetSum_coeff, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      simp only [differenceWeight, eval_descPochhammer_choose, Ring.choose_natCast,
        mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul, coeff_X_add_one_pow]
      ring
    _ = _ := by
      rw [show C x * (X + 1) + C (-1) = C x * X + C (x - 1) by
        rw [mul_add, mul_one, add_assoc, ← map_add, sub_eq_add_neg], coeff_linear_pow]

/-- Each binomial term on the unit interval is between zero and one. -/
private theorem binomial_term_le_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (k j : ℕ) :
    (k.choose j : ℝ) * x ^ j * (1 - x) ^ (k - j) ≤ 1 := by
  have hx0 := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  by_cases hj : j < k + 1
  · calc
      _ = x ^ j * (1 - x) ^ (k - j) * (k.choose j : ℝ) := by ring
      _ ≤ ∑ m ∈ range (k + 1), x ^ m * (1 - x) ^ (k - m) * (k.choose m : ℝ) :=
        single_le_sum (f := fun m => x ^ m * (1 - x) ^ (k - m) * (k.choose m : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr hj)
      _ = 1 := by rw [← add_pow, add_sub_cancel, one_pow]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
    exact zero_le_one

/-- A fixed descending factorial gives uniformly bounded forward differences. -/
private theorem norm_newtonCoeff_descPochhammer (j k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖newtonCoeff (descPochhammer ℝ j) k x‖ ≤ (j.factorial : ℝ) := by
  rw [newtonCoeff_descPochhammer, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
    abs_pow, abs_of_nonneg hx.1, abs_pow, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (binomial_term_le_one hx k j) (Nat.cast_nonneg j.factorial)

/-- After shifting the series by `j`, the binomial coefficients have exponent `s - j`. -/
private theorem hasSum_newton_descPochhammer (j : ℕ) (s : ℝ) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => Ring.choose s k * newtonCoeff (descPochhammer ℝ j) k x)
      ((descPochhammer ℝ j).eval s * x ^ s) := by
  have hshift (k : ℕ) : Ring.choose s (k + j) * newtonCoeff (descPochhammer ℝ j) (k + j) x =
      ((descPochhammer ℝ j).eval s * x ^ j) * (Ring.choose (s - j) k * (x - 1) ^ k) := by
    have hchoose : ((k + j).choose j : ℝ) * Ring.choose s (k + j) =
        Ring.choose s j * Ring.choose (s - j) k := by
      simpa only [nsmul_eq_mul, Nat.add_sub_cancel] using
        Ring.choose_smul_choose s (Nat.le_add_left j k)
    rw [newtonCoeff_descPochhammer, Nat.add_sub_cancel, eval_descPochhammer_choose]
    calc
      _ = (j.factorial : ℝ) * (((k + j).choose j : ℝ) * Ring.choose s (k + j)) *
          (x ^ j * (x - 1) ^ k) := by ring
      _ = _ := by rw [hchoose]; ring
  have hprefix : (∑ k ∈ range j, Ring.choose s k * newtonCoeff (descPochhammer ℝ j) k x) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    simp [newtonCoeff_descPochhammer, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
  have hpow : x ^ j * x ^ (s - j) = x ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx.1, add_sub_cancel]
  apply (hasSum_nat_add_iff' j).mp
  rw [hprefix, sub_zero]
  simpa only [hshift, mul_assoc ((descPochhammer ℝ j).eval s), hpow] using
    (hasSum_choose_rpow (s := s - j) hx).mul_left ((descPochhammer ℝ j).eval s * x ^ j)

/-- The forward difference is additive in the polynomial. -/
private theorem newtonCoeff_add (p q : ℝ[X]) (k : ℕ) (x : ℝ) :
    newtonCoeff (p + q) k x = newtonCoeff p k x + newtonCoeff q k x := by
  simp only [newtonCoeff, eval_add, add_mul, mul_add, sum_add_distrib]

/-- Scaling the polynomial scales its forward differences. -/
private theorem newtonCoeff_C_mul (c : ℝ) (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    newtonCoeff (C c * p) k x = c * newtonCoeff p k x := by
  simp only [newtonCoeff, eval_mul, eval_C, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The uniform bound and binomial expansion on the positive part of the unit interval. -/
private def HasNewtonExpansion (p : ℝ[X]) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ (∀ k x, x ∈ Icc (0 : ℝ) 1 → ‖newtonCoeff p k x‖ ≤ M) ∧
    ∀ (s x : ℝ), x ∈ Ioc (0 : ℝ) 1 →
      HasSum (fun k : ℕ => Ring.choose s k * newtonCoeff p k x) (p.eval s * x ^ s)

/-- The expansion and its bound are preserved by addition. -/
private theorem HasNewtonExpansion.add {p q : ℝ[X]} (hp : HasNewtonExpansion p)
    (hq : HasNewtonExpansion q) : HasNewtonExpansion (p + q) := by
  obtain ⟨M, hM, hMp, hp⟩ := hp
  obtain ⟨N, hN, hNq, hq⟩ := hq
  refine ⟨M + N, add_nonneg hM hN, fun k x hx => ?_, fun s x hx => ?_⟩
  · rw [newtonCoeff_add]
    exact (norm_add_le _ _).trans (add_le_add (hMp k x hx) (hNq k x hx))
  · simpa only [newtonCoeff_add, eval_add, add_mul, mul_add] using (hp s x hx).add (hq s x hx)

/-- The expansion and its bound are preserved by scaling. -/
private theorem HasNewtonExpansion.const_mul {p : ℝ[X]} (hp : HasNewtonExpansion p)
    (c : ℝ) : HasNewtonExpansion (C c * p) := by
  obtain ⟨M, hM, hMp, hp⟩ := hp
  refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg _) hM, fun k x hx => ?_, fun s x hx => ?_⟩
  · rw [newtonCoeff_C_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hMp k x hx) (norm_nonneg _)
  · convert (hp s x hx).mul_left c using 1
    · ext k
      rw [newtonCoeff_C_mul]
      ring
    · rw [eval_mul, eval_C, mul_assoc]

/-- Descending factorials span the polynomials by removal of the leading term. -/
private theorem hasNewtonExpansion (p : ℝ[X]) : HasNewtonExpansion p := by
  have hb (j : ℕ) : HasNewtonExpansion (descPochhammer ℝ j) :=
    ⟨j.factorial, Nat.cast_nonneg _, fun k _ hx => norm_newtonCoeff_descPochhammer j k hx,
      fun s _ hx => hasSum_newton_descPochhammer j s hx⟩
  suffices ∀ n (p : ℝ[X]), p.natDegree = n → HasNewtonExpansion p from this _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp
    by_cases hn : n = 0
    · rw [eq_C_of_natDegree_eq_zero (hp.trans hn)]
      simpa using (hb 0).const_mul (p.coeff 0)
    let q := C p.leadingCoeff * descPochhammer ℝ n
    have hq : HasNewtonExpansion q := (hb n).const_mul _
    have hdeg : (p - q).natDegree ≤ n := by
      simpa only [max_self] using natDegree_sub_le_of_le hp.le
        ((natDegree_C_mul_le p.leadingCoeff _).trans (descPochhammer_natDegree (R := ℝ) n).le)
    have hc : (p - q).coeff n = 0 := by
      have hmonic := (monic_descPochhammer (R := ℝ) n).coeff_natDegree
      rw [descPochhammer_natDegree] at hmonic
      simp [q, coeff_C_mul, hmonic, leadingCoeff, hp]
    have hlt : (p - q).natDegree < n := by
      by_contra! h
      have heq := le_antisymm hdeg h
      have hz : p - q = 0 := leadingCoeff_eq_zero.mp (by simpa [leadingCoeff, heq] using hc)
      exact hn (by simpa [hz] using heq.symm)
    simpa only [sub_add_cancel] using (ih _ hlt (p - q) rfl).add hq

/-- Absolute summability extends the expansion to the endpoint `x = 0`. -/
private theorem hasSum_newton_zero (p : ℝ[X]) {s M : ℝ} (hs : 0 < s)
    (hM : ∀ k x, x ∈ Icc (0 : ℝ) 1 → ‖newtonCoeff p k x‖ ≤ M)
    (hpos : ∀ x, x ∈ Ioc (0 : ℝ) 1 →
      HasSum (fun k : ℕ => Ring.choose s k * newtonCoeff p k x) (p.eval s * x ^ s)) :
    HasSum (fun k : ℕ => Ring.choose s k * newtonCoeff p k 0) (p.eval s * (0 : ℝ) ^ s) := by
  let f (x : ℝ) (k : ℕ) := Ring.choose s k * newtonCoeff p k x
  have hsum := (summable_abs_choose hs).mul_right M
  have hbound (x k) (hx : x ∈ Icc (0 : ℝ) 1) : ‖f x k‖ ≤ |Ring.choose s k| * M := by
    change ‖Ring.choose s k * newtonCoeff p k x‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (Ring.choose s k)]
    exact mul_le_mul_of_nonneg_left (hM k x hx) (abs_nonneg _)
  have hI : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hlim : Tendsto (fun x => ∑' k, f x k) (𝓝[>] 0) (𝓝 (∑' k, f 0 k)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun k => ?_) ?_
    · exact ((continuous_newtonCoeff p k).const_mul (Ring.choose s k)).continuousWithinAt
    · exact hI.mono fun x hx k => hbound x k ⟨hx.1.le, hx.2⟩
  have hrpow : Tendsto (fun x : ℝ => p.eval s * x ^ s) (𝓝[>] 0) (𝓝 (p.eval s * (0 : ℝ) ^ s)) :=
    ((Real.continuous_rpow_const hs.le).const_mul (p.eval s)).continuousWithinAt
  have heq := tendsto_nhds_unique_of_eventuallyEq hlim hrpow
    (hI.mono fun x hx => (hpos x hx).tsum_eq)
  rw [← heq]
  exact (hsum.of_norm_bounded fun k => hbound 0 k ⟨le_rfl, zero_le_one⟩).hasSum

/-- Each polynomial has a Newton expansion with a bound valid on the closed unit interval. -/
private theorem newton_expansion (p : ℝ[X]) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ k x, x ∈ Icc (0 : ℝ) 1 → ‖newtonCoeff p k x‖ ≤ M) ∧
    ∀ x ∈ Icc (0 : ℝ) 1,
      HasSum (fun k : ℕ => Ring.choose s k * newtonCoeff p k x) (p.eval s * x ^ s) := by
  obtain ⟨M, hM, hb, hp⟩ := hasNewtonExpansion p
  refine ⟨M, hM, hb, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · exact hasSum_newton_zero p hs hb (hp s)
  · exact hp s x ⟨hxpos, hx.2⟩

/-- Finite forward differences commute with integration against the weight. -/
private theorem integral_newtonCoeff {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {x : Z → ℝ} {w : Z → ℂ} {g : Z → ℝ} (p : ℝ[X]) (k : ℕ)
    (hg : Integrable g μ) (hw : AEStronglyMeasurable w μ) (hwg : ∀ z, ‖w z‖ ≤ g z)
    (hx : Measurable x) (hrange : ∀ z, x z ∈ Icc (0 : ℝ) 1) :
    (∫ z, (newtonCoeff p k (x z) : ℂ) * w z ∂μ) =
      ∑ m ∈ range (k + 1), (differenceWeight k m : ℂ) *
        (((p.eval (m : ℝ) : ℝ) : ℂ) * ∫ z, ((x z ^ m : ℝ) : ℂ) * w z ∂μ) := by
  have hpow (m : ℕ) : Integrable (fun z => ((x z ^ m : ℝ) : ℂ) * w z) μ := by
    have hm : Measurable (fun z => ((x z ^ m : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_id.pow m)).measurable.comp hx
    refine hg.mono' (hm.aestronglyMeasurable.mul hw) (ae_of_all μ fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hrange z).1 m)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hrange z).1 (hrange z).2)).trans (hwg
        z)
  simp only [newtonCoeff, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun m _ => ((hpow m).const_mul _).const_mul _

/-- The Newton expansion integrates term by term, with a bound for each integral. -/
private theorem integral_newton_expansion {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {x : Z → ℝ} {w : Z → ℂ} {g : Z → ℝ} {p : ℝ[X]} {s M : ℝ}
    (hg : Integrable g μ) (hw : AEStronglyMeasurable w μ) (hwg : ∀ z, ‖w z‖ ≤ g z)
    (hx : Measurable x) (hrange : ∀ z, x z ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M)
    (hcoeff : ∀ k y, y ∈ Icc (0 : ℝ) 1 → ‖newtonCoeff p k y‖ ≤ M)
    (hexp : ∀ y ∈ Icc (0 : ℝ) 1,
      HasSum (fun k : ℕ => Ring.choose s k * newtonCoeff p k y) (p.eval s * y ^ s))
    (hchoose : Summable (fun k : ℕ => |Ring.choose s k|)) :
    (∀ k : ℕ, ‖((Ring.choose s k : ℝ) : ℂ) * ∫ z, (newtonCoeff p k (x z) : ℂ) * w z ∂μ‖ ≤
      |Ring.choose s k| * (M * ∫ z, g z ∂μ)) ∧
    HasSum (fun k : ℕ => ((Ring.choose s k : ℝ) : ℂ) * ∫ z, (newtonCoeff p k (x z) : ℂ) * w z ∂μ)
      (((p.eval s : ℝ) : ℂ) * ∫ z, ((x z ^ s : ℝ) : ℂ) * w z ∂μ) := by
  let F (k : ℕ) (z : Z) := (newtonCoeff p k (x z) : ℂ) * w z
  have hmeas (k : ℕ) : AEStronglyMeasurable (F k) μ := by
    have h : Measurable (fun z => (newtonCoeff p k (x z) : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_newtonCoeff p k)).measurable.comp hx
    exact h.aestronglyMeasurable.mul hw
  have hbound (k : ℕ) (z : Z) : ‖F k z‖ ≤ M * g z := by
    change ‖(newtonCoeff p k (x z) : ℂ) * w z‖ ≤ _
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hcoeff k _ (hrange z)) (hwg z) (norm_nonneg _) hM
  constructor
  · intro k
    have h := norm_integral_le_of_norm_le (hg.const_mul M) (ae_of_all μ (hbound k))
    rw [integral_const_mul] at h
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · have hsum : HasSum (fun k : ℕ => ∫ z, ((Ring.choose s k : ℝ) : ℂ) * F k z ∂μ)
        (∫ z, ((p.eval s * x z ^ s : ℝ) : ℂ) * w z ∂μ) := by
      refine hasSum_integral_of_dominated_convergence
        (fun k z => |Ring.choose s k| * (M * g z)) (fun k =>
            aestronglyMeasurable_const.mul (hmeas k))
        (fun k => ae_of_all μ fun z => ?_) (ae_of_all μ fun z => hchoose.mul_right (M * g z))
        ?_ (ae_of_all μ fun z => ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbound k z) (abs_nonneg _)
      · simpa only [tsum_mul_right] using (hg.const_mul M).const_mul (∑' k, |Ring.choose s k|)
      · simpa only [F, Complex.real_smul, Complex.ofReal_mul, mul_assoc] using
          (hexp (x z) (hrange z)).smul_const (w z)
    simpa only [F, Complex.ofReal_mul, mul_assoc, integral_const_mul] using hsum

/-- **From the even dimensions to all real dimensions**, for a family of integrals. The integrands
have an integrable majorant that does not depend on the scale `τ`, and depend on the dimension `d`
only by the factors `x ^ ((d - 4) / 2)` with `0 ≤ x ≤ 1` and by polynomial coefficients. If the sum
tends to zero with `τ` in the dimensions `4, 6, 8, ...`, it does so in every real dimension
`d ≥ 4`. -/
theorem tendsto_sum_integral_rpow {ι : Type*} [Fintype ι] {Z : ι → Type*}
    [∀ i, MeasurableSpace (Z i)]
    {μ : ∀ i, Measure (Z i)} {x : ∀ i, ℝ → Z i → ℝ} {w : ∀ i, ℝ → Z i → ℂ}
    {a : ι → Polynomial ℝ} {g : ∀ i, Z i → ℝ} (hg : ∀ i, Integrable (g i) (μ i))
    (hdata : ∀ i, ∀ τ ∈ Ioc (0 : ℝ) 1, AEStronglyMeasurable (w i τ) (μ i) ∧
      (∀ z, ‖w i τ z‖ ≤ g i z) ∧ Measurable (x i τ) ∧ ∀ z, x i τ z ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ m : ℕ, Tendsto (fun τ => ∑ i, (((a i).eval (4 + 2 * (m : ℝ)) : ℝ) : ℂ) *
      ∫ z, ((x i τ z ^ m : ℝ) : ℂ) * w i τ z ∂(μ i)) (𝓝[>] 0) (𝓝 0))
    {d : ℝ} (hd : 4 ≤ d) :
    Tendsto (fun τ => ∑ i, (((a i).eval d : ℝ) : ℂ) *
      ∫ z, ((x i τ z ^ ((d - 4) / 2) : ℝ) : ℂ) * w i τ z ∂(μ i)) (𝓝[>] 0) (𝓝 0) := by
  classical
  rcases hd.eq_or_lt with rfl | hd
  · simpa using hlim 0
  let s : ℝ := (d - 4) / 2
  have hs : 0 < s := div_pos (sub_pos.mpr hd) zero_lt_two
  let p (i : ι) : ℝ[X] := (a i).comp (C 4 + C 2 * X)
  have hp (i : ι) (r : ℝ) : (p i).eval r = (a i).eval (4 + 2 * r) := by
    simp [p, eval_comp]
  choose M hM hcoeff hexp using fun i : ι => newton_expansion (p i) hs
  let moment (m : ℕ) (τ : ℝ) : ℂ :=
    ∑ i, (((p i).eval (m : ℝ) : ℝ) : ℂ) * ∫ z, ((x i τ z ^ m : ℝ) : ℂ) * w i τ z ∂(μ i)
  let term (τ : ℝ) (k : ℕ) (i : ι) : ℂ :=
    ((Ring.choose s k : ℝ) : ℂ) * ∫ z, (newtonCoeff (p i) k (x i τ z) : ℂ) * w i τ z ∂(μ i)
  let value (τ : ℝ) (i : ι) : ℂ :=
    (((p i).eval s : ℝ) : ℂ) * ∫ z, ((x i τ z ^ s : ℝ) : ℂ) * w i τ z ∂(μ i)
  have hnear : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hchoose := summable_abs_choose hs
  have hseries (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) (i : ι) :
      (∀ k, ‖term τ k i‖ ≤ |Ring.choose s k| * (M i * ∫ z, g i z ∂(μ i))) ∧
      HasSum (fun k => term τ k i) (value τ i) := by
    obtain ⟨hw, hwg, hx, hxs⟩ := hdata i τ hτ
    exact integral_newton_expansion (hg i) hw hwg hx hxs (hM i) (hcoeff i) (hexp i) hchoose
  have hmom (m : ℕ) : Tendsto (moment m) (𝓝[>] 0) (𝓝 0) := by
    simpa only [moment, hp] using hlim m
  have hterm (k : ℕ) : Tendsto (fun τ => ∑ i, term τ k i) (𝓝[>] 0) (𝓝 0) := by
    have hfinite : Tendsto (fun τ => ∑ m ∈ range (k + 1), (differenceWeight k m : ℂ) * moment m τ)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, sum_const_zero] using
        (tendsto_finsetSum (range (k + 1)) fun m _ => (hmom m).const_mul (differenceWeight k m : ℂ))
    have hscaled : Tendsto
        (fun τ => ((Ring.choose s k : ℝ) : ℂ) *
          ∑ m ∈ range (k + 1), (differenceWeight k m : ℂ) * moment m τ)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hfinite.const_mul ((Ring.choose s k : ℝ) : ℂ)
    refine hscaled.congr' (hnear.mono fun τ hτ => ?_)
    have hi (i : ι) := integral_newtonCoeff (p i) k (hg i) (hdata i τ hτ).1
      (hdata i τ hτ).2.1 (hdata i τ hτ).2.2.1 (hdata i τ hτ).2.2.2
    simp only [term, ← mul_sum]
    congr 1
    simp only [moment, hi, mul_sum]
    exact sum_comm
  let B (k : ℕ) : ℝ := |Ring.choose s k| * ∑ i, M i * ∫ z, g i z ∂(μ i)
  have hbound : ∀ᶠ τ in 𝓝[>] 0, ∀ k, ‖∑ i, term τ k i‖ ≤ B k := by
    refine hnear.mono fun τ hτ k => ?_
    calc
      _ ≤ ∑ i, ‖term τ k i‖ := norm_sum_le _ _
      _ ≤ ∑ i, |Ring.choose s k| * (M i * ∫ z, g i z ∂(μ i)) :=
        sum_le_sum fun i _ => (hseries τ hτ i).1 k
      _ = B k := by simp only [B, mul_sum]
  have hsum : Tendsto (fun τ => ∑' k, ∑ i, term τ k i) (𝓝[>] 0) (𝓝 0) := by
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence (hchoose.mul_right _) hterm hbound
  have hvalue : Tendsto (fun τ => ∑ i, value τ i) (𝓝[>] 0) (𝓝 0) := by
    refine hsum.congr' (hnear.mono fun τ hτ => ?_)
    exact (hasSum_sum (s := univ) fun i _ => (hseries τ hτ i).2).tsum_eq
  have hd' : 4 + 2 * s = d := by dsimp [s]; ring
  simpa only [value, hp, hd'] using hvalue

end

end QED.FourLoop.GroupV.RealDim

end
