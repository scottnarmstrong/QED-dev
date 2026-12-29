/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Limits of a function with powers and logarithms

* `exists_tendsto_left`, `exists_tendsto_right`, `exists_tendsto_atTop`: a function with a bounded
  derivative has limits at the ends of an interval, and a function with a derivative of the size
  `1 / x ^ 2` has a limit at infinity;
* `coeff_eq_zero`: if a finite sum of the functions `x ^ k * log x ^ b` with `k ≤ 0` has a limit at
  `0`, then only the constant term is there.

Together: a row whose residual is bounded has a limit on every solution, and this limit is the
constant term of the expansion. No relation between the coefficients has to be tested.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Set

/-! ### The limits exist -/

/-- A function with a bounded derivative on an open interval has a limit within the interval at
every point `y`. -/
theorem exists_tendsto_of_deriv_le {φ φ' : ℝ → ℝ} {a b K : ℝ}
    (h : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x) (hK : ∀ x ∈ Ioo a b, |φ' x| ≤ K) (y : ℝ) :
    ∃ L, Tendsto φ (𝓝[Ioo a b] y) (𝓝 L) := by
  have h1 : LipschitzOnWith K.toNNReal φ (Ioo a b) :=
    (convex_Ioo a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx => (h x hx).hasDerivWithinAt) fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
        exact (hK x hx).trans (Real.le_coe_toNNReal K)
  obtain ⟨g, hg, h2⟩ := h1.extend_real
  refine ⟨g y, ((hg.continuous.tendsto y).mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (h2 hx).symm

/-- A function with a bounded derivative has a limit at the first point. -/
theorem exists_tendsto_right {φ φ' : ℝ → ℝ} {a b K : ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x) (hK : ∀ x ∈ Ioo a b, |φ' x| ≤ K) :
    ∃ L, Tendsto φ (𝓝[>] a) (𝓝 L) := by
  rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
  exact exists_tendsto_of_deriv_le h hK a

/-- A function with a bounded derivative has a limit at the last point. -/
theorem exists_tendsto_left {φ φ' : ℝ → ℝ} {a b K : ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x) (hK : ∀ x ∈ Ioo a b, |φ' x| ≤ K) :
    ∃ L, Tendsto φ (𝓝[<] b) (𝓝 L) := by
  rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
  exact exists_tendsto_of_deriv_le h hK b

/-- A function with a derivative of the size `1 / x ^ 2` has a limit at infinity. -/
theorem exists_tendsto_atTop {φ φ' : ℝ → ℝ} {a K : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ Ioi a, HasDerivAt φ (φ' x) x) (hK : ∀ x ∈ Ioi a, |φ' x| ≤ K / x ^ 2) :
    ∃ L, Tendsto φ atTop (𝓝 L) := by
  have h0 (y : ℝ) (hy : y ∈ Ioo 0 a⁻¹) : a < y⁻¹ := (lt_inv_comm₀ ha hy.1).2 hy.2
  obtain ⟨L, hL⟩ := exists_tendsto_right (φ := fun y => φ y⁻¹)
    (φ' := fun y => φ' y⁻¹ * -(y ^ 2)⁻¹) (K := K) (inv_pos.2 ha)
    (fun y hy => (h _ (h0 y hy)).comp y (hasDerivAt_inv hy.1.ne')) fun y hy => by
      have h1 : 0 < y ^ 2 := pow_pos hy.1 2
      have h2 := hK _ (h0 y hy)
      rw [inv_pow, div_inv_eq_mul] at h2
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 h1), ← div_eq_mul_inv]
      exact (div_le_iff₀ h1).2 h2
  exact ⟨L, (hL.comp tendsto_inv_atTop_nhdsGT_zero).congr fun x => by simp⟩

/-! ### Only the constant term has a limit -/

/-- The power `k` of the variable times the power `b` of its logarithm. -/
noncomputable def powLog (q : ℝ × ℕ) (x : ℝ) : ℝ := x ^ q.1 * Real.log x ^ q.2

/-- The function `powLog (0, 0)` is the constant `1`. -/
@[simp] theorem powLog_zero (x : ℝ) : powLog (0, 0) x = 1 := by simp [powLog]

/-- At `0` from the right, `(log x ^ b)⁻¹` tends to `1` if `b = 0`, and to `0` otherwise. -/
theorem tendsto_inv_log_pow (b : ℕ) :
    Tendsto (fun x => (Real.log x ^ b)⁻¹) (𝓝[>] 0) (𝓝 (if b = 0 then 1 else 0)) := by
  split_ifs with h
  · simp [h]
  · have h1 := (Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot).pow b
    rw [zero_pow h] at h1
    exact h1.congr fun x => by simp

/-- A positive power is smaller than every power of the logarithm. -/
theorem tendsto_rpow_mul_log_pow {c : ℝ} (hc : 0 < c) (b : ℕ) :
    Tendsto (fun x : ℝ => x ^ c * Real.log x ^ b) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_log_mul_rpow_nhdsGT_zero (r := c / (b + 1)) (by positivity)).pow b
  have h2 : Tendsto (fun x : ℝ => x ^ (c / (b + 1))) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (Real.continuousAt_rpow_const (0 : ℝ) (c / (b + 1)) (.inr (by positivity))).tendsto
    rw [Real.zero_rpow (by positivity)] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 < x := hx
  rw [mul_pow, mul_assoc, ← pow_succ, ← Real.rpow_natCast (x ^ (c / (b + 1))),
    ← Real.rpow_mul hx.le, mul_comm]
  congr 2
  push_cast
  field_simp

/-- The function `q'` is smaller than `q` at `0`. -/
def Below (q' q : ℝ × ℕ) : Prop := q.1 < q'.1 ∨ q'.1 = q.1 ∧ q'.2 < q.2

/-- If `q'` is below `q`, then the quotient of `powLog q'` by `powLog q` tends to zero at `0` from
the right. -/
theorem tendsto_div_powLog {q q' : ℝ × ℕ} (h : Below q' q) :
    Tendsto (fun x => powLog q' x * (powLog q x)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have key : ∀ᶠ x : ℝ in 𝓝[>] 0, powLog q' x * (powLog q x)⁻¹ =
      x ^ (q'.1 - q.1) * Real.log x ^ q'.2 * (Real.log x ^ q.2)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : 0 < x := hx
    rw [powLog, powLog, Real.rpow_sub hx, mul_inv]
    ring
  rw [tendsto_congr' key]
  rcases h with h | ⟨h, h'⟩
  · simpa using (tendsto_rpow_mul_log_pow (sub_pos.2 h) q'.2).mul (tendsto_inv_log_pow q.2)
  · have h1 := tendsto_inv_log_pow (q.2 - q'.2)
    rw [ite_eq_right (by omega)] at h1
    refine h1.congr' ?_
    have h2 := Real.tendsto_log_nhdsGT_zero.eventually (eventually_ne_atBot 0)
    filter_upwards [h2] with x hx
    rw [h, sub_self, Real.rpow_zero, one_mul]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h'
    rw [hd, show q'.2 + d + 1 - q'.2 = d + 1 by omega, add_assoc, pow_add]
    field_simp
    ring

/-- **Only the constant term.** If a finite sum of functions `x ^ k * log x ^ b` with `k ≤ 0` has a
limit at `0`, then all its coefficients vanish, except that of the constant function. -/
theorem coeff_eq_zero {S : Finset (ℝ × ℕ)} (hS : ∀ q ∈ S, q.1 ≤ 0) {c : ℝ × ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun x => ∑ q ∈ S, c q * powLog q x) (𝓝[>] 0) (𝓝 L)) :
    ∀ q ∈ S, q ≠ (0, 0) → c q = 0 := by
  classical
  by_contra! h1
  -- the largest function with a coefficient that is not zero
  let S' := S.filter fun q => c q ≠ 0
  obtain ⟨q₁, hq₁, h2, h3⟩ := h1
  obtain ⟨q, hq, hmax⟩ := S'.exists_max_image (fun q => toLex (-q.1, q.2))
    ⟨q₁, Finset.mem_filter.2 ⟨hq₁, h3⟩⟩
  obtain ⟨hqS, hqc⟩ := Finset.mem_filter.1 hq
  have hlt (q' : ℝ × ℕ) (hq' : q' ∈ S') (hne : q' ≠ q) : Below q' q := by
    rcases (Prod.Lex.toLex_le_toLex.1 (hmax q' hq')) with h4 | ⟨h4, h5⟩
    · exact .inl (neg_lt_neg_iff.1 h4)
    · have h4 : q'.1 = q.1 := neg_injective h4
      exact .inr ⟨h4, lt_of_le_of_ne h5 fun h6 => hne (Prod.ext h4 h6)⟩
  have hq0 : Below (0, 0) q := by
    have h4 : q ≠ (0, 0) := fun h5 => by
      have h6 := hlt q₁ (Finset.mem_filter.2 ⟨hq₁, h3⟩) (h5 ▸ h2)
      have h7 := hS q₁ hq₁
      rw [h5] at h6
      rcases h6 with h6 | ⟨-, h6⟩
      · exact absurd h6 (not_lt.2 h7)
      · exact absurd h6 (Nat.not_lt_zero _)
    rcases lt_or_eq_of_le (hS q hqS) with h5 | h5
    · exact .inl h5
    · exact .inr ⟨h5.symm, Nat.pos_of_ne_zero fun h6 => h4 (Prod.ext h5 h6)⟩
  -- the sum, divided by this function
  have e1 := h.mul (tendsto_div_powLog hq0)
  rw [mul_zero] at e1
  have e2 : Tendsto (fun x => ∑ q' ∈ S, c q' * (powLog q' x * (powLog q x)⁻¹)) (𝓝[>] 0)
      (𝓝 (∑ q' ∈ S, if q' = q then c q else 0)) := by
    refine tendsto_finsetSum _ fun q' hq' => ?_
    split_ifs with h4
    · subst h4
      have h5 : ∀ᶠ x : ℝ in 𝓝[>] 0, c q' * (powLog q' x * (powLog q' x)⁻¹) = c q' := by
        have h6 := Real.tendsto_log_nhdsGT_zero.eventually (eventually_ne_atBot 0)
        filter_upwards [h6, self_mem_nhdsWithin] with x h7 h8
        have h8 : 0 < x := h8
        rw [mul_inv_cancel₀, mul_one]
        exact mul_ne_zero (Real.rpow_pos_of_pos h8 _).ne' (pow_ne_zero _ h7)
      exact (tendsto_congr' h5).2 tendsto_const_nhds
    · by_cases h5 : c q' = 0
      · simp [h5]
      · simpa using (tendsto_div_powLog
          (hlt q' (Finset.mem_filter.2 ⟨hq', h5⟩) h4)).const_mul (c q')
  rw [Finset.sum_ite_eq' S q, ite_eq_left hqS] at e2
  refine hqc (tendsto_nhds_unique e2 (e1.congr fun x => ?_))
  rw [powLog_zero, one_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q' _ => mul_assoc _ _ _

/-- The limit is the coefficient of the constant function. A remainder that tends to zero is
allowed. -/
theorem limit_eq_coeff {S : Finset (ℝ × ℕ)} (hS : ∀ q ∈ S, q.1 ≤ 0) {c : ℝ × ℕ → ℝ} {L : ℝ}
    {φ : ℝ → ℝ} (h : Tendsto φ (𝓝[>] 0) (𝓝 L))
    (hr : Tendsto (fun x => φ x - ∑ q ∈ S, c q * powLog q x) (𝓝[>] 0) (𝓝 0)) :
    (∀ q ∈ S, q ≠ (0, 0) → c q = 0) ∧ L = if (0, 0) ∈ S then c (0, 0) else 0 := by
  have h1 := h.sub hr
  simp only [sub_sub_cancel, sub_zero] at h1
  have h2 := coeff_eq_zero hS h1
  refine ⟨h2, tendsto_nhds_unique h1 ?_⟩
  have h3 (x : ℝ) : ∑ q ∈ S, c q * powLog q x = if (0, 0) ∈ S then c (0, 0) else 0 := by
    rw [← Finset.sum_ite_eq' S (0, 0) c]
    refine Finset.sum_congr rfl fun q hq => ?_
    split_ifs with h4
    · rw [h4, powLog_zero, mul_one]
    · rw [h2 q hq h4, zero_mul]
  simp only [h3]
  exact tendsto_const_nhds

/-- **The limit is the finite part.** A sum of finitely many functions `x ^ k * log x ^ b`, with
any powers `k`, and of a remainder that tends to zero: if it has a limit at `0`, then this is the
sum of the coefficients with `k = 0` and `b = 0`. -/
theorem limit_eq_sum {α : Type*} {I : Finset α} {k : α → ℝ} {b : α → ℕ} {d : α → ℝ} {L : ℝ}
    {φ : ℝ → ℝ} (h : Tendsto φ (𝓝[>] 0) (𝓝 L))
    (hr : Tendsto (fun x => φ x - ∑ i ∈ I, d i * powLog (k i, b i) x) (𝓝[>] 0) (𝓝 0)) :
    L = ∑ i ∈ I, if k i = 0 ∧ b i = 0 then d i else 0 := by
  classical
  let J := I.filter fun i => k i ≤ 0
  let key (i : α) : ℝ × ℕ := (k i, b i)
  let c (q : ℝ × ℕ) : ℝ := ∑ i ∈ J with key i = q, d i
  -- the positive powers tend to zero
  have h1 : Tendsto (fun x => ∑ i ∈ I with ¬k i ≤ 0, d i * powLog (k i, b i) x) (𝓝[>] 0)
      (𝓝 0) := by
    have h2 := tendsto_finsetSum (I.filter fun i => ¬k i ≤ 0) fun i hi =>
      (tendsto_rpow_mul_log_pow (not_le.1 (Finset.mem_filter.1 hi).2) (b i)).const_mul (d i)
    simp only [mul_zero, Finset.sum_const_zero] at h2
    exact h2
  have h2 (x : ℝ) : ∑ q ∈ J.image key, c q * powLog q x = ∑ i ∈ J, d i * powLog (k i, b i) x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := key) fun i hi => Finset.mem_image_of_mem key hi]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [← (Finset.mem_filter.1 hi).2]
  have h3 := limit_eq_coeff (S := J.image key) (c := c) (fun q hq => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    exact (Finset.mem_filter.1 hi).2) h (by
      have h4 := hr.add h1
      rw [add_zero] at h4
      refine h4.congr fun x => ?_
      rw [h2, ← Finset.sum_filter_add_sum_filter_not I fun i => k i ≤ 0]
      ring)
  have h4 : c (0, 0) = ∑ i ∈ I, if k i = 0 ∧ b i = 0 then d i else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [J, key, Finset.mem_filter, Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1.le⟩, h.2⟩⟩
  rw [h3.2, ← h4]
  split_ifs with h5
  · rfl
  · refine (Finset.sum_eq_zero fun i hi => absurd ?_ h5).symm
    obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_image.2 ⟨i, h6, h7⟩

end QED.FourLoop.Passage
