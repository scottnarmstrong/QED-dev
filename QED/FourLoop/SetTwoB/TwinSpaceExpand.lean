/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceLargeUnif
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sums and products of expansions at a large second square

An expansion in `1/t` with differentiable coefficients and bounds uniform in `s` near `s₀` is
stable under sums and products. It exists for the averages, for functions of `s`, for `1/(t + c s)`
and for functions which are analytic in `1/t`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Large
variable {U V : Set ℝ} {K K' M M' s₀ : ℝ} {f g : ℝ → ℝ → ℝ} {A B : ℕ → ℝ → ℝ}

namespace Expansion

/-- Smaller domains and larger bounds. -/
theorem weaken (h : Expansion U K M f A) (hV : IsOpen V) (hVU : V ⊆ U) (hK : K ≤ K')
    (hM : M ≤ M') : Expansion V K' M' f A := by
  have k₀ := zero_le_one.trans h.one_le
  have m₀ := h.nonneg
  have up (n : ℕ) : M * K ^ n ≤ M' * K' ^ n := by have := m₀.trans hM; gcongr
  exact ⟨hV, fun s hs => h.pos s (hVU hs), h.one_le.trans hK, m₀.trans hM,
    fun s hs n => (h.coef s (hVU hs) n).trans (up n),
    fun s hs n => (h.coefS s (hVU hs) n).trans (up n), fun s hs => h.diff s (hVU hs),
    fun s hs t ht => h.sum s (hVU hs) t (hK.trans_lt ht)⟩

theorem add (h : Expansion U K M f A) (h' : Expansion U K M' g B) :
    Expansion U K (M + M') (fun s t => f s t + g s t) (fun n s => A n s + B n s) := by
  refine ⟨h.isOpen, h.pos, h.one_le, add_nonneg h.nonneg h'.nonneg, fun s hs n => ?_,
    fun s hs n => ?_, fun s hs n => (h.diff s hs n).fun_add (h'.diff s hs n),
    fun s hs t ht => ?_⟩
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.coef s hs n) (h'.coef s hs n))
  · rw [deriv_fun_add (h.diff s hs n) (h'.diff s hs n), add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.coefS s hs n) (h'.coefS s hs n))
  · simpa only [add_div] using (h.sum s hs t ht).add (h'.sum s hs t ht)

/-- The coefficients of a product. -/
def conv (A B : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal n, A p.1 s * B p.2 s

theorem mul (h : Expansion U K M f A) (h' : Expansion U K M' g B) :
    Expansion U (2 * K) (2 * (M * M')) (fun s t => f s t * g s t) (conv A B) := by
  have k₁ := h.one_le
  have k₀ : 0 < K := zero_lt_one.trans_le k₁
  have m₀ := h.nonneg
  have m₁ := h'.nonneg
  have two (n : ℕ) : ((n : ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have term {x y : ℝ} {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ Finset.antidiagonal n)
      (hx : |x| ≤ M * K ^ p.1) (hy : |y| ≤ M' * K ^ p.2) : |x * y| ≤ M * M' * K ^ n := by
    rw [abs_mul, ← Finset.mem_antidiagonal.mp hp, pow_add]
    exact (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hd (s : ℝ) (hs : s ∈ U) (n : ℕ) : HasDerivAt (conv A B n) (∑ p ∈ Finset.antidiagonal n,
      (deriv (A p.1) s * B p.2 s + A p.1 s * deriv (B p.2) s)) s :=
    HasDerivAt.fun_sum fun p _ => (h.diff s hs p.1).hasDerivAt.fun_mul (h'.diff s hs p.2).hasDerivAt
  refine ⟨h.isOpen, h.pos, by linarith, by positivity, fun s hs n => ?_, fun s hs n => ?_,
    fun s hs n => (hd s hs n).differentiableAt, fun s hs t ht => ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p hp =>
      term hp (h.coef s hs p.1) (h'.coef s hs p.2)).trans ?_)
    rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_pow]
    push_cast
    have := two n
    have a : 0 ≤ M * M' * K ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this a]
  · rw [(hd s hs n).deriv]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p hp =>
      (abs_add_le _ _).trans (add_le_add (term hp (h.coefS s hs p.1) (h'.coef s hs p.2))
        (term hp (h.coef s hs p.1) (h'.coefS s hs p.2)))).trans ?_)
    rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_pow]
    push_cast
    have := two n
    have a : 0 ≤ M * M' * K ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this a]
  · have ht' : K < t := by linarith
    have ht₀ : t ≠ 0 := (k₀.trans ht').ne'
    have s₁ : Summable fun n => ‖A n s / t ^ n‖ := Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => term_le k₀ ht' (h.coef s hs n)) (geometric k₀ ht' M)
    have s₂ : Summable fun n => ‖B n s / t ^ n‖ := Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => term_le k₀ ht' (h'.coef s hs n)) (geometric k₀ ht' M')
    have e := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s₁ s₂
    rw [(h.sum s hs t ht').tsum_eq, (h'.sum s hs t ht').tsum_eq] at e
    rw [e]
    refine (summable_norm_sum_mul_antidiagonal_of_summable_norm s₁ s₂).of_norm.hasSum.congr_fun
      fun n => ?_
    rw [conv, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add, div_mul_div_comm]

end Expansion

/-- An expansion with coefficients `A`, uniform for `s` in some neighbourhood of `s₀`. -/
def Expandable (s₀ : ℝ) (f : ℝ → ℝ → ℝ) (A : ℕ → ℝ → ℝ) : Prop :=
  ∃ U K M, s₀ ∈ U ∧ Expansion U K M f A

namespace Expandable

/-- Two expansions on the same domain. -/
theorem both (h : Expandable s₀ f A) (h' : Expandable s₀ g B) :
    ∃ U K M, s₀ ∈ U ∧ Expansion U K M f A ∧ Expansion U K M g B := by
  obtain ⟨U, K, M, hs, h⟩ := h
  obtain ⟨V, K', M', hs', h'⟩ := h'
  exact ⟨U ∩ V, max K K', max M M', ⟨hs, hs'⟩,
    h.weaken (h.isOpen.inter h'.isOpen) inter_subset_left (le_max_left _ _) (le_max_left _ _),
    h'.weaken (h.isOpen.inter h'.isOpen) inter_subset_right (le_max_right _ _) (le_max_right _ _)⟩

theorem add (h : Expandable s₀ f A) (h' : Expandable s₀ g B) :
    Expandable s₀ (fun s t => f s t + g s t) (fun n s => A n s + B n s) := by
  obtain ⟨U, K, M, hs, a, b⟩ := h.both h'
  exact ⟨U, K, _, hs, a.add b⟩

theorem mul (h : Expandable s₀ f A) (h' : Expandable s₀ g B) :
    Expandable s₀ (fun s t => f s t * g s t) (Expansion.conv A B) := by
  obtain ⟨U, K, M, hs, a, b⟩ := h.both h'
  exact ⟨U, _, _, hs, a.mul b⟩

/-- Another function with the same values, and other names for the coefficients. -/
theorem congr (h : Expandable s₀ f A) (hg : ∀ s t, 0 < s → s < t → g s t = f s t) (hB : B = A) :
    Expandable s₀ g B := by
  subst hB
  obtain ⟨U, K, M, hs, a⟩ := h
  have k₁ := a.one_le
  refine ⟨U ∩ Iio (s₀ + 1), max K (s₀ + 1), M, ⟨hs, lt_add_one s₀⟩, ?_⟩
  have b := a.weaken (a.isOpen.inter isOpen_Iio) (inter_subset_left (t := Iio (s₀ + 1)))
    (le_max_left K (s₀ + 1)) le_rfl
  refine ⟨b.isOpen, b.pos, b.one_le, b.nonneg, b.coef, b.coefS, b.diff, fun s hs t ht => ?_⟩
  rw [hg s t (b.pos s hs) ((show s < s₀ + 1 from hs.2).trans ((le_max_right _ _).trans_lt ht))]
  exact b.sum s hs t ht

/-- The averages. -/
theorem average (hs₀ : 0 < s₀) (i : ℤ) {j k : ℤ} (hjk : 0 ≤ j + k) :
    Expandable s₀ (average i j k) (averageCoef i j k) := by
  obtain ⟨M, h⟩ := average_expansion hs₀ i hjk
  exact ⟨_, _, M, show s₀ ∈ Ioo (s₀ / 2) (2 * s₀) from ⟨by linarith, by linarith⟩, h⟩

/-- A function of `s` alone. -/
theorem param (hs₀ : 0 < s₀) {r : ℝ → ℝ} (hr : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ r s)
    (hc : ContinuousAt (deriv r) s₀) :
    Expandable s₀ (fun s _ => r s) (fun n s => if n = 0 then r s else 0) := by
  have h₁ := hr.self_of_nhds.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one _))
  have h₂ := hc.abs.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨V, hV, hVo, hVs⟩ := eventually_nhds_iff.mp
    ((hr.and (h₁.and h₂)).and (lt_mem_nhds hs₀))
  refine ⟨V, 1, |r s₀| + 1 + (|deriv r s₀| + 1), hVs, hVo, fun s hs => (hV s hs).2, le_rfl,
    by positivity, fun s hs n => ?_, fun s hs n => ?_, fun s hs n => ?_, fun s hs t ht => ?_⟩
  · have a : |r s| < |r s₀| + 1 := (hV s hs).1.2.1
    split_ifs
    · rw [one_pow]; linarith [abs_nonneg (deriv r s₀)]
    · rw [abs_zero]; positivity
  · have a : |deriv r s| < |deriv r s₀| + 1 := (hV s hs).1.2.2
    split_ifs
    · rw [one_pow]; linarith [abs_nonneg (r s₀)]
    · rw [deriv_const, abs_zero]; positivity
  · split_ifs
    · exact (hV s hs).1.1
    · exact differentiableAt_const _
  · refine (hasSum_ite_eq 0 (r s)).congr_fun fun n => ?_
    by_cases h : n = 0 <;> simp [h]

theorem const (hs₀ : 0 < s₀) (c : ℝ) :
    Expandable s₀ (fun _ _ => c) (fun n _ => if n = 0 then c else 0) :=
  param hs₀ (r := fun _ => c) (.of_forall fun _ => differentiableAt_const c) (by
    simpa using continuousAt_const)

/-- The product with a function of `s`. -/
theorem smul (hs₀ : 0 < s₀) (h : Expandable s₀ f A) {r : ℝ → ℝ}
    (hr : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ r s) (hc : ContinuousAt (deriv r) s₀) :
    Expandable s₀ (fun s t => r s * f s t) (fun n s => r s * A n s) := by
  refine ((param hs₀ hr hc).mul h).congr (fun _ _ _ _ => rfl) ?_
  funext n s
  rw [Expansion.conv, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨a, b⟩ hp hne
    have : a ≠ 0 := fun h0 => hne (by
      have := Finset.mem_antidiagonal.mp hp
      simp only at this
      rw [h0, zero_add] at this
      rw [h0, this])
    simp [this]
  · intro hn
    simp at hn

/-- A power series in `1/t` which begins with the power `1` may be multiplied by `t`. -/
theorem shift (h : Expandable s₀ f A) (h₀ : ∀ s, A 0 s = 0) :
    Expandable s₀ (fun s t => t * f s t) (fun n => A (n + 1)) := by
  obtain ⟨U, K, M, hs, a⟩ := h
  have k₁ := a.one_le
  have m₀ := a.nonneg
  have e (n : ℕ) : M * K ^ (n + 1) = M * K * K ^ n := by ring
  refine ⟨U, K, M * K, hs, a.isOpen, a.pos, k₁, by positivity,
    fun s hs n => (a.coef s hs (n + 1)).trans_eq (e n),
    fun s hs n => (a.coefS s hs (n + 1)).trans_eq (e n), fun s hs n => a.diff s hs (n + 1),
    fun s hs t ht => ?_⟩
  have ht₀ : t ≠ 0 := by linarith
  have := (hasSum_nat_add_iff' 1).mpr (a.sum s hs t ht)
  simp only [Finset.sum_range_one, h₀, zero_div, sub_zero] at this
  refine (this.mul_left t).congr_fun fun n => ?_
  rw [pow_succ]
  field_simp

/-- The function `1/t`. -/
theorem inv (hs₀ : 0 < s₀) :
    Expandable s₀ (fun _ t => t⁻¹) (fun n _ => if n = 1 then 1 else 0) := by
  refine ⟨Ioi 0, 1, 1, hs₀, isOpen_Ioi, fun _ hs => hs, le_rfl, zero_le_one, fun s _ n => ?_,
    fun s _ n => ?_, fun s _ n => ?_, fun s _ t ht => ?_⟩
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> exact differentiableAt_const _
  · refine (hasSum_ite_eq 1 t⁻¹).congr_fun fun n => ?_
    by_cases h : n = 1 <;> simp [h]

/-- The function `1/(t + c s)`. -/
theorem pole (hs₀ : 0 < s₀) {c : ℝ → ℝ} (hr : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ c s)
    (hc : ContinuousAt (deriv c) s₀) :
    Expandable s₀ (fun s t => (t + c s)⁻¹) (fun n s => if n = 0 then 0 else (-c s) ^ (n - 1)) := by
  have h₁ := hr.self_of_nhds.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one _))
  have h₂ := hc.abs.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨V, hV, hVo, hVs⟩ := eventually_nhds_iff.mp
    ((hr.and (h₁.and h₂)).and (lt_mem_nhds hs₀))
  set R := |c s₀| + 1 with hR
  set D := |deriv c s₀| + 1 with hD
  have r₁ : 1 ≤ R := by rw [hR]; linarith [abs_nonneg (c s₀)]
  have d₁ : 1 ≤ D := by rw [hD]; linarith [abs_nonneg (deriv c s₀)]
  have two (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  have hd (s : ℝ) (hs : s ∈ V) (n : ℕ) :
      HasDerivAt (fun s => (-c s) ^ n) (n * (-c s) ^ (n - 1) * -deriv c s) s :=
    ((hV s hs).1.1.hasDerivAt.neg).fun_pow n
  refine ⟨V, 2 * R, D, hVs, hVo, fun s hs => (hV s hs).2, by linarith, by linarith,
    fun s hs n => ?_, fun s hs n => ?_, fun s hs n => ?_, fun s hs t ht => ?_⟩
  · have a : |c s| ≤ R := (hV s hs).1.2.1.le
    split_ifs with h
    · rw [abs_zero]; positivity
    · rw [abs_pow, abs_neg]
      calc |c s| ^ (n - 1) ≤ R ^ (n - 1) := by gcongr
        _ ≤ R ^ n := pow_le_pow_right₀ r₁ (Nat.sub_le n 1)
        _ ≤ 1 * (2 * R) ^ n := by rw [one_mul]; gcongr; linarith
        _ ≤ D * (2 * R) ^ n := by gcongr
  · have a : |c s| ≤ R := (hV s hs).1.2.1.le
    have b : |deriv c s| ≤ D := (hV s hs).1.2.2.le
    split_ifs with h
    · rw [deriv_const, abs_zero]; positivity
    · rw [(hd s hs (n - 1)).deriv, abs_mul, abs_mul, abs_pow, abs_neg, abs_neg, Nat.abs_cast]
      calc ((n - 1 : ℕ) : ℝ) * |c s| ^ (n - 1 - 1) * |deriv c s| ≤
          2 ^ n * R ^ n * D := by
            have h₁ : ((n - 1 : ℕ) : ℝ) ≤ 2 ^ n := (two _).trans
              (pow_le_pow_right₀ one_le_two (Nat.sub_le n 1))
            have h₂ : |c s| ^ (n - 1 - 1) ≤ R ^ n := (pow_le_pow_left₀ (abs_nonneg _) a _).trans
              (pow_le_pow_right₀ r₁ (by omega))
            gcongr
        _ = D * (2 * R) ^ n := by rw [mul_pow]; ring
  · split_ifs with h
    · exact differentiableAt_const _
    · exact (hd s hs (n - 1)).differentiableAt
  · have a : |c s| ≤ R := (hV s hs).1.2.1.le
    have ht₀ : 0 < t := by linarith
    have hq : |-c s / t| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos ht₀, div_lt_one ht₀]; linarith
    have hs₁ : t + c s ≠ 0 := by have := (abs_le.mp a).1; linarith
    have key := (hasSum_geometric_of_abs_lt_one hq).mul_left t⁻¹
    rw [← hasSum_nat_add_iff' 1]
    rw [Finset.sum_range_one, ite_eq_left rfl, zero_div, sub_zero]
    have e : (t + c s)⁻¹ = t⁻¹ * (1 - -c s / t)⁻¹ := by
      rw [← mul_inv]; congr 1; field_simp; ring
    rw [e]
    refine key.congr_fun fun n => ?_
    rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, div_pow, pow_succ]
    field_simp

/-- A function which is analytic in `1/t`. The first two coefficients are the value and the
derivative at zero. -/
theorem analytic {G : ℝ → ℝ} (hG : AnalyticAt ℝ G 0) :
    ∃ a : ℕ → ℝ, a 0 = G 0 ∧ a 1 = deriv G 0 ∧
      ∀ s₀, 0 < s₀ → Expandable s₀ (fun _ t => G t⁻¹) (fun n _ => a n) := by
  obtain ⟨p, hp'⟩ := hG
  have hd := hp'.deriv
  obtain ⟨r, hp⟩ := hp'
  obtain ⟨q, hq₀, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hq₁ : 0 < q := by exact_mod_cast hq₀
  obtain ⟨C, hC, hb⟩ := p.norm_mul_pow_le_of_lt_radius (hq.trans_le hp.r_le)
  refine ⟨p.coeff, hp.coeff_zero 1, hd.symm, fun s₀ hs₀ => ⟨Ioi 0, max 1 (q : ℝ)⁻¹, C, hs₀,
    isOpen_Ioi, fun _ hs => hs, le_max_left _ _,
    hC.le, fun s _ n => ?_, fun s _ n => ?_, fun s _ n => differentiableAt_const _,
    fun s _ t ht => ?_⟩⟩
  · have h := hb n
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, Real.norm_eq_abs,
      ← le_div_iff₀ (by positivity), div_eq_mul_inv, ← inv_pow] at h
    exact h.trans (by gcongr; exact le_max_right _ _)
  · rw [deriv_const, abs_zero]; positivity
  · have ht₀ : 0 < t := zero_lt_one.trans ((le_max_left _ _).trans_lt ht)
    have hy : t⁻¹ < q := inv_lt_of_inv_lt₀ (by exact_mod_cast hq₁) ((le_max_right _ _).trans_lt ht)
    have h := hp.hasSum (y := t⁻¹) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      exact ((ENNReal.ofReal_lt_coe_iff (by positivity)).mpr hy).trans hq)
    rw [zero_add] at h
    refine h.congr_fun fun n => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, inv_pow]
    ring

end Expandable
end Large
end
end QED.ChainPilot.Twin.Space
end
