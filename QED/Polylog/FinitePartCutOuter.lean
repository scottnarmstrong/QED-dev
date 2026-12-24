/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartCut
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# The outer variable of an iterated finite part

The finite part in `g`, where `w = x (2 + x)` and `x = 1 / g`, differs from the finite part in `w`
by `∫₀^{log 2} P`, with `P` the tail at `w = 0` of the inner finite part. For a density that
vanishes at `w = 0` with `s` fixed, `P` is a finite part of the profiles at the origin.

* `WexpMem.normal`: the normal form of the class for the slopes `0` and `1`;
* `WexpMem.origin`: a density that vanishes at `w = 0` is `∑ Y ^ k A_k (X + Y)` up to a small term;
* `cut_outer_tail`: the tail `P`;
* `HasIterFP.of_outer_quad`: from `g` to `w`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

variable {f : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {a : ℝ}

/-- The normal form for the slopes `0` and `1`. -/
theorem WexpMem.normal (hf : WexpMem {0, 1} f) : ∃ N₀, ∀ N ≥ N₀, ∃ (a b : ℕ → ℝ → ℝ)
    (ε : ℝ) (s : ℝ → ℝ → ℝ), (∀ k, WexpE (a k)) ∧ (∀ k, WexpE (b k)) ∧ ε < 0 ∧ WexpFam ε s ∧
      ∀ X Y, 0 ≤ Y → f X Y = ∑ k ∈ Finset.range N, Y ^ k * a k X +
        ∑ k ∈ Finset.range N, Y ^ k * b k (X + Y) + s X Y := by
  have z : ∀ k, WexpE ((0 : ℕ → ℝ → ℝ) k) := fun _ => WexpE.const 0
  have zs : WexpFam (-1) fun _ _ => (0 : ℝ) :=
    ⟨measurable_const, fun _ _ => continuous_const, ⟨_, .zero, by simpa using WexpRate.zero⟩,
      ⟨_, .zero, by simpa using WexpRate.zero⟩⟩
  induction hf with
  | @ray k m hm h hh =>
    refine ⟨k + 1, fun N hN => ?_⟩
    have e (F : ℝ → ℝ) (Y x : ℝ) (hF : F = h) : ∑ j ∈ Finset.range N,
        Y ^ j * (if j = k then F else 0) x = Y ^ k * h x := by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj])
        (fun hk => absurd (Finset.mem_range.2 (by omega)) hk)]
      simp [hF]
    have hi : ∀ j, WexpE (if j = k then h else 0) := fun j => by
      split_ifs
      · exact hh
      · exact WexpE.const 0
    rcases hm with rfl | rfl
    · exact ⟨fun j => if j = k then h else 0, 0, -1, _, hi, z, by norm_num, zs, fun X Y _ => by
        rw [e h Y X rfl]; simp⟩
    · exact ⟨0, fun j => if j = k then h else 0, -1, _, z, hi, by norm_num, zs, fun X Y _ => by
        rw [e h Y (X + Y) rfl]; simp⟩
  | @small ε hε s hs => exact ⟨0, fun N _ => ⟨0, 0, ε, s, z, z, hε, hs, fun X Y _ => by simp⟩⟩
  | add _ _ h1 h2 =>
    obtain ⟨N₁, h1⟩ := h1
    obtain ⟨N₂, h2⟩ := h2
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    obtain ⟨a, b, ε, s, ha, hb, hε, hs, h1⟩ := h1 N ((le_max_left _ _).trans hN)
    obtain ⟨a', b', ε', s', ha', hb', hε', hs', h2⟩ := h2 N ((le_max_right _ _).trans hN)
    refine ⟨fun k X => a k X + a' k X, fun k X => b k X + b' k X, max ε ε', _,
      fun k => (ha k).add (ha' k), fun k => (hb k).add (hb' k), max_lt hε hε',
      (hs.mono (le_max_left _ _)).add (hs'.mono (le_max_right _ _)), fun X Y hY => ?_⟩
    beta_reduce
    rw [h1 X Y hY, h2 X Y hY]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  | congr _ hfg h1 =>
    obtain ⟨N₀, h1⟩ := h1
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨a, b, ε, s, ha, hb, hε, hs, h1⟩ := h1 N hN
    exact ⟨a, b, ε, s, ha, hb, hε, hs, fun X Y hY => hfg X Y hY ▸ h1 X Y hY⟩

/-- A small term tends to zero along every line. -/
theorem WexpFam.along {s : ℝ → ℝ → ℝ} (hs : WexpFam a s) (ha : a < 0) (T b : ℝ) :
    Tendsto (fun Y => s (T + b * Y) Y) atTop (𝓝 0) := by
  have h1 : 0 < |b| + 1 := by positivity
  set ε := -a / 2 / (|b| + 1) with hε
  have h3 : ε * (|b| + 1) = -a / 2 := by rw [hε]; field_simp
  have h4 : 0 < ε := div_pos (by linarith) h1
  obtain ⟨C, hC, h2⟩ := hs.grow ε h4
  have h5 : Tendsto (fun Y => C * exp (ε * |T|) * exp (-(-a / 2 * Y))) atTop (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < -a / 2 by linarith))).const_mul (C * exp (ε * |T|))
    simpa [Function.comp_def] using this
  refine squeeze_zero_norm' ?_ h5
  filter_upwards [eventually_ge_atTop 0] with Y hY
  rw [Real.norm_eq_abs, mul_assoc C, ← exp_add]
  refine (h2 _ Y hY).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC)
  have h5 : |T + b * Y| ≤ |T| + |b| * Y := by
    simpa [abs_mul, abs_of_nonneg hY] using abs_add_le T (b * Y)
  have h6 := mul_le_mul_of_nonneg_left h5 h4.le
  nlinarith

theorem WexpRate.pow_tendsto (hr : WexpRate (-1) 0 fun X _ => h X) (k : ℕ) (T : ℝ) :
    Tendsto (fun Y => Y ^ k * h (T + Y)) atTop (𝓝 0) := by
  obtain ⟨e, he, h1⟩ := hr
  obtain ⟨C, hC, h1⟩ := h1 _ (half_pos he) (half_lt_self he)
  have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k _ (half_pos he)).const_mul
    (C * exp (-(e / 2 * T)))
  simp only [mul_zero, rpow_natCast] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop 0] with Y hY
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hY]
  refine (mul_le_mul_of_nonneg_left (h1 (T + Y) 0 le_rfl) (by positivity)).trans (le_of_eq ?_)
  rw [show -1 * (e / 2) * (T + Y) + 0 * 0 = -(e / 2 * T) + -(e / 2) * Y by ring, exp_add]
  ring

/-- A polynomial that tends to zero vanishes. -/
theorem poly_eq_zero_of_tendsto {p : Polynomial ℝ}
    (hp : Tendsto (fun Y => p.eval Y) atTop (𝓝 0)) : p = 0 :=
  Polynomial.leadingCoeff_eq_zero.1 ((Polynomial.tendsto_nhds_iff _).1 hp).1

theorem cut_sum_ite {K N : ℕ} (hKN : K ≤ N) (c d : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, c k * (if k < K then d k else 0) =
      ∑ k ∈ Finset.range K, c k * d k := by
  rw [← Finset.sum_subset (Finset.range_mono hKN) fun k _ hk => by
    simp [Finset.mem_range.not.1 hk]]
  exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.1 hk]

/-- **At the origin.** If `f` vanishes as `Y → ∞` at fixed `X`, only the ray of slope `1` stays,
and its coefficients are the limits along that ray. -/
theorem WexpMem.origin (hf : WexpMem {0, 1} f)
    (hv : ∀ X, Tendsto (fun Y => f X Y) atTop (𝓝 0)) {K : ℕ} {A : ℕ → ℝ → ℝ}
    (hA : ∀ T, Tendsto (fun Y => f (T - Y) Y - ∑ k ∈ Finset.range K, Y ^ k * A k T) atTop (𝓝 0)) :
    (∀ k < K, WexpE (A k) ∧ WexpRate (-1) 0 fun X _ => A k X) ∧
      ∃ ε < 0, ∃ s, WexpFam ε s ∧ ∀ X Y, 0 ≤ Y →
        f X Y = ∑ k ∈ Finset.range K, Y ^ k * A k (X + Y) + s X Y := by
  obtain ⟨N₀, h1⟩ := hf.normal
  obtain ⟨a, b, ε, s, ha, hb, hε, hs, h1⟩ := h1 (max N₀ K) (le_max_left _ _)
  have hKN : K ≤ max N₀ K := le_max_right _ _
  set N := max N₀ K
  choose P Q _ hQ using fun k => (hb k).expansion
  -- the slope `0` cancels the tails of the slope `1`
  have key1 (X Y : ℝ) : ∑ k ∈ Finset.range N, Y ^ k * a k X +
      ∑ k ∈ Finset.range N, Y ^ k * (Q k).eval (X + Y) = 0 := by
    set R : Polynomial ℝ := ∑ k ∈ Finset.range N, .X ^ k * .C (a k X) +
      ∑ k ∈ Finset.range N, .X ^ k * (Q k).comp (.C X + .X) with hR
    have e (Y : ℝ) : R.eval Y = ∑ k ∈ Finset.range N, Y ^ k * a k X +
        ∑ k ∈ Finset.range N, Y ^ k * (Q k).eval (X + Y) := by
      simp only [hR, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp]
    have h2 : R = 0 := poly_eq_zero_of_tendsto (by
      have t1 : Tendsto (fun Y => ∑ k ∈ Finset.range N,
          Y ^ k * (b k (X + Y) - (Q k).eval (X + Y))) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.range N) fun k _ => (hQ k).pow_tendsto k X
      have t2 := hs.along hε X 0
      have t3 := ((hv X).sub t1).sub t2
      simp only [sub_zero] at t3
      refine t3.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with Y hY
      rw [e, h1 X Y hY]
      simp only [mul_sub, Finset.sum_sub_distrib, zero_mul, add_zero]
      ring)
    rw [← e, h2, Polynomial.eval_zero]
  have h2 (X Y : ℝ) (hY : 0 ≤ Y) : f X Y = ∑ k ∈ Finset.range N,
      Y ^ k * (b k (X + Y) - (Q k).eval (X + Y)) + s X Y := by
    rw [h1 X Y hY]
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination key1 X Y
  -- the coefficients
  have key2 (T : ℝ) (k : ℕ) (hk : k < N) :
      b k T - (Q k).eval T = if k < K then A k T else 0 := by
    set c : ℕ → ℝ := fun k => (b k T - (Q k).eval T) - if k < K then A k T else 0 with hc
    set R : Polynomial ℝ := ∑ k ∈ Finset.range N, .monomial k (c k) with hR
    have h3 : R = 0 := poly_eq_zero_of_tendsto (by
      have t2 := hs.along hε T (-1)
      have t3 := (hA T).sub t2
      simp only [sub_zero] at t3
      refine t3.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with Y hY
      rw [h2 _ Y hY, ← cut_sum_ite hKN, sub_add_cancel, show T + -1 * Y = T - Y by ring]
      simp only [hR, hc, Polynomial.eval_finsetSum, Polynomial.eval_monomial, sub_mul,
        Finset.sum_sub_distrib, mul_comm (Y ^ _)]
      ring)
    have h4 : R.coeff k = c k := by
      simp [hR, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hk]
    rw [h3, Polynomial.coeff_zero] at h4
    exact sub_eq_zero.1 h4.symm
  refine ⟨fun k hk => ?_, ε, hε, s, hs, fun X Y hY => ?_⟩
  · have e : A k = fun X => b k X + -1 * (Q k).eval X := by
      funext X
      have := key2 X k (hk.trans_le hKN)
      rw [ite_eq_left hk] at this
      rw [← this]
      ring
    refine ⟨e ▸ (hb k).add ((WexpE.const (-1)).mul (WexpE.poly (Q k))), ?_⟩
    exact (hQ k).congr fun X Y _ => by rw [e]; ring
  · rw [h2 X Y hY, ← cut_sum_ite hKN]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [key2 _ k (Finset.mem_range.1 hk)]

/-! ### Translation of the first coordinate -/

theorem WexpPoly.shift_line (hf : WexpPoly a f) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    WexpPoly (a + δ) fun X Y => f (X + b * Y) Y := by
  induction hf with
  | mono k c hc C h =>
    have h1 : WexpPoly a fun _ Y => c Y := by simpa using WexpPoly.mono 0 c hc C h
    simpa using h1.mul (WexpTame.ray (.X ^ k) b δ hδ)
  | add _ _ h1 h2 => exact h1.add h2

theorem WexpRate.shift_line {ς : ℝ} (hf : WexpRate ς a f) (hς : ς = 1 ∨ ς = -1) (b : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : WexpRate ς (a + δ) fun X Y => f (X + b * Y) Y := by
  obtain ⟨e, he, hf⟩ := hf
  refine ⟨min e (δ / (|b| + 1)), lt_min he (by positivity), fun ε h1 h2 => ?_⟩
  obtain ⟨C, hC, hf⟩ := hf ε h1 (h2.trans_le (min_le_left _ _))
  refine ⟨C, hC, fun X Y hY => (hf (X + b * Y) Y hY).trans ?_⟩
  have h3 : ε * (|b| + 1) < δ := (lt_div_iff₀ (by positivity)).1 (h2.trans_le (min_le_right _ _))
  have h4 : ς * b ≤ |b| := by
    rcases hς with rfl | rfl
    · simpa using le_abs_self b
    · simpa using neg_abs_le b |> neg_le_neg
  have h5 : ς * ε * b * Y ≤ δ * Y := by
    refine mul_le_mul_of_nonneg_right ?_ hY
    nlinarith
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hC

theorem WexpFam.shift_line (hf : WexpFam a f) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    WexpFam (a + δ) fun X Y => f (X + b * Y) Y := by
  obtain ⟨P, hP, h1⟩ := hf.left
  obtain ⟨Q, hQ, h2⟩ := hf.right
  exact ⟨hf.meas.comp ((measurable_fst.add (measurable_const.mul measurable_snd)).prodMk
      measurable_snd), fun Y hY => (hf.cont Y hY).comp (by fun_prop),
    ⟨_, hP.shift_line b hδ, h1.shift_line (.inl rfl) b hδ⟩,
    ⟨_, hQ.shift_line b hδ, h2.shift_line (.inr rfl) b hδ⟩⟩

/-- The class in the coordinate `X + b Y`. -/
theorem WexpMem.shift_line {M M' : Set ℝ} (hf : WexpMem M f) (b : ℝ) (hM : ∀ m ∈ M, b + m ∈ M') :
    WexpMem M' fun X Y => f (X + b * Y) Y := by
  induction hf with
  | ray k hm hh => exact (WexpMem.ray k (hM _ hm) hh).congr fun X Y _ => by ring_nf
  | @small ε hε s hs =>
    exact .small (by linarith) (hs.shift_line b (show 0 < -ε / 2 by linarith))
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ hfg h1 => exact h1.congr fun X Y hY => hfg _ _ hY

/-! ### The tail of the inner finite part -/

/-- The finite part of a small term tends to zero. -/
theorem WexpFam.fp_tendsto {s : ℝ → ℝ → ℝ} (hs : WexpFam a s) (ha : a < 0) :
    Tendsto (fun Y => FP fun x => s (log x) Y) atTop (𝓝 0) := by
  obtain ⟨P, hP, e, he, h1⟩ := hs.left
  obtain ⟨Q, hQ, e', he', h2⟩ := hs.right
  have hm := lt_min he he'
  set ε := min e e' / 2 with hε
  have hε0 : 0 < ε := half_pos hm
  obtain ⟨C, hC, h1⟩ := h1 ε hε0 ((half_lt_self hm).trans_le (min_le_left _ _))
  obtain ⟨C', hC', h2⟩ := h2 ε hε0 ((half_lt_self hm).trans_le (min_le_right _ _))
  have hi := integrable_exp_neg_mul_abs hε0
  set I := ∫ s : ℝ, exp (-(ε * |s|)) with hI
  have h3 : Tendsto (fun Y => (C + C') * I * exp (a * Y)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun Y => exp (a * Y)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg ha).2 tendsto_id)
    simpa using h4.const_mul ((C + C') * I)
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop 0] with Y hY
  obtain ⟨p, hp⟩ := hP.restrict Y
  obtain ⟨q, hq⟩ := hQ.restrict Y
  have hb (X : ℝ) : ‖s X Y - logTailR p q X‖ ≤ (C + C') * exp (a * Y) * exp (-(ε * |X|)) := by
    have hp0 := exp_pos (a * Y)
    have hq0 := exp_pos (-(ε * |X|))
    unfold logTailR
    split_ifs with hX
    · rw [← hp, Real.norm_eq_abs]
      refine (h1 X Y hY).trans ?_
      rw [exp_add, abs_of_neg hX, show 1 * ε * X = -(ε * -X) by ring]
      rw [abs_of_neg hX] at hq0
      nlinarith [mul_nonneg hC' (mul_pos hp0 hq0).le]
    · rw [← hq, Real.norm_eq_abs]
      refine (h2 X Y hY).trans ?_
      rw [exp_add, abs_of_nonneg (not_lt.1 hX), show -1 * ε * X = -(ε * X) by ring]
      rw [abs_of_nonneg (not_lt.1 hX)] at hq0
      nlinarith [mul_nonneg hC (mul_pos hp0 hq0).le]
  have hi' : Integrable fun X => s X Y - logTailR p q X :=
    (hi.const_mul ((C + C') * exp (a * Y))).mono'
      (((hs.cont Y hY).measurable.sub (measurable_logTailR p q)).aestronglyMeasurable)
      (.of_forall hb)
  have h5 : HasFP (fun x => s (log x) Y) (∫ X, (s X Y - logTailR p q X)) :=
    hasFP_iff.2 ⟨p, q, by simpa only [log_exp] using hi', by simp only [log_exp]⟩
  rw [h5.fp_eq]
  refine (norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall hb)).trans_eq ?_
  rw [integral_const_mul]
  ring

/-- The finite part of the corner terms. -/
theorem cut_outer_corner {K : ℕ} {H : ℕ → ℝ → ℝ} {t : ℕ → Polynomial ℝ}
    (hH : ∀ k < K, Integrable (fun v => H k v - logTail (t k) 0 v) dlogMeasure) {w : ℝ}
    (hw : 0 < w) : HasFP (fun s => ∑ k ∈ Finset.range K, log w ^ k * H k (w⁻¹ * s))
      (∑ k ∈ Finset.range K, log w ^ k * (FP (H k) + ∫ u in (-log w)..0, (t k).eval u)) := by
  refine hasFP_finset_sum _ fun k hk => ?_
  have h4 := hasFP_comp_mul (hH k (Finset.mem_range.1 hk)) (inv_pos.2 hw)
  have e : ∫ u in (0)..log w⁻¹, (0 - t k).eval u = ∫ u in (-log w)..0, (t k).eval u := by
    rw [log_inv, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp
  rw [e] at h4
  exact h4.const_mul (log w ^ k)

/-- **The tail at `w = 0` of the inner finite part.** `H` are the profiles at the origin, and `t`
their tails at `v = 0`. -/
theorem cut_outer_tail {D : ℝ → ℝ → ℝ} {K : ℕ} {H : ℕ → ℝ → ℝ}
    (hw : WexpMem {0, 1} fun X Y => D (exp X) (exp (-Y)))
    (hv : ∀ s, 0 < s → Tendsto (fun w => D s w) (𝓝[>] 0) (𝓝 0))
    (hl : ∀ v, 0 < v → Tendsto (fun w => D (v * w) w -
      (cutPoly K fun k => H k v).eval (log w)) (𝓝[>] 0) (𝓝 0)) {t : ℕ → Polynomial ℝ}
    (ht : ∀ k < K, Tendsto (fun v => H k v - (t k).eval (log v)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun w => (FP fun s => D s w) - ∑ k ∈ Finset.range K,
      log w ^ k * (FP (H k) + ∫ u in (-log w)..0, (t k).eval u)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hA, ε, hε, r, hr, h1⟩ := hw.origin
    (fun X => (hv _ (exp_pos X)).comp tendsto_exp_neg_nhdsGT) (cut_ray_origin hl)
  have hE (k : ℕ) (v : ℝ) (hv : 0 < v) :
      H k v = (-1) ^ k * ((-1) ^ k * H k (exp (log v + 0))) := by
    rw [← mul_assoc, ← mul_pow, add_zero, exp_log hv]
    simp
  have hH (k : ℕ) (hk : k < K) : Integrable (fun v => H k v - logTail (t k) 0 v) dlogMeasure := by
    obtain ⟨n0, n1⟩ := ((WexpE.const ((-1) ^ k)).mul (hA k hk).1).near_ends 0 (hE k)
    refine integrable_cut_tails ?_ n0 n1 (ht k hk) ?_
    · exact (((WexpE.const ((-1) ^ k)).mul (hA k hk).1).classE.congr fun v hv => by
        rw [hE k v hv, add_zero]).fpable
    · have := (((hA k hk).2.pow_tendsto 0 0).comp tendsto_log_atTop).const_mul ((-1) ^ k)
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with v hv
      conv_rhs => rw [hE k v hv]
      simp
  have h2 : Tendsto (fun w => FP fun s => r (log s) (-log w)) (𝓝[>] 0) (𝓝 0) :=
    (hr.fp_tendsto hε).comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with w hw0 hw1
  have hw0 : 0 < w := hw0
  have hY : 0 ≤ -log w := by linarith [log_nonpos hw0.le (le_of_lt hw1)]
  have h3 := cut_outer_corner hH hw0
  have h4 : HasFP (fun s => r (log s) (-log w)) (FP fun s => r (log s) (-log w)) :=
    ((hr.fix hY).classE.fpable).hasFP
  have h5 : HasFP (fun s => D s w) _ := (h3.add h4).congr fun s hs => by
    have h6 := h1 (log s) (-log w) hY
    rw [neg_neg, exp_log hs, exp_log hw0] at h6
    rw [h6]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [exp_add, exp_log hs, exp_neg, exp_log hw0, ← mul_assoc, ← mul_pow, neg_mul_neg, mul_one,
      mul_comm s]
  rw [h5.fp_eq]
  ring

/-! ### From `g` to `w` -/

/-- A tail is given by the asymptotics. -/
theorem poly_eq_of_integrable {M : ℝ → ℝ} {P Q R : Polynomial ℝ}
    (hi : Integrable (fun w => M w - logTail P Q w) dlogMeasure)
    (hR : Tendsto (fun w => M w - R.eval (log w)) (𝓝[>] 0) (𝓝 0)) : P = R := by
  rw [integrable_dlog_iff] at hi
  simp only [logTail_exp] at hi
  have h1 := hi.comp_neg
  set S : Polynomial ℝ := (P - R).comp (-.X) with hS
  by_contra hne
  have hS0 : S ≠ 0 := fun h => hne (by
    have h2 : S.comp (-.X) = P - R := by simp [hS, Polynomial.comp_assoc]
    rw [h, Polynomial.zero_comp] at h2
    exact (sub_eq_zero.1 h2.symm))
  have h2 : Tendsto (fun s => M (exp (-s)) - R.eval (-s)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hR.comp tendsto_exp_neg_nhdsGT
  have h3 : ∃ δ > 0, ∀ᶠ s in atTop, δ ≤ |S.eval s| := by
    rcases Nat.eq_zero_or_pos S.natDegree with h | h
    · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 h
      have hc0 : c ≠ 0 := fun h => hS0 (by rw [← hc, h, Polynomial.C_0])
      exact ⟨|c|, abs_pos.2 hc0, .of_forall fun s => by rw [← hc, Polynomial.eval_C]⟩
    · exact ⟨1, one_pos, (S.tendsto_norm_atTop
        (Polynomial.natDegree_pos_iff_degree_pos.1 h)
        tendsto_norm_atTop_atTop).eventually_ge_atTop 1⟩
  obtain ⟨δ, hδ, h3⟩ := h3
  have h4 : ∀ᶠ s in atTop, δ / 2 ≤ ‖M (exp (-s)) - logTailR P Q (-s)‖ := by
    filter_upwards [h3, h2.eventually (Metric.ball_mem_nhds 0 (half_pos hδ)),
      eventually_gt_atTop 0] with s k1 k2 k3
    rw [dist_zero_right, Real.norm_eq_abs] at k2
    rw [Real.norm_eq_abs, logTailR, ite_eq_left (by linarith : -s < 0)]
    have e : S.eval s = (M (exp (-s)) - R.eval (-s)) - (M (exp (-s)) - P.eval (-s)) := by
      simp [hS]
    rw [e] at k1
    linarith [abs_sub (M (exp (-s)) - R.eval (-s)) (M (exp (-s)) - P.eval (-s))]
  obtain ⟨N, h5⟩ := eventually_atTop.1 h4
  have h6 : IntegrableOn (fun _ : ℝ => δ / 2) (Ioi N) :=
    Integrable.mono' h1.norm.integrableOn aestronglyMeasurable_const
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
        rw [Real.norm_of_nonneg (half_pos hδ).le]
        exact h5 s (le_of_lt hs))
  rw [integrableOn_const_iff] at h6
  rcases h6 with h6 | h6
  · linarith [(by simpa using h6 : δ = 0)]
  · simp at h6

/-- The primitive of a polynomial as a polynomial. -/
theorem exists_poly_integral (p : Polynomial ℝ) :
    ∃ r : Polynomial ℝ, ∀ x, r.eval x = ∫ u in (-x)..0, p.eval u := by
  refine ⟨-(∑ k ∈ Finset.range (p.natDegree + 1),
    .C (p.coeff k * (-1) ^ (k + 1) / (k + 1)) * .X ^ (k + 1)), fun x => ?_⟩
  have e : cutPoly (p.natDegree + 1) p.coeff = p := by
    rw [cutPoly, ← Polynomial.as_sum_range_C_mul_X_pow]
  conv_rhs => rw [← e]
  rw [cutPoly_integral, cutInt_zero, zero_sub, cutInt]
  simp only [Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_pow x]
  ring

/-- **From the outer variable `g` to `w = x (2 + x)`, `x = 1 / g`.** -/
theorem HasIterFP.of_outer_quad {D : ℝ → ℝ → ℝ} {K : ℕ} {H : ℕ → ℝ → ℝ}
    (hw : WexpMem {0, 1} fun X Y => D (exp X) (exp (-Y)))
    (hv : ∀ s, 0 < s → Tendsto (fun w => D s w) (𝓝[>] 0) (𝓝 0))
    (hl : ∀ v, 0 < v → Tendsto (fun w => D (v * w) w -
      (cutPoly K fun k => H k v).eval (log w)) (𝓝[>] 0) (𝓝 0)) {t : ℕ → Polynomial ℝ}
    (ht : ∀ k < K, Tendsto (fun v => H k v - (t k).eval (log v)) (𝓝[>] 0) (𝓝 0))
    (hfp : ∀ w, 0 < w → FPable fun s => D s w) {A : ℝ}
    (hA : HasIterFP (fun s g => D s (g⁻¹ * (2 + g⁻¹)) * ((2 + 2 * g⁻¹) / (2 + g⁻¹))) A) :
    HasIterFP D (A + ∫ x in (0)..log 2, ∑ k ∈ Finset.range K,
      x ^ k * (FP (H k) + ∫ u in (-x)..0, (t k).eval u)) := by
  obtain ⟨G, g1, g2⟩ := hA
  set M : ℝ → ℝ := fun w => FP fun s => D s w with hM
  have h1 : HasFP (fun g => M (g⁻¹ * (2 + g⁻¹)) * ((2 + 2 * g⁻¹) / (2 + g⁻¹))) A := by
    refine g2.congr_ae ?_
    filter_upwards [g1, ae_dlog_pos] with g hg h0
    refine hg.unique ?_
    have h2 := (hfp (g⁻¹ * (2 + g⁻¹)) (by positivity)).hasFP.const_mul ((2 + 2 * g⁻¹) / (2 + g⁻¹))
    rw [mul_comm (M _)]
    exact h2.congr fun s _ => mul_comm _ _
  obtain ⟨P, Q, hi, h3⟩ := hasFP_of_quad (f := M) (h1.comp_inv.congr fun x _ => by rw [inv_inv])
  choose r hr using fun k => exists_poly_integral (t k)
  have h4 : P = ∑ k ∈ Finset.range K, .X ^ k * (.C (FP (H k)) + r k) := by
    refine poly_eq_of_integrable hi ((cut_outer_tail hw hv hl ht).congr fun w => ?_)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C, hr, hM]
  refine ⟨M, ?_, ?_⟩
  · filter_upwards [ae_dlog_pos] with w h0 using (hfp w h0).hasFP
  · simpa only [h4, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C, hr] using h3

/-! ### The hypotheses of `HasIterFP.of_outer_quad` for the two charts -/

theorem CutGt.fpable {D : ℝ → ℝ → ℝ} {K : ℕ} {H φ : ℕ → ℝ → ℝ} (hD : CutGt D K H φ) {w : ℝ}
    (hw : 0 < w) : FPable fun s => D s w := by
  rcases le_total w 1 with h1 | h1
  · refine ((hD.w_zero.fix (Y₀ := -log w) (by linarith [log_nonpos hw.le h1])).classE.congr
      fun s hs => ?_).fpable
    rw [neg_neg, exp_log hs, exp_log hw]
  · refine ((hD.w_top.fix (Y₀ := log w) (log_nonneg h1)).classE.congr fun s hs => ?_).fpable
    rw [exp_log hs, exp_log hw]

namespace CutLt

variable {D : ℝ → ℝ → ℝ} {K : ℕ} {h c κ H Φ : ℕ → ℝ → ℝ}

theorem w_zero_s (hD : CutLt D K h c κ H Φ) :
    WexpMem {0, 1} fun X Y => D (exp X) (exp (-Y)) :=
  (hD.w_zero.shift_line (M' := {0, 1}) 1 fun m hm => by simp [mem_singleton_iff.1 hm]).congr
    fun X Y _ => by ring_nf

theorem fpable (hD : CutLt D K h c κ H Φ) {w : ℝ} (hw : 0 < w) : FPable fun s => D s w := by
  rcases le_total w 1 with h1 | h1
  · refine ((hD.w_zero_s.fix (Y₀ := -log w) (by linarith [log_nonpos hw.le h1])).classE.congr
      fun s hs => ?_).fpable
    rw [neg_neg, exp_log hs, exp_log hw]
  · refine (((hD.w_top.fix (Y₀ := log w) (log_nonneg h1)).shift (-log w)).classE.congr
      fun s hs => ?_).fpable
    rw [neg_add_cancel_right, exp_log hs, exp_log hw]

end CutLt

end QED.Polylog
