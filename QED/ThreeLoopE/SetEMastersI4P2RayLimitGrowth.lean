/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterHalfMapExpansion
import QED.ThreeLoopE.SetEMastersI4P1OuterHPLRate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Set (e), master I₄: negligible functions and propagation of word errors

A function is negligible when it is small against every power of the
logarithm. Two word systems whose kernels differ by a negligible
multiple of the inverse argument keep a negligible difference between
two cuts of logarithmic distance.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- Smallness against every power of the logarithm at zero. -/
def I4LimNegl (f : ℝ → ℝ) : Prop := ∀ n : ℕ, Tendsto (fun z => f z * log z ^ n) (𝓝[>] 0) (𝓝 0)

/-- A bound by a power of the logarithm at zero. -/
def I4LimTame (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ z in 𝓝[>] (0 : ℝ), |f z| ≤ C * |log z| ^ n

theorem i4_lim_one_le_log : ∀ᶠ z in 𝓝[>] (0 : ℝ), 1 ≤ |log z| := by
  filter_upwards [tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with z hz
  exact (by linarith : (1 : ℝ) ≤ -log z).trans (neg_le_abs _)

theorem i4_lim_negl_iff {f : ℝ → ℝ} : I4LimNegl f ↔ I4OuterLogExpansion (𝓝[>] 0) f 0 := by
  simp only [I4LimNegl, I4OuterLogExpansion, eval_zero, sub_zero]

theorem i4_lim_expansion_iff {f : ℝ → ℝ} {P : Polynomial ℝ} :
    I4OuterLogExpansion (𝓝[>] 0) f P ↔ I4LimNegl fun z => f z - P.eval (log z) := Iff.rfl

theorem I4LimNegl.of_le {f g : ℝ → ℝ} (hg : I4LimNegl g)
    (h : ∀ᶠ z in 𝓝[>] (0 : ℝ), |f z| ≤ g z) : I4LimNegl f := by
  intro n
  have hG := (hg n).abs
  rw [abs_zero] at hG
  refine squeeze_zero_norm' ?_ hG
  filter_upwards [h] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hz.trans (le_abs_self _)) (abs_nonneg _)

theorem I4LimNegl.abs {f : ℝ → ℝ} (hf : I4LimNegl f) : I4LimNegl fun z => |f z| := by
  intro n
  have h := (hf n).abs
  rw [abs_zero] at h
  refine squeeze_zero_norm' (Eventually.of_forall fun z => ?_) h
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_mul]

theorem I4LimNegl.add {f g : ℝ → ℝ} (hf : I4LimNegl f) (hg : I4LimNegl g) :
    I4LimNegl fun z => f z + g z := by
  have h := i4_outer_log_expansion_add (i4_lim_negl_iff.mp hf) (i4_lim_negl_iff.mp hg)
  rw [add_zero] at h
  exact i4_lim_negl_iff.mpr h

theorem I4LimNegl.mul_tame {f g : ℝ → ℝ} (hf : I4LimNegl f) (hg : I4LimTame g) :
    I4LimNegl fun z => f z * g z := by
  obtain ⟨C, n, hC, h⟩ := hg
  intro m
  have H := ((hf (n + m)).abs).const_mul C
  rw [abs_zero, mul_zero] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards [h] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, pow_add]
  calc
    |f z| * |g z| * |log z| ^ m ≤ |f z| * (C * |log z| ^ n) * |log z| ^ m := by gcongr
    _ = _ := by ring

theorem i4_lim_tame_const (c : ℝ) : I4LimTame fun _ => c :=
  ⟨|c|, 0, abs_nonneg c, Eventually.of_forall fun z => by simp⟩

theorem i4_lim_tame_log : I4LimTame log :=
  ⟨1, 1, zero_le_one, Eventually.of_forall fun z => by simp⟩

theorem I4LimTame.add {f g : ℝ → ℝ} (hf : I4LimTame f) (hg : I4LimTame g) :
    I4LimTame fun z => f z + g z := by
  obtain ⟨C, n, hC, h⟩ := hf
  obtain ⟨D, m, hD, k⟩ := hg
  refine ⟨C + D, n + m, add_nonneg hC hD, ?_⟩
  filter_upwards [h, k, i4_lim_one_le_log] with z hz kz lz
  calc
    |f z + g z| ≤ |f z| + |g z| := abs_add_le _ _
    _ ≤ C * |log z| ^ (n + m) + D * |log z| ^ (n + m) := add_le_add
      (hz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ lz (Nat.le_add_right _ _)) hC))
      (kz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ lz (Nat.le_add_left _ _)) hD))
    _ = _ := by ring

theorem I4LimTame.mul {f g : ℝ → ℝ} (hf : I4LimTame f) (hg : I4LimTame g) :
    I4LimTame fun z => f z * g z := by
  obtain ⟨C, n, hC, h⟩ := hf
  obtain ⟨D, m, hD, k⟩ := hg
  refine ⟨C * D, n + m, mul_nonneg hC hD, ?_⟩
  filter_upwards [h, k] with z hz kz
  rw [abs_mul, pow_add]
  calc
    |f z| * |g z| ≤ (C * |log z| ^ n) * (D * |log z| ^ m) :=
      mul_le_mul hz kz (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem I4LimTame.abs {f : ℝ → ℝ} (hf : I4LimTame f) : I4LimTame fun z => |f z| := by
  obtain ⟨C, n, hC, h⟩ := hf
  exact ⟨C, n, hC, by simpa only [abs_abs] using h⟩

theorem I4LimNegl.tame {f : ℝ → ℝ} (hf : I4LimNegl f) : I4LimTame f := by
  refine ⟨1, 0, zero_le_one, ?_⟩
  have h := (hf 0).abs
  simp only [pow_zero, mul_one, abs_zero] at h ⊢
  exact h.eventually_le_const zero_lt_one

theorem i4_lim_tame_of_expansion {f : ℝ → ℝ} {P : Polynomial ℝ}
    (h : I4OuterLogExpansion (𝓝[>] 0) f P) : I4LimTame f := by
  have hP : I4LimTame fun z => P.eval (log z) := by
    clear h
    induction P using Polynomial.induction_on' with
    | add P Q hp hq => simpa only [eval_add] using hp.add hq
    | monomial n a =>
      refine ⟨|a|, n, abs_nonneg a, Eventually.of_forall fun z => ?_⟩
      change |eval (log z) (monomial n a)| ≤ _
      rw [eval_monomial, abs_mul, abs_pow]
  simpa only [sub_add_cancel] using (i4_lim_expansion_iff.mp h).tame.add hP

theorem i4_lim_negl_sqrt : I4LimNegl fun z => √z := by
  intro n
  simpa only [sqrt_eq_rpow] using i4_tendsto_rpow_mul_log_pow (1 / 2) (by norm_num) n

theorem i4_lim_negl_mul_sqrt (C : ℝ) : I4LimNegl fun z => C * √z := by
  simpa only [mul_comm C] using i4_lim_negl_sqrt.mul_tame (i4_lim_tame_const C)

theorem i4_lim_expansion_unique {f : ℝ → ℝ} {P Q : Polynomial ℝ}
    (hP : I4OuterLogExpansion (𝓝[>] 0) f P) (hQ : I4OuterLogExpansion (𝓝[>] 0) f Q) :
    P = Q := by
  have h := i4_outer_log_expansion_sub hP hQ
  have h₀ := i4_outer_log_expansion_congr h (Eventually.of_forall fun z => sub_self (f z))
  have h₁ : Tendsto (fun z => (P - Q).eval (log z)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h₀ 0).neg
  have hd : (P - Q).degree ≤ 0 := by
    by_contra! hpos
    exact not_tendsto_atTop_of_tendsto_nhds h₁.abs
      ((Polynomial.abs_tendsto_atBot _ hpos).comp tendsto_log_nhdsGT_zero)
  rw [Polynomial.eq_C_of_degree_le_zero hd] at h₁
  simp only [eval_C] at h₁
  have hc := tendsto_nhds_unique tendsto_const_nhds h₁
  rw [← sub_eq_zero, Polynomial.eq_C_of_degree_le_zero hd, hc, C_0]

theorem i4_lim_expansion_sqrt {f : ℝ → ℝ} {P : Polynomial ℝ}
    (h : I4OuterLogExpansion (𝓝[>] 0) f P) :
    I4OuterLogExpansion (𝓝[>] 0) (fun z => f √z) (P.comp (C (1 / 2) * X)) := by
  have hs : Tendsto (fun z : ℝ => √z) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sqrt_zero] using
        (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sqrt_pos.mpr hz
  intro n
  have H := ((h n).comp hs).const_mul ((2 : ℝ) ^ n)
  rw [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hl : log √z = 1 / 2 * log z := by rw [log_sqrt (le_of_lt hz)]; ring
  simp only [Function.comp_apply, hl, eval_comp, eval_mul, eval_C, eval_X, mul_pow]
  rw [show (2 : ℝ) ^ n * ((f √z - eval (1 / 2 * log z) P) * ((1 / 2) ^ n * log z ^ n)) =
    ((2 : ℝ) ^ n * (1 / 2) ^ n) * ((f √z - eval (1 / 2 * log z) P) * log z ^ n) by ring,
    ← mul_pow]
  norm_num

/-- Growth bound from a derivative of size `D / s`. -/
theorem i4_lim_log_growth {f f' : ℝ → ℝ} {c t D : ℝ} (hc : 0 < c) (ht₁ : t ≤ 1) (hD : 0 ≤ D)
    (hct : c ≤ t) (hf : ∀ s ∈ Icc c t, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Icc c t, |f' s| ≤ D / s) : |f t| ≤ |f c| + D * |log c| := by
  have hB (s : ℝ) (hs : s ∈ Icc c t) :
      HasDerivAt (fun s => |f c| + D * (log s - log c)) (D / s) s :=
    ((((hasDerivAt_log (hc.trans_le hs.1).ne').sub_const (log c)).const_mul D).const_add
      |f c|).congr_deriv (div_eq_mul_inv D s).symm
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f) (f' := f')
    (a := c) (b := t) (B := fun s => |f c| + D * (log s - log c)) (B' := fun s => D / s)
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp) (fun s hs => (hB s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hB s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => hb s (Ico_subset_Icc_self hs)) (right_mem_Icc.mpr hct)
  rw [Real.norm_eq_abs] at h
  refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hD) _)
  have h₁ : log t ≤ 0 := log_nonpos (hc.le.trans hct) ht₁
  have h₂ := neg_le_abs (log c)
  linarith

/-- Propagation of a negligible error between two cuts. -/
theorem i4_lim_propagate {α : Type*} {K L : ℝ → α → ℝ → ℝ} {F A : ℝ → List α → ℝ → ℝ}
    {c d δ : ℝ → ℝ} {m M : ℝ} (hM : 0 ≤ M)
    (hcd : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < c z ∧ c z ≤ d z ∧ d z ≤ 1 ∧ |log (c z)| ≤ m * |log z|)
    (hF₀ : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (c z) (d z), F z [] t = 1)
    (hA₀ : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (c z) (d z), A z [] t = 1)
    (hF : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (c z) (d z), ∀ e w,
      HasDerivAt (F z (e :: w)) (K z e t * F z w t) t)
    (hA : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (c z) (d z), ∀ e w,
      HasDerivAt (A z (e :: w)) (L z e t * A z w t) t)
    (hL : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (c z) (d z), ∀ e, |L z e t| ≤ M / t)
    (hKL : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (c z) (d z), ∀ e, |K z e t - L z e t| ≤ δ z / t)
    (hδ : I4LimNegl δ) (hAc : ∀ w, I4LimTame fun z => A z w (c z))
    (hFA : ∀ w, I4LimNegl fun z => F z w (c z) - A z w (c z)) (w : List α) :
    I4LimNegl fun z => F z w (d z) - A z w (d z) := by
  have key (w : List α) :
      (∃ g, I4LimTame g ∧ ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ g z ∧
        ∀ t ∈ Icc (c z) (d z), |A z w t| ≤ g z) ∧
      (∃ g, I4LimNegl g ∧ ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ g z ∧
        ∀ t ∈ Icc (c z) (d z), |F z w t - A z w t| ≤ g z) := by
    induction w with
    | nil =>
      refine ⟨⟨fun _ => 1, i4_lim_tame_const 1, ?_⟩, ⟨fun _ => 0, fun n => by simp, ?_⟩⟩
      · filter_upwards [hA₀] with z hz
        exact ⟨zero_le_one, fun t ht => by rw [hz t ht, abs_one]⟩
      · filter_upwards [hA₀, hF₀] with z hz hz'
        exact ⟨le_rfl, fun t ht => by rw [hz t ht, hz' t ht, sub_self, abs_zero]⟩
    | cons e w ih =>
      obtain ⟨⟨g, hg, hgA⟩, ⟨h, hh, hhA⟩⟩ := ih
      have hlog : I4LimTame fun z => m * |log z| :=
        (i4_lim_tame_const m).mul i4_lim_tame_log.abs
      refine ⟨⟨fun z => |A z (e :: w) (c z)| + M * g z * (m * |log z|),
        (hAc (e :: w)).abs.add (((i4_lim_tame_const M).mul hg).mul hlog), ?_⟩,
        ⟨fun z => |F z (e :: w) (c z) - A z (e :: w) (c z)| +
          (|δ z| * g z + |δ z| * h z + h z * M) * (m * |log z|),
        (hFA (e :: w)).abs.add ((((hδ.abs.mul_tame hg).add (hδ.abs.mul_tame hh.tame)).add
          (hh.mul_tame (i4_lim_tame_const M))).mul_tame hlog), ?_⟩⟩
      · filter_upwards [hcd, hA, hL, hgA] with z ⟨h₀, _, h₂, h₃⟩ hA hL ⟨hg₀, hg⟩
        have hD : 0 ≤ M * g z := mul_nonneg hM hg₀
        have hm := (abs_nonneg _).trans h₃
        refine ⟨by positivity, fun t ht => ?_⟩
        have hs {s : ℝ} (hs : s ∈ Icc (c z) t) : s ∈ Icc (c z) (d z) := ⟨hs.1, hs.2.trans ht.2⟩
        refine (i4_lim_log_growth h₀ (ht.2.trans h₂) hD ht.1 (fun s h => hA s (hs h) e w)
          fun s h => ?_).trans (add_le_add_right (mul_le_mul_of_nonneg_left h₃ hD) _)
        have hs₀ := h₀.trans_le h.1
        rw [abs_mul]
        refine (mul_le_mul (hL s (hs h) e) (hg s (hs h)) (abs_nonneg _) (by positivity)).trans_eq ?_
        ring
      · filter_upwards [hcd, hA, hF, hL, hKL, hgA, hhA]
          with z ⟨h₀, _, h₂, h₃⟩ hA hF hL hKL ⟨hg₀, hg⟩ ⟨hh₀, hh⟩
        have hD : 0 ≤ |δ z| * g z + |δ z| * h z + h z * M := by positivity
        have hm := (abs_nonneg _).trans h₃
        refine ⟨by positivity, fun t ht => ?_⟩
        have hs {s : ℝ} (hs : s ∈ Icc (c z) t) : s ∈ Icc (c z) (d z) := ⟨hs.1, hs.2.trans ht.2⟩
        refine (i4_lim_log_growth (f := fun t => F z (e :: w) t - A z (e :: w) t) h₀
          (ht.2.trans h₂) hD ht.1 (fun s h => (hF s (hs h) e w).fun_sub (hA s (hs h) e w))
          fun s k => ?_).trans (add_le_add_right (mul_le_mul_of_nonneg_left h₃ hD) _)
        have hs₀ := h₀.trans_le k.1
        have k₁ := (hKL s (hs k) e).trans (div_le_div_of_nonneg_right (le_abs_self (δ z)) hs₀.le)
        have k₂ := hL s (hs k) e
        have k₃ := hg s (hs k)
        have k₄ := hh s (hs k)
        have hδs : 0 ≤ |δ z| / s := by positivity
        have hMs : 0 ≤ M / s := by positivity
        rw [show K z e s * F z w s - L z e s * A z w s = (K z e s - L z e s) * A z w s +
          (K z e s - L z e s) * (F z w s - A z w s) + L z e s * (F z w s - A z w s) by ring]
        refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        calc
          _ ≤ |δ z| / s * g z + |δ z| / s * h z + M / s * h z := by gcongr
          _ = _ := by ring
  obtain ⟨g, hg, h⟩ := (key w).2
  refine hg.of_le ?_
  filter_upwards [h, hcd] with z hz hc
  exact hz.2 _ ⟨hc.2.1, le_rfl⟩

end QED.ThreeLoopE

end
