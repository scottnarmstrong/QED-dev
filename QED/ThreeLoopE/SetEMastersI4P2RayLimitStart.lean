/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayLimitAlgebra
public import QED.ThreeLoopE.SetEMastersI4P2RayLimitGrowth
public import QED.ThreeLoopE.SetEMastersI4OuterWord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Set (e), master I₄: anchored words below the first merging root

Below all roots other than the basepoint, an anchored word is a pure
logarithm of the basepoint letter up to a negligible error.
-/

@[expose] public section

open Set Real Filter Topology Polynomial MeasureTheory
open QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

private theorem i4_lim_sqrt_integral {f : ℝ → ℝ} {t D : ℝ} (ht : 0 < t)
    (h : ∀ s ∈ Ioc 0 t, |f s| ≤ D * s ^ (-(1 / 2) : ℝ)) :
    |∫ s in (0 : ℝ)..t, f s| ≤ 2 * D * t ^ (1 / 2 : ℝ) := by
  have hi : IntervalIntegrable (fun s : ℝ => D * s ^ (-(1 / 2) : ℝ)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul D
  have H := intervalIntegral.norm_integral_le_of_norm_le (f := f) ht.le
    (Eventually.of_forall fun s hs => h s hs) hi
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))] at H
  refine H.trans_eq ?_
  rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, zero_rpow (by norm_num)]
  ring

private theorem i4_lim_log_pow_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c s : ℝ, 0 < s → s ≤ c →
    |log s| ^ k ≤ C * (1 + |log c| ^ k) * (c ^ (1 / 2 : ℝ) * s ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C, hC, h⟩ := abs_log_pow_le k (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨2 ^ (k - 1) * (C + 1), by positivity, fun c s hs hsc => ?_⟩
  have hc := hs.trans_le hsc
  have hy : s / c ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hs hc, (div_le_one hc).mpr hsc⟩
  have hY : (s / c) ^ (-(1 / 2) : ℝ) = c ^ (1 / 2 : ℝ) * s ^ (-(1 / 2) : ℝ) := by
    rw [div_rpow hs.le hc.le, rpow_neg hc.le, div_inv_eq_mul, mul_comm]
  have h₁ : 1 ≤ (s / c) ^ (-(1 / 2) : ℝ) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 hy.2 (by norm_num)
  have h₂ : |log s| ≤ |log (s / c)| + |log c| := by
    rw [log_div hs.ne' hc.ne']
    simpa only [sub_add_cancel] using abs_add_le (log s - log c) (log c)
  rw [← hY]
  calc
    |log s| ^ k ≤ (|log (s / c)| + |log c|) ^ k := pow_le_pow_left₀ (abs_nonneg _) h₂ k
    _ ≤ 2 ^ (k - 1) * (|log (s / c)| ^ k + |log c| ^ k) :=
      add_pow_le (abs_nonneg _) (abs_nonneg _) k
    _ ≤ 2 ^ (k - 1) * (C * (s / c) ^ (-(1 / 2) : ℝ) +
        |log c| ^ k * (s / c) ^ (-(1 / 2) : ℝ)) := by
      gcongr
      · exact h _ hy
      · exact le_mul_of_one_le_right (by positivity) h₁
    _ ≤ 2 ^ (k - 1) * ((C + 1) * (1 + |log c| ^ k) * (s / c) ^ (-(1 / 2) : ℝ)) := by
      gcongr
      rw [← add_mul]
      gcongr
      nlinarith [mul_nonneg hC (pow_nonneg (abs_nonneg (log c)) k)]
    _ = _ := by ring

theorem i4_lim_start_bound {K : ℝ → α → ℝ → ℝ} {a : α} {c δ : ℝ → ℝ} {m : ℝ}
    (hK : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t, K z a t = t⁻¹)
    (hc : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < c z ∧ |log (c z)| ≤ m * |log z|)
    (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioc 0 (c z), ∀ e ≠ a, |K z e t| ≤ δ z / c z)
    (hδ : I4LimNegl δ) (w : List α) (hw : ¬ I4OuterWordZeros a w) :
    ∃ g, I4LimNegl g ∧ ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ g z ∧ ∀ t ∈ Ioc 0 (c z),
      |i4OuterWord (K z) a w t| ≤ g z * (c z) ^ (-(1 / 2) : ℝ) * t ^ (1 / 2 : ℝ) := by
  induction w with
  | nil => exact (hw (i4_outer_word_zeros_nil a)).elim
  | cons e w ih =>
    suffices H : ∃ g, I4LimNegl g ∧ ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ g z ∧ ∀ s ∈ Ioc 0 (c z),
        |K z e s * i4OuterWord (K z) a w s| ≤
          g z * (c z) ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ) by
      obtain ⟨g, hg, h⟩ := H
      refine ⟨fun z => g z * 2, hg.mul_tame (i4_lim_tame_const 2), ?_⟩
      filter_upwards [h] with z ⟨h₀, h₁⟩
      refine ⟨by positivity, fun t ht => ?_⟩
      simp only [i4OuterWord, ite_eq_right hw]
      refine (i4_lim_sqrt_integral ht.1 fun s hs => h₁ s ⟨hs.1, hs.2.trans ht.2⟩).trans_eq ?_
      ring
    by_cases hw' : I4OuterWordZeros a w
    · have he : e ≠ a := fun h => hw (i4_outer_word_zeros_cons.mpr ⟨h, hw'⟩)
      obtain ⟨C, hC, h⟩ := i4_lim_log_pow_bound w.length
      have hT : I4LimTame fun z => C * (1 + |m * abs (log z)| ^ w.length) := by
        refine (i4_lim_tame_const C).mul ((i4_lim_tame_const 1).add ?_)
        have hl := ((i4_lim_tame_const m).mul i4_lim_tame_log.abs).abs
        induction w.length with
        | zero => simpa only [pow_zero] using i4_lim_tame_const 1
        | succ n ih => simpa only [pow_succ] using ih.mul hl
      refine ⟨fun z => |δ z| * (C * (1 + |m * abs (log z)| ^ w.length)), hδ.abs.mul_tame hT, ?_⟩
      filter_upwards [hc, hb] with z ⟨h₀, h₁⟩ hb
      refine ⟨by positivity, fun s hs => ?_⟩
      have h₂ : |log (c z)| ≤ |m * abs (log z)| := h₁.trans (le_abs_self _)
      have hf : (1 : ℝ) ≤ (w.length.factorial : ℝ) := Nat.one_le_cast.2 (Nat.factorial_pos _)
      have hk : (c z)⁻¹ * (c z) ^ (1 / 2 : ℝ) = (c z) ^ (-(1 / 2) : ℝ) := by
        rw [← rpow_neg_one, ← rpow_add h₀]
        norm_num
      rw [abs_mul, i4_outer_word_of_zeros hw', abs_div, abs_pow, Nat.abs_cast]
      calc
        _ ≤ |δ z| / c z * (C * (1 + |log (c z)| ^ w.length) *
            ((c z) ^ (1 / 2 : ℝ) * s ^ (-(1 / 2) : ℝ))) := by
          refine mul_le_mul ((hb s hs e he).trans ?_) ?_ (by positivity) (by positivity)
          · exact div_le_div_of_nonneg_right (le_abs_self _) h₀.le
          · exact (div_le_self (by positivity) hf).trans (h _ _ hs.1 hs.2)
        _ ≤ |δ z| / c z * (C * (1 + |m * abs (log z)| ^ w.length) *
            ((c z) ^ (1 / 2 : ℝ) * s ^ (-(1 / 2) : ℝ))) := by
          have := hs.1
          gcongr
        _ = |δ z| * (C * (1 + |m * abs (log z)| ^ w.length)) *
            ((c z)⁻¹ * (c z) ^ (1 / 2 : ℝ)) * s ^ (-(1 / 2) : ℝ) := by ring
        _ = _ := by rw [hk]
    · obtain ⟨g, hg, h⟩ := ih hw'
      by_cases he : e = a
      · subst e
        refine ⟨g, hg, ?_⟩
        filter_upwards [h, hK] with z ⟨h₀, h⟩ hK
        refine ⟨h₀, fun s hs => ?_⟩
        rw [hK, abs_mul, abs_of_pos (inv_pos.mpr hs.1)]
        refine (mul_le_mul_of_nonneg_left (h s hs) (inv_pos.mpr hs.1).le).trans_eq ?_
        rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, rpow_sub_one hs.1.ne']
        ring
      · refine ⟨fun z => |δ z| * g z, hδ.abs.mul_tame hg.tame, ?_⟩
        filter_upwards [h, hc, hb] with z ⟨h₀, h⟩ ⟨hc, _⟩ hb
        refine ⟨by positivity, fun s hs => ?_⟩
        have hs₀ := hs.1
        have hk : (c z)⁻¹ * s ^ (1 / 2 : ℝ) ≤ s ^ (-(1 / 2) : ℝ) := by
          have h₁ : s ^ (-(1 / 2) : ℝ) = s⁻¹ * s ^ (1 / 2 : ℝ) := by
            rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, rpow_sub_one hs.1.ne', mul_comm]
            rfl
          rw [h₁]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hs.1 hs.2) (by positivity)
        rw [abs_mul]
        calc
          _ ≤ |δ z| / c z * (g z * (c z) ^ (-(1 / 2) : ℝ) * s ^ (1 / 2 : ℝ)) :=
            mul_le_mul ((hb s hs e he).trans (div_le_div_of_nonneg_right (le_abs_self _) hc.le))
              (h s hs) (abs_nonneg _) (by positivity)
          _ = |δ z| * g z * (c z) ^ (-(1 / 2) : ℝ) * ((c z)⁻¹ * s ^ (1 / 2 : ℝ)) := by ring
          _ ≤ _ := by gcongr

/-- The pure logarithm `(κ log z)ⁿ / n!` on the words in the letters `S`. -/
noncomputable def i4LimLog (S : α → Bool) (κ : ℝ) : List α → Polynomial ℝ :=
  i4LimExp fun e => C κ * (if S e then X else 0)

omit [DecidableEq α] in
theorem i4_lim_log_of_all {S : α → Bool} {κ : ℝ} {w : List α} (h : ∀ e ∈ w, S e = true) :
    i4LimLog S κ w = C ((w.length.factorial : ℝ)⁻¹) * (C κ * X) ^ w.length := by
  have hp : (w.map fun e => C κ * (if S e then X else 0)).prod = (C κ * X) ^ w.length := by
    induction w with
    | nil => simp
    | cons e w ih =>
      rw [List.map_cons, List.prod_cons, ih fun a ha => h a (List.mem_cons_of_mem _ ha),
        ite_eq_left (h e List.mem_cons_self), List.length_cons, pow_succ, mul_comm]
  rw [i4LimLog, i4LimExp, hp, Polynomial.algebraMap_apply]
  simp

omit [DecidableEq α] in
theorem i4_lim_log_of_mem {S : α → Bool} {κ : ℝ} {w : List α} {e : α} (he : e ∈ w)
    (h : S e = false) : i4LimLog S κ w = 0 := by
  rw [i4LimLog, i4LimExp, List.prod_eq_zero, mul_zero]
  exact List.mem_map.mpr ⟨e, he, by simp [h]⟩

omit [DecidableEq α] in
theorem i4_lim_log_add (S : α → Bool) (κ μ : ℝ) (w : List α) :
    i4LimConv (i4LimLog S κ) (i4LimLog S μ) w = i4LimLog S (κ + μ) w := by
  simp only [i4LimLog, map_add]
  exact i4_lim_exp_add _ _ _ w

theorem i4_lim_start_expansion {K : ℝ → α → ℝ → ℝ} {a : α} {c δ : ℝ → ℝ} {κ : ℝ}
    (hK : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t, K z a t = t⁻¹)
    (hc : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < c z ∧ log (c z) = κ * log z)
    (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioc 0 (c z), ∀ e ≠ a, |K z e t| ≤ δ z / c z)
    (hδ : I4LimNegl δ) (w : List α) :
    I4OuterLogExpansion (𝓝[>] 0) (fun z => i4OuterWord (K z) a w (c z))
      (i4LimLog (fun e => decide (e = a)) κ w) := by
  by_cases hw : I4OuterWordZeros a w
  · rw [i4_lim_log_of_all fun e he => decide_eq_true (hw e he), i4_lim_expansion_iff]
    refine I4LimNegl.of_le (g := fun _ => 0) (fun n => by simp) ?_
    filter_upwards [hc] with z hz
    rw [i4_outer_word_of_zeros hw, hz.2]
    simp [div_eq_inv_mul]
  · obtain ⟨e, he, hne⟩ : ∃ e ∈ w, e ≠ a := by simpa [I4OuterWordZeros] using hw
    rw [i4_lim_log_of_mem he (decide_eq_false hne), ← i4_lim_negl_iff]
    obtain ⟨g, hg, h⟩ := i4_lim_start_bound (m := |κ|) hK (hc.mono fun z hz =>
      ⟨hz.1, by rw [hz.2, abs_mul]⟩) hb hδ w hw
    refine hg.of_le ?_
    filter_upwards [h, hc] with z ⟨_, hz⟩ ⟨h₀, _⟩
    refine (hz (c z) ⟨h₀, le_rfl⟩).trans_eq ?_
    rw [mul_assoc, ← rpow_add h₀]
    norm_num

end QED.ThreeLoopE

end
