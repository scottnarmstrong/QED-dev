/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayLimitStage

/-!
# Set (e), master I₄: anchored words with merging roots at a fixed cut

The roots are described by their coordinates. A list of scales, innermost
last, records which roots reach the basepoint at each power of the
parameter. The words at the cut one half have the logarithmic expansion
given by the successive scale products.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

variable {α β : Type*}

/-- The position of a root at the scale `z ^ (n + 1)`. -/
def I4LimKind.ScaleOK (z : ℝ) (n : ℕ) (r : ℝ) : I4LimKind → Prop
  | .low => r ≤ 0 ∧ |r| ≤ 4 * z ^ (n + 2)
  | .merge => r ≤ 0 ∧ |r + z ^ (n + 1)| ≤ 4 * z ^ (n + 2)
  | .far => r ≤ -z ^ n ∨ 1 ≤ r

/-- The position of a root at unit scale. -/
def I4LimKind.UnitOK (z r : ℝ) : I4LimKind → Prop
  | .low => r ≤ 0 ∧ |r| ≤ 4 * z
  | .merge => 1 ≤ r ∧ r - 1 ≤ 4 * z
  | .far => 1 ≤ 4 * z * |r|

/-- The positions of the roots at all scales of a list. -/
def i4LimStagesOK (z : ℝ) (r : α → ℝ) : ℕ → List (α → I4LimKind) → Prop
  | _, [] => True
  | n, k :: ks => (∀ e, (k e).ScaleOK z n (r e)) ∧ i4LimStagesOK z r (n + 1) ks

/-- The letters at the basepoint after the scales of a list. -/
def i4LimNear [DecidableEq α] (a : α) : List (α → I4LimKind) → α → Bool
  | [] => fun e => decide (e = a)
  | k :: _ => fun e => (k e).isNear

/-- Each scale starts from the letters collected by the previous ones. -/
def I4LimChain [DecidableEq α] (a : α) : List (α → I4LimKind) → Prop
  | [] => True
  | k :: ks => (∀ e, (k e).isLow = i4LimNear a ks e) ∧ I4LimChain a ks

/-- The polynomial functional collected over a list of scales. -/
noncomputable def i4LimFold [DecidableEq β] (b₀ b₁ : β) :
    ℕ → List (α → I4LimKind) → List α → Polynomial ℝ
  | _, [] => i4LimLog (fun _ => false) 0
  | n, k :: ks => i4LimStage b₀ b₁ n k (i4LimFold b₀ b₁ (n + 1) ks)

theorem i4_lim_pull_nil_const [DecidableEq β] (b₀ b₁ : β) (p q : α → Polynomial ℝ) :
    i4LimPull b₀ b₁ p q (fun u => C (i4OuterTwoRootEndpoint b₀ b₁ u)) [] = 1 := by
  simp [i4LimPull, i4OuterTwoRootEndpoint, i4OuterWordTransport, i4OuterWord]

theorem i4_lim_fold_nil [DecidableEq β] (b₀ b₁ : β) (n : ℕ) (ks : List (α → I4LimKind)) :
    i4LimFold b₀ b₁ n ks [] = 1 := by
  induction ks generalizing n with
  | nil => exact i4_lim_log_nil _ _
  | cons k ks ih =>
    simp only [i4LimFold, i4LimStage, i4LimConv, i4_lim_log_nil, i4_lim_pull_nil_const, ih, one_mul]

private theorem i4_lim_kernel_near {r s t c D x : ℝ} (hr : r ≤ 0) (hs : s ≤ 0) (hc : 0 < c)
    (ht : c ≤ t) (h : |r - s| ≤ D * x * c) : |(t - r)⁻¹ - (t - s)⁻¹| ≤ D * x / t := by
  have ht₀ := hc.trans_le ht
  have h₁ : 0 < t - r := by linarith
  have h₂ : 0 < t - s := by linarith
  have h₃ : (t - r)⁻¹ - (t - s)⁻¹ = (r - s) / ((t - r) * (t - s)) := by
    field_simp
    ring
  rw [h₃, abs_div, abs_of_pos (mul_pos h₁ h₂), div_le_div_iff₀ (mul_pos h₁ h₂) ht₀]
  have hD : 0 ≤ D * x := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hc
  calc
    |r - s| * t ≤ D * x * c * t := mul_le_mul_of_nonneg_right h ht₀.le
    _ ≤ D * x * t * t := by gcongr
    _ ≤ D * x * ((t - r) * (t - s)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) ht₀.le h₁.le) hD

private theorem i4_lim_far_distance {z r t : ℝ} {n : ℕ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (ht₀ : 0 < t) (ht : t ≤ 1 / 2) (h : r ≤ -z ^ n ∨ 1 ≤ r) : z ^ n ≤ 2 * |t - r| := by
  have hn := pow_pos hz.1 n
  have hn₁ := pow_le_one₀ (n := n) hz.1.le hz.2.le
  rcases h with h | h
  · rw [abs_of_pos (by linarith)]
    linarith
  · rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith

theorem i4_lim_scale_kernel {z r t : ℝ} {n : ℕ} (hz : z ∈ Ioo (0 : ℝ) (1 / 8)) (k : I4LimKind)
    (h : k.ScaleOK z n r) (ht : t ∈ Icc (z ^ (n + 1) * √z) (z ^ n * √z)) :
    |(t - r)⁻¹ - k.scaleKernel (z ^ (n + 1)) t| ≤ 4 * √z / t := by
  have h₀ : 0 < √z := sqrt_pos.mpr hz.1
  have hz₁ := pow_pos hz.1 (n + 1)
  have hc : 0 < z ^ (n + 1) * √z := mul_pos hz₁ h₀
  have ht₀ := hc.trans_le ht.1
  have he : 4 * z ^ (n + 2) = 4 * √z * (z ^ (n + 1) * √z) := by
    linear_combination (-4 * z ^ (n + 1)) * mul_self_sqrt hz.1.le
  cases k with
  | low =>
    have := i4_lim_kernel_near (s := 0) h.1 le_rfl hc ht.1 (by rw [sub_zero, ← he]; exact h.2)
    simpa only [sub_zero, I4LimKind.scaleKernel] using this
  | merge =>
    have := i4_lim_kernel_near (s := -z ^ (n + 1)) h.1 (by linarith) hc ht.1
      (by rw [sub_neg_eq_add, ← he]; exact h.2)
    simpa only [sub_neg_eq_add, I4LimKind.scaleKernel] using this
  | far =>
    have hs : √z ≤ 1 / 2 := by rw [sqrt_le_left (by norm_num)]; linarith [hz.2]
    have hzn := pow_le_one₀ (n := n) hz.1.le (by linarith [hz.2])
    have hd := i4_lim_far_distance (z := z) (r := r) (n := n) ⟨hz.1, by linarith [hz.2]⟩ ht₀
      (ht.2.trans ((mul_le_of_le_one_left h₀.le hzn).trans hs)) h
    have hr : 0 < |t - r| := by linarith [pow_pos hz.1 n]
    simp only [I4LimKind.scaleKernel, sub_zero]
    rw [abs_inv, inv_eq_one_div, div_le_div_iff₀ hr ht₀, one_mul]
    calc
      t ≤ z ^ n * √z := ht.2
      _ ≤ 2 * |t - r| * √z := mul_le_mul_of_nonneg_right hd h₀.le
      _ ≤ _ := by nlinarith [mul_pos hr h₀]

theorem i4_lim_unit_kernel {z r t : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 8)) (k : I4LimKind)
    (h : k.UnitOK z r) (ht : t ∈ Icc √z (1 / 2)) :
    |(t - r)⁻¹ - k.unitKernel t| ≤ 16 * √z / t := by
  have h₀ : 0 < √z := sqrt_pos.mpr hz.1
  have ht₀ := h₀.trans_le ht.1
  have hs := mul_self_sqrt hz.1.le
  have hs₁ : √z ≤ 1 / 2 := by rw [sqrt_le_left (by norm_num)]; linarith [hz.2]
  have hzs : z ≤ √z := by nlinarith
  cases k with
  | low =>
    have := i4_lim_kernel_near (s := 0) (D := 16) (x := √z) h.1 le_rfl h₀ ht.1
      (by rw [sub_zero, mul_assoc, hs]; linarith [h.2, hz.1])
    simpa only [sub_zero, I4LimKind.unitKernel] using this
  | merge =>
    have h₁ : 0 < r - t := by linarith [h.1, ht.2]
    have h₂ : 0 < 1 - t := by linarith [ht.2]
    have h₃ : (t - r)⁻¹ - (t - 1)⁻¹ = (r - 1) / ((r - t) * (1 - t)) := by
      have h₁' : t - r ≠ 0 := by linarith
      have h₂' : t - 1 ≠ 0 := by linarith
      field_simp
      ring
    simp only [I4LimKind.unitKernel]
    rw [h₃, abs_div, abs_of_pos (mul_pos h₁ h₂), abs_of_nonneg (sub_nonneg.mpr h.1),
      div_le_div_iff₀ (mul_pos h₁ h₂) ht₀]
    have h₄ : 1 / 4 ≤ (r - t) * (1 - t) := by nlinarith [h.1, ht.2]
    calc
      (r - 1) * t ≤ 4 * z * (1 / 2) := mul_le_mul h.2 ht.2 ht₀.le (by linarith [hz.1])
      _ ≤ 16 * √z * (1 / 4) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)
  | far =>
    have h₁ : 1 ≤ 4 * z * |r| := h
    have h₂ : 2 ≤ |r| := by nlinarith [hz.1, hz.2, abs_nonneg r]
    have h₃ : |r| - t ≤ |t - r| := by
      have := abs_sub_abs_le_abs_sub r t
      rwa [abs_of_pos ht₀, abs_sub_comm] at this
    have hr : 0 < |t - r| := by linarith [ht.2]
    simp only [I4LimKind.unitKernel, sub_zero]
    rw [abs_inv, inv_eq_one_div, div_le_div_iff₀ hr ht₀, one_mul]
    have h₄ : |r| / 2 ≤ |t - r| := by linarith [ht.2]
    calc
      t ≤ 1 := by linarith [ht.2]
      _ ≤ 4 * z * |r| := h₁
      _ ≤ 4 * √z * (2 * |t - r|) := mul_le_mul (by linarith) (by linarith) (abs_nonneg _)
        (by positivity)
      _ ≤ _ := by nlinarith [mul_pos hr h₀]

section Side

variable [DecidableEq α] [DecidableEq β] {r : ℝ → α → ℝ} {a : α} {b₀ b₁ : β}

/-- The expansion after all scales of a list, below the scale `z ^ n`. -/
theorem i4_lim_after_scales (hb : b₀ ≠ b₁)
    (ha : ∀ᶠ z in 𝓝[>] (0 : ℝ), r z a = 0)
    (hF : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 1, ∀ e w,
      HasDerivAt (i4OuterWord (fun e t => (t - r z e)⁻¹) a (e :: w))
        ((t - r z e)⁻¹ * i4OuterWord (fun e t => (t - r z e)⁻¹) a w t) t)
    (ks : List (α → I4LimKind)) (n : ℕ)
    (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ e ≠ a, r z e ≤ -z ^ (n + ks.length) ∨ 1 ≤ r z e)
    (hk : ∀ᶠ z in 𝓝[>] (0 : ℝ), i4LimStagesOK z (r z) n ks) (hc : I4LimChain a ks)
    (w : List α) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun z => i4OuterWord (fun e t => (t - r z e)⁻¹) a w (z ^ n * √z))
      (i4LimConv (i4LimLog (i4LimNear a ks) ((n : ℝ) + 1 / 2)) (i4LimFold b₀ b₁ n ks) w) := by
  have hI : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo (0 : ℝ) (1 / 8) := Ioo_mem_nhdsGT (by norm_num)
  induction ks generalizing n w with
  | nil =>
    have hu : i4LimConv (i4LimLog (fun e => decide (e = a)) ((n : ℝ) + 1 / 2))
        (i4LimLog (fun _ : α => false) 0) w =
        i4LimLog (fun e => decide (e = a)) ((n : ℝ) + 1 / 2) w := by
      have h₀ : i4LimLog (fun _ : α => false) 0 = i4LimLog (fun e => decide (e = a)) 0 := by
        simp only [i4LimLog, map_zero, zero_mul]
      rw [h₀, i4_lim_log_add, add_zero]
    simp only [i4LimNear, i4LimFold]
    rw [hu]
    refine i4_lim_start_expansion (K := fun z e t => (t - r z e)⁻¹) (c := fun z => z ^ n * √z)
      (δ := fun z => 2 * √z) ?_ ?_ ?_ (i4_lim_negl_mul_sqrt 2) w
    · filter_upwards [ha] with z hz t
      rw [hz, sub_zero]
    · filter_upwards [hI] with z hz
      have h₀ := sqrt_pos.mpr hz.1
      refine ⟨mul_pos (pow_pos hz.1 n) h₀, ?_⟩
      rw [log_mul (pow_pos hz.1 n).ne' h₀.ne', log_pow, log_sqrt hz.1.le]
      ring
    · filter_upwards [hI, hs] with z hz hs t ht e he
      have h₀ := sqrt_pos.mpr hz.1
      have hn := pow_pos hz.1 n
      have hzn := pow_le_one₀ (n := n) hz.1.le (by linarith [hz.2])
      have hs₁ : √z ≤ 1 / 2 := by rw [sqrt_le_left (by norm_num)]; linarith [hz.2]
      have hd := i4_lim_far_distance (z := z) (n := n) ⟨hz.1, by linarith [hz.2]⟩ ht.1
        (ht.2.trans ((mul_le_of_le_one_left h₀.le hzn).trans hs₁))
        (by simpa only [List.length_nil, add_zero] using hs e he)
      have hr : 0 < |t - r z e| := by linarith
      rw [abs_inv, inv_eq_one_div, mul_div_mul_right _ _ h₀.ne', div_le_div_iff₀ hr hn, one_mul]
      exact hd
  | cons k ks ih =>
    have ih' (w : List α) := ih (n + 1)
      (hs.mono fun z h e he => by
        have := h e he
        rwa [List.length_cons, ← add_assoc, add_right_comm] at this)
      (hk.mono fun z h => h.2) hc.2 w
    rw [← _root_.funext hc.1] at ih'
    exact i4_lim_stage hb (K := fun z e t => (t - r z e)⁻¹)
      (F := fun z => i4OuterWord (fun e t => (t - r z e)⁻¹) a) n k _ (i4_lim_fold_nil b₀ b₁ _ ks)
      (D := 4) (fun _ _ => rfl) hF
      (by
        filter_upwards [hI, hk] with z hz hk t ht e
        exact i4_lim_scale_kernel hz (k e) (hk.1 e) ht) ih' w

/-- The expansion of the anchored words at the cut one half. -/
theorem i4_lim_side {c₀ c₁ : β} (hb : b₀ ≠ b₁) (hcc : c₀ ≠ c₁)
    (ha : ∀ᶠ z in 𝓝[>] (0 : ℝ), r z a = 0)
    (hF : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 1, ∀ e w,
      HasDerivAt (i4OuterWord (fun e t => (t - r z e)⁻¹) a (e :: w))
        ((t - r z e)⁻¹ * i4OuterWord (fun e t => (t - r z e)⁻¹) a w t) t)
    (ks : List (α → I4LimKind)) (k : α → I4LimKind)
    (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ e ≠ a, r z e ≤ -z ^ ks.length ∨ 1 ≤ r z e)
    (hk : ∀ᶠ z in 𝓝[>] (0 : ℝ), i4LimStagesOK z (r z) 0 ks) (hc : I4LimChain a ks)
    (hu : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ e, (k e).UnitOK z (r z e))
    (hkc : ∀ e, (k e).isLow = i4LimNear a ks e) (w : List α) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun z => i4OuterWord (fun e t => (t - r z e)⁻¹) a w (1 / 2))
      (i4LimConv (i4LimPull c₀ c₁ (fun e => C ((k e).lowCoeff : ℝ))
        (fun e => C ((k e).mergeCoeff : ℝ)) fun u => C (i4LimModel c₀ c₁ u (1 / 2)))
        (i4LimFold b₀ b₁ 0 ks) w) := by
  have hI : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo (0 : ℝ) (1 / 8) := Ioo_mem_nhdsGT (by norm_num)
  have h (w : List α) := i4_lim_after_scales hb ha hF ks 0
    (by simpa only [zero_add] using hs) hk hc w
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h
  rw [← _root_.funext hkc] at h
  exact i4_lim_final hcc (K := fun z e t => (t - r z e)⁻¹)
    (F := fun z => i4OuterWord (fun e t => (t - r z e)⁻¹) a) k _ (i4_lim_fold_nil b₀ b₁ _ ks)
    (D := 16) (fun _ _ => rfl) hF
    (by
      filter_upwards [hI, hu] with z hz hu t ht e
      exact i4_lim_unit_kernel hz (k e) (hu e) ht) h w

end Side

end QED.ThreeLoopE

end
