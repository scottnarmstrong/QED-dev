/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayLimitModel

/-!
# Set (e), master I₄: crossing one merging scale

At the scale `z ^ (n + 1)` some roots join the basepoint. The words on
both sides of the scale are compared with the exact two-root solution in
the coordinate `t / (t + z ^ (n + 1))`. The last comparison, up to the
cut one half, uses the coordinate `t` itself.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- The position of a letter at a given scale: already at the basepoint, joining it
at this scale, or far away. -/
inductive I4LimKind
  | low | merge | far
  deriving DecidableEq

namespace I4LimKind

/-- The weight of the letters already at the basepoint. -/
def lowCoeff {R : Type*} [Zero R] [One R] : I4LimKind → R
  | .low => 1
  | .merge | .far => 0

/-- The weight of the joining letters. -/
def mergeCoeff {R : Type*} [Zero R] [One R] : I4LimKind → R
  | .merge => 1
  | .low | .far => 0

/-- Minus the weight of all letters at the basepoint after the scale. -/
def negCoeff {R : Type*} [Zero R] [One R] [Neg R] : I4LimKind → R
  | .low | .merge => -1
  | .far => 0

/-- The letters at the basepoint before the scale. -/
def isLow : I4LimKind → Bool
  | .low => true
  | .merge | .far => false

/-- The letters at the basepoint after the scale. -/
def isNear : I4LimKind → Bool
  | .low | .merge => true
  | .far => false

/-- The limiting kernel at the scale `s`. -/
noncomputable def scaleKernel (s t : ℝ) : I4LimKind → ℝ
  | .low => t⁻¹
  | .merge => (t + s)⁻¹
  | .far => 0

/-- The limiting kernel at unit scale. -/
noncomputable def unitKernel (t : ℝ) : I4LimKind → ℝ
  | .low => t⁻¹
  | .merge => (t - 1)⁻¹
  | .far => 0

end I4LimKind

variable {α β : Type*}

theorem i4_lim_pull_log_low (b₀ b₁ : β) [DecidableEq β] (hb : b₀ ≠ b₁) (k : α → I4LimKind)
    (q : α → ℝ) (κ : ℝ) (w : List α) :
    i4LimPull b₀ b₁ (fun e => C ((k e).lowCoeff : ℝ)) (fun e => C (q e))
      (i4LimLog (fun e => decide (e = b₀)) κ) w = i4LimLog (fun e => (k e).isLow) κ w := by
  rw [i4LimLog, i4_lim_pull_exp, i4LimLog]
  congr 1
  funext e
  cases k e <;> simp [I4LimKind.lowCoeff, I4LimKind.isLow, hb.symm]

theorem i4_lim_pull_log_near (b₀ b₁ : β) [DecidableEq β] (hb : b₀ ≠ b₁) (k : α → I4LimKind)
    (κ : ℝ) (w : List α) :
    i4LimPull b₀ b₁ (fun e => C ((k e).lowCoeff : ℝ)) (fun e => C ((k e).negCoeff : ℝ))
      (i4LimLog (fun e => decide (e = b₁)) κ) w = i4LimLog (fun e => (k e).isNear) (-κ) w := by
  rw [i4LimLog, i4_lim_pull_exp, i4LimLog]
  congr 1
  funext e
  cases k e <;> simp [I4LimKind.lowCoeff, I4LimKind.negCoeff, I4LimKind.isNear, hb]

/-- The polynomial functional after the scale `z ^ (n + 1)`. -/
noncomputable def i4LimStage [DecidableEq β] (b₀ b₁ : β) (n : ℕ) (k : α → I4LimKind)
    (P : List α → Polynomial ℝ) : List α → Polynomial ℝ :=
  i4LimConv (i4LimLog (fun e => (k e).isNear) (-((n : ℝ) + 1)))
    (i4LimConv (i4LimPull b₀ b₁ (fun e => C ((k e).lowCoeff : ℝ))
        (fun e => C ((k e).negCoeff : ℝ)) fun u => C (i4OuterTwoRootEndpoint b₀ b₁ u))
      (i4LimConv (i4LimLog (fun e => (k e).isLow) ((n : ℝ) + 1)) P))

private theorem i4_lim_half_map_sqrt {F : ℝ → ℝ} {P : Polynomial ℝ}
    (h : I4OuterLogExpansion (𝓝[>] 0) F P) :
    I4OuterLogExpansion (𝓝[>] 0) (fun z => F (i4OuterHalfMap √z)) (P.comp (C (1 / 2) * X)) :=
  i4_lim_expansion_sqrt (i4_outer_log_expansion_half_map h)

theorem i4_lim_log_comp (S : α → Bool) (κ μ : ℝ) (w : List α) :
    (i4LimLog S κ w).comp (C μ * X) = i4LimLog S (κ * μ) w := by
  by_cases h : ∀ e ∈ w, S e = true
  · rw [i4_lim_log_of_all h, i4_lim_log_of_all h]
    simp only [mul_comp, C_comp, pow_comp, X_comp, map_mul, mul_assoc]
  · push Not at h
    obtain ⟨e, he, hS⟩ := h
    have hS' : S e = false := by simpa using hS
    rw [i4_lim_log_of_mem he hS', i4_lim_log_of_mem he hS', zero_comp]

private theorem i4_lim_eval_expansion (P : Polynomial ℝ) :
    I4OuterLogExpansion (𝓝[>] 0) (fun z => P.eval (log z)) P := by
  intro n
  simp

private theorem i4_lim_kernel_of_kind (k : I4LimKind) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {b₀ b₁ : β} [DecidableEq β] (hb : b₀ ≠ b₁) :
    k.lowCoeff * (i4OuterTwoRootKernel b₀ b₁ b₀ (t / (t + s)) * (s / (t + s) ^ 2)) +
      k.negCoeff * (i4OuterTwoRootKernel b₀ b₁ b₁ (t / (t + s)) * (s / (t + s) ^ 2)) =
        k.scaleKernel s t := by
  have h₀ : t + s ≠ 0 := (add_pos ht hs).ne'
  have h₁ : t / (t + s) - 1 = -(s / (t + s)) := by field_simp; ring
  rw [i4_lim_two_root_start, i4_lim_two_root_finish hb, h₁]
  cases k <;> simp only [I4LimKind.lowCoeff, I4LimKind.negCoeff, I4LimKind.scaleKernel] <;>
    field_simp <;> ring

/-- Crossing the scale `z ^ (n + 1)`. -/
theorem i4_lim_stage [DecidableEq β] {b₀ b₁ : β} (hb : b₀ ≠ b₁)
    {K : ℝ → α → ℝ → ℝ} {F : ℝ → List α → ℝ → ℝ} (n : ℕ) (k : α → I4LimKind)
    (P : List α → Polynomial ℝ) (hP : P [] = 1) {D : ℝ}
    (hF₀ : ∀ z t, F z [] t = 1)
    (hF : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 1, ∀ e w,
      HasDerivAt (F z (e :: w)) (K z e t * F z w t) t)
    (hK : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (z ^ (n + 1) * √z) (z ^ n * √z), ∀ e,
      |K z e t - (k e).scaleKernel (z ^ (n + 1)) t| ≤ D * √z / t)
    (hM : ∀ w, I4OuterLogExpansion (𝓝[>] 0) (fun z => F z w (z ^ (n + 1) * √z))
      (i4LimConv (i4LimLog (fun e => (k e).isLow) (((n + 1 : ℕ) : ℝ) + 1 / 2)) P w))
    (w : List α) :
    I4OuterLogExpansion (𝓝[>] 0) (fun z => F z w (z ^ n * √z))
      (i4LimConv (i4LimLog (fun e => (k e).isNear) ((n : ℝ) + 1 / 2))
        (i4LimStage b₀ b₁ n k P) w) := by
  set p : α → ℝ := fun e => (k e).lowCoeff with hp
  set q : α → ℝ := fun e => (k e).negCoeff with hq
  set Q := i4LimConv (i4LimLog (fun e => (k e).isLow) ((n : ℝ) + 1)) P with hQ
  have hQ₀ : Q [] = 1 := by rw [hQ, i4LimConv, i4_lim_log_nil, hP, one_mul]
  let A : ℝ → List α → ℝ → ℝ := fun z w t =>
    i4LimConv (i4LimPull b₀ b₁ p q fun u => i4LimModel b₀ b₁ u (t / (t + z ^ (n + 1))))
      (fun u => (Q u).eval (log z)) w
  have hI : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hs {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : 0 < √z ∧ √z < 1 ∧ √z * √z = z :=
    ⟨sqrt_pos.mpr hz.1, by rw [sqrt_lt' one_pos]; simpa using hz.2, mul_self_sqrt hz.1.le⟩
  -- expansion of the comparison system before the scale
  have hAc (w : List α) : I4OuterLogExpansion (𝓝[>] 0) (fun z => A z w (z ^ (n + 1) * √z))
      (i4LimConv (i4LimLog (fun e => (k e).isLow) (((n + 1 : ℕ) : ℝ) + 1 / 2)) P w) := by
    have h := i4_lim_expansion_conv (i4_lim_expansion_pull b₀ b₁ p q
      (F := fun z u => i4LimModel b₀ b₁ u (i4OuterHalfMap √z)) fun u =>
        i4_lim_half_map_sqrt (i4_lim_model_zero b₀ b₁ u)) (fun u => i4_lim_eval_expansion (Q u)) w
    simp only [i4_lim_log_comp, one_mul] at h
    have h₁ : i4LimConv (i4LimPull b₀ b₁ (fun e => C (p e)) (fun e => C (q e))
        (i4LimLog (fun e => decide (e = b₀)) (1 / 2))) Q w =
        i4LimConv (i4LimLog (fun e => (k e).isLow) (((n + 1 : ℕ) : ℝ) + 1 / 2)) P w := by
      rw [_root_.funext (i4_lim_pull_log_low b₀ b₁ hb k q (1 / 2)), hQ, ← i4_lim_conv_assoc,
        _root_.funext (i4_lim_log_add _ (1 / 2) ((n : ℝ) + 1))]
      congr 2
      push_cast
      ring
    rw [← h₁]
    refine i4_outer_log_expansion_congr h ?_
    filter_upwards [hI] with z hz
    obtain ⟨h₀, _, _⟩ := hs hz
    have hz₀ := pow_pos hz.1 (n + 1)
    have he : i4OuterHalfMap √z = z ^ (n + 1) * √z / (z ^ (n + 1) * √z + z ^ (n + 1)) := by
      unfold i4OuterHalfMap
      field_simp
      ring
    simp only [A, he]
  -- expansion of the comparison system after the scale
  have hAd (w : List α) : I4OuterLogExpansion (𝓝[>] 0) (fun z => A z w (z ^ n * √z))
      (i4LimConv (i4LimLog (fun e => (k e).isNear) ((n : ℝ) + 1 / 2))
        (i4LimStage b₀ b₁ n k P) w) := by
    have h := i4_lim_expansion_conv (i4_lim_expansion_pull b₀ b₁ p q
      (F := fun z u => i4LimModel b₀ b₁ u (1 - i4OuterHalfMap √z)) fun u =>
        i4_lim_half_map_sqrt (i4_lim_model_one hb u)) (fun u => i4_lim_eval_expansion (Q u)) w
    have hc (u : List β) : (i4LimConv (i4LimLog (fun e => decide (e = b₁)) 1)
        (fun u => C (i4OuterTwoRootEndpoint b₀ b₁ u)) u).comp (C (1 / 2) * X) =
        i4LimConv (i4LimLog (fun e => decide (e = b₁)) (1 / 2))
          (fun u => C (i4OuterTwoRootEndpoint b₀ b₁ u)) u := by
      rw [i4_lim_conv_hom (φ := fun R : Polynomial ℝ => R.comp (C (1 / 2) * X))
        (fun _ _ => add_comp) (fun _ _ => mul_comp _ _ _)]
      simp only [i4_lim_log_comp, one_mul, C_comp]
    simp only [hc] at h
    have h₁ : i4LimConv (i4LimPull b₀ b₁ (fun e => C (p e)) (fun e => C (q e))
        (i4LimConv (i4LimLog (fun e => decide (e = b₁)) (1 / 2))
          fun u => C (i4OuterTwoRootEndpoint b₀ b₁ u))) Q w =
        i4LimConv (i4LimLog (fun e => (k e).isNear) ((n : ℝ) + 1 / 2))
          (i4LimStage b₀ b₁ n k P) w := by
      rw [_root_.funext (i4_lim_pull_conv b₀ b₁ _ _ _ _),
        _root_.funext (i4_lim_pull_log_near b₀ b₁ hb k (1 / 2)),
        i4LimStage, ← i4_lim_conv_assoc (i4LimLog (fun e => (k e).isNear) ((n : ℝ) + 1 / 2)),
        _root_.funext (i4_lim_log_add _ ((n : ℝ) + 1 / 2) (-((n : ℝ) + 1))), i4_lim_conv_assoc]
      congr 2
      ring
    rw [← h₁]
    refine i4_outer_log_expansion_congr h ?_
    filter_upwards [hI] with z hz
    obtain ⟨h₀, _, h₂⟩ := hs hz
    have hz₀ := pow_pos hz.1 n
    have he : 1 - i4OuterHalfMap √z = z ^ n * √z / (z ^ n * √z + z ^ (n + 1)) := by
      have he' {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
          1 - r / (1 + r) = y * r / (y * r + y * (r * r)) := by
        field_simp
        ring
      have h := he' h₀ hz₀
      rw [h₂] at h
      rw [i4OuterHalfMap, pow_succ, h]
    simp only [A, he]
  have hprop := i4_lim_propagate (K := K) (L := fun z e t => (k e).scaleKernel (z ^ (n + 1)) t)
    (F := F) (A := A) (c := fun z => z ^ (n + 1) * √z) (d := fun z => z ^ n * √z)
    (δ := fun z => D * √z) (m := (n : ℝ) + 1 + 1 / 2) (M := 1) zero_le_one ?_
    (Eventually.of_forall fun z t _ => hF₀ z t) ?_ ?_ ?_ ?_ hK (i4_lim_negl_mul_sqrt D)
    (fun w => i4_lim_tame_of_expansion (hAc w)) (fun w => ?_) w
  · have h := i4_outer_log_expansion_add (i4_lim_negl_iff.mp hprop) (hAd w)
    rw [zero_add] at h
    exact i4_outer_log_expansion_congr h (Eventually.of_forall fun z => sub_add_cancel _ _)
  · filter_upwards [hI] with z hz
    obtain ⟨h₀, h₁, _⟩ := hs hz
    have hz₀ := pow_pos hz.1 n
    refine ⟨mul_pos (pow_pos hz.1 _) h₀, ?_, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz.1.le hz.2.le (Nat.le_succ n)) h₀.le
    · exact (mul_le_of_le_one_left h₀.le (pow_le_one₀ hz.1.le hz.2.le)).trans h₁.le
    · rw [log_mul (pow_pos hz.1 _).ne' h₀.ne', log_pow, log_sqrt hz.1.le,
        show ((n + 1 : ℕ) : ℝ) * log z + log z / 2 = ((n : ℝ) + 1 + 1 / 2) * log z by
          push_cast; ring, abs_mul, abs_of_pos (by positivity)]
  · refine Eventually.of_forall fun z t _ => ?_
    simp only [A, i4LimConv, i4LimPull, hQ₀, i4_lim_model_nil, eval_one, mul_one]
  · filter_upwards [hF, hI] with z h hz t ht e w
    obtain ⟨h₀, h₁, _⟩ := hs hz
    have hz₀ := pow_pos hz.1 (n + 1)
    refine h t ⟨(mul_pos hz₀ h₀).trans_le ht.1, ht.2.trans_lt ?_⟩ e w
    exact (mul_le_of_le_one_left h₀.le (pow_le_one₀ hz.1.le hz.2.le)).trans_lt h₁
  · filter_upwards [hI] with z hz t ht e w
    have hz₀ := pow_pos hz.1 (n + 1)
    have ht₀ : 0 < t := (mul_pos hz₀ (hs hz).1).trans_le ht.1
    have hts := add_pos ht₀ hz₀
    have hx : t / (t + z ^ (n + 1)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos ht₀ hts, (div_lt_one hts).mpr (lt_add_of_pos_right t hz₀)⟩
    have hd : HasDerivAt (fun t => t / (t + z ^ (n + 1)))
        (z ^ (n + 1) / (t + z ^ (n + 1)) ^ 2) t :=
      ((hasDerivAt_id' t).div ((hasDerivAt_id' t).add_const _) hts.ne').congr_deriv (by ring)
    have hm (b : β) (u : List β) :
        HasDerivAt (fun t => i4LimModel b₀ b₁ (b :: u) (t / (t + z ^ (n + 1))))
          (i4OuterTwoRootKernel b₀ b₁ b (t / (t + z ^ (n + 1))) *
            (z ^ (n + 1) / (t + z ^ (n + 1)) ^ 2) *
              i4LimModel b₀ b₁ u (t / (t + z ^ (n + 1)))) t :=
      ((i4_lim_model_hasDerivAt b₀ b₁ b u hx).comp t hd).congr_deriv (by ring)
    have h := i4_lim_approx_hasDerivAt b₀ b₁ p q
      (f := fun u t => i4LimModel b₀ b₁ u (t / (t + z ^ (n + 1)))) (hasDerivAt_const t 1)
      (hm b₀) (hm b₁) (fun u => (Q u).eval (log z)) e w
    rw [i4_lim_kernel_of_kind (k e) hz₀ ht₀ hb] at h
    exact h
  · filter_upwards [hI] with z hz t ht e
    have hz₀ := pow_pos hz.1 (n + 1)
    have ht₀ : 0 < t := (mul_pos hz₀ (hs hz).1).trans_le ht.1
    rw [one_div]
    cases k e
    · exact (abs_of_pos (inv_pos.mpr ht₀)).le
    · change |(t + z ^ (n + 1))⁻¹| ≤ _
      rw [abs_of_pos (inv_pos.mpr (add_pos ht₀ hz₀))]
      exact inv_anti₀ ht₀ (le_add_of_nonneg_right hz₀.le)
    · change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      exact (inv_pos.mpr ht₀).le
  · have h := i4_outer_log_expansion_sub (hM w) (hAc w)
    rw [sub_self] at h
    exact i4_lim_negl_iff.mpr h

/-- The last comparison, from the square root of the parameter to the cut one half. -/
theorem i4_lim_final [DecidableEq β] {b₀ b₁ : β} (hb : b₀ ≠ b₁)
    {K : ℝ → α → ℝ → ℝ} {F : ℝ → List α → ℝ → ℝ} (k : α → I4LimKind)
    (P : List α → Polynomial ℝ) (hP : P [] = 1) {D : ℝ}
    (hF₀ : ∀ z t, F z [] t = 1)
    (hF : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 1, ∀ e w,
      HasDerivAt (F z (e :: w)) (K z e t * F z w t) t)
    (hK : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc √z (1 / 2), ∀ e,
      |K z e t - (k e).unitKernel t| ≤ D * √z / t)
    (hM : ∀ w, I4OuterLogExpansion (𝓝[>] 0) (fun z => F z w √z)
      (i4LimConv (i4LimLog (fun e => (k e).isLow) (1 / 2)) P w))
    (w : List α) :
    I4OuterLogExpansion (𝓝[>] 0) (fun z => F z w (1 / 2))
      (i4LimConv (i4LimPull b₀ b₁ (fun e => C ((k e).lowCoeff : ℝ))
        (fun e => C ((k e).mergeCoeff : ℝ)) fun u => C (i4LimModel b₀ b₁ u (1 / 2))) P w) := by
  set p : α → ℝ := fun e => (k e).lowCoeff with hp
  set q : α → ℝ := fun e => (k e).mergeCoeff with hq
  let A : ℝ → List α → ℝ → ℝ := fun z w t =>
    i4LimConv (i4LimPull b₀ b₁ p q fun u => i4LimModel b₀ b₁ u t)
      (fun u => (P u).eval (log z)) w
  have hI : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  have hs {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 4)) : 0 < √z ∧ √z ≤ 1 / 2 :=
    ⟨sqrt_pos.mpr hz.1, by rw [sqrt_le_left (by norm_num)]; linarith [hz.2]⟩
  have hAc (w : List α) : I4OuterLogExpansion (𝓝[>] 0) (fun z => A z w √z)
      (i4LimConv (i4LimLog (fun e => (k e).isLow) (1 / 2)) P w) := by
    have h := i4_lim_expansion_conv (i4_lim_expansion_pull b₀ b₁ p q
      (F := fun z u => i4LimModel b₀ b₁ u √z) fun u =>
        i4_lim_expansion_sqrt (i4_lim_model_zero b₀ b₁ u)) (fun u => i4_lim_eval_expansion (P u)) w
    simp only [i4_lim_log_comp, one_mul] at h
    rwa [_root_.funext (i4_lim_pull_log_low b₀ b₁ hb k q (1 / 2))] at h
  have hAd (w : List α) : I4OuterLogExpansion (𝓝[>] 0) (fun z => A z w (1 / 2))
      (i4LimConv (i4LimPull b₀ b₁ (fun e => C (p e)) (fun e => C (q e))
        fun u => C (i4LimModel b₀ b₁ u (1 / 2))) P w) :=
    i4_lim_expansion_conv (i4_lim_expansion_pull b₀ b₁ p q
      (F := fun _ u => i4LimModel b₀ b₁ u (1 / 2)) fun u => i4_outer_log_expansion_const _ _)
      (fun u => i4_lim_eval_expansion (P u)) w
  have hprop := i4_lim_propagate (K := K) (L := fun _ e t => (k e).unitKernel t)
    (F := F) (A := A) (c := fun z => √z) (d := fun _ => 1 / 2)
    (δ := fun z => D * √z) (m := 1 / 2) (M := 1) zero_le_one ?_
    (Eventually.of_forall fun z t _ => hF₀ z t) ?_ ?_ ?_ ?_ hK (i4_lim_negl_mul_sqrt D)
    (fun w => i4_lim_tame_of_expansion (hAc w)) (fun w => ?_) w
  · have h := i4_outer_log_expansion_add (i4_lim_negl_iff.mp hprop) (hAd w)
    rw [zero_add] at h
    exact i4_outer_log_expansion_congr h (Eventually.of_forall fun z => sub_add_cancel _ _)
  · filter_upwards [hI] with z hz
    refine ⟨(hs hz).1, (hs hz).2, by norm_num, ?_⟩
    rw [log_sqrt hz.1.le, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_eq_inv_mul _ _).trans_le (by norm_num)
  · refine Eventually.of_forall fun z t _ => ?_
    simp only [A, i4LimConv, i4LimPull, hP, i4_lim_model_nil, eval_one, mul_one]
  · filter_upwards [hF, hI] with z h hz t ht e w
    exact h t ⟨(hs hz).1.trans_le ht.1, ht.2.trans_lt (by norm_num)⟩ e w
  · filter_upwards [hI] with z hz t ht e w
    have ht₀ : t ∈ Ioo (0 : ℝ) 1 := ⟨(hs hz).1.trans_le ht.1, ht.2.trans_lt (by norm_num)⟩
    have h := i4_lim_approx_hasDerivAt b₀ b₁ p q
      (f := fun u t => i4LimModel b₀ b₁ u t) (hasDerivAt_const t 1)
      (fun u => i4_lim_model_hasDerivAt b₀ b₁ b₀ u ht₀)
      (fun u => i4_lim_model_hasDerivAt b₀ b₁ b₁ u ht₀) (fun u => (P u).eval (log z)) e w
    refine h.congr_deriv (congrArg (· * A z w t) ?_)
    rw [i4_lim_two_root_start, i4_lim_two_root_finish hb]
    simp only [hp, hq]
    cases k e <;> simp [I4LimKind.lowCoeff, I4LimKind.mergeCoeff, I4LimKind.unitKernel]
  · filter_upwards [hI] with z hz t ht e
    have ht₀ : 0 < t := (hs hz).1.trans_le ht.1
    rw [one_div]
    cases k e
    · exact (abs_of_pos (inv_pos.mpr ht₀)).le
    · change |(t - 1)⁻¹| ≤ _
      have h : 0 < 1 - t := by linarith [ht.2]
      rw [abs_inv, abs_sub_comm, abs_of_pos h]
      exact inv_anti₀ ht₀ (by linarith [ht.2])
    · change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      exact (inv_pos.mpr ht₀).le
  · have h := i4_outer_log_expansion_sub (hM w) (hAc w)
    rw [sub_self] at h
    exact i4_lim_negl_iff.mpr h

end QED.ThreeLoopE

end
