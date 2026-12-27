/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceInnerPilot
public import QED.FourLoop.SetTwoB.TwinSpaceEdge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The averages when both squares move together

The derivatives of the averages in the two squares have poles at `t = s`. In the sum of the two
derivatives, the derivative along a line on which `t - s` is constant, the poles cancel. The sum is
a combination of the averages with coefficients that are regular at `t = s`. It is therefore
continuous there, and its first order change is bounded if this holds for the averages.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Forms
open Diag Pilot Flow
variable {s t d s₀ : ℝ} {f g : ℝ → ℝ → ℝ}

/-- Continuous for positive squares, with a change from `t = s` to `t = s + d` which is bounded by
a multiple of `d`, locally uniformly in `s`. -/
structure Flat (f : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) positive
  near : ∀ s₀, 0 < s₀ → ∃ U ∈ 𝓝 s₀, Near U f

theorem near_mono {U V : Set ℝ} (h : Near U f) (hV : V ⊆ U) : Near V f := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun s hs => h s (hV hs)⟩

namespace Flat

theorem add (hf : Flat f) (hg : Flat g) : Flat fun s t => f s t + g s t :=
  ⟨hf.cont.add hg.cont, fun s₀ h => by
    obtain ⟨U, hU, a⟩ := hf.near s₀ h
    obtain ⟨V, hV, b⟩ := hg.near s₀ h
    exact ⟨U ∩ V, inter_mem hU hV, (near_mono a inter_subset_left).add
      (near_mono b inter_subset_right)⟩⟩

theorem mul (hf : Flat f) (hg : Flat g) : Flat fun s t => f s t * g s t :=
  ⟨hf.cont.mul hg.cont, fun s₀ h => by
    obtain ⟨U, hU, a⟩ := hf.near s₀ h
    obtain ⟨V, hV, b⟩ := hg.near s₀ h
    exact ⟨U ∩ V, inter_mem hU hV, (near_mono a inter_subset_left).mul
      (near_mono b inter_subset_right)⟩⟩

/-- A compact neighbourhood of a point on which a continuous function is bounded. -/
theorem bounded (hf : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) positive) (hs₀ : 0 < s₀) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc (s₀ / 2) (2 * s₀), ∀ t ∈ Icc (s₀ / 2) (2 * s₀ + 1), |f s t| ≤ C := by
  have h : 0 < s₀ / 2 := by positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (s₀ / 2) (2 * s₀) ×ˢ Icc (s₀ / 2) (2 * s₀ + 1))).exists_bound_of_continuousOn
      (hf.mono fun z hz => ⟨h.trans_le hz.1.1, h.trans_le hz.2.1⟩)
  exact ⟨|C|, abs_nonneg C, fun s hs t ht => (hC (s, t) ⟨hs, ht⟩).trans (le_abs_self C)⟩

theorem nhd (hs₀ : 0 < s₀) : Icc (s₀ / 2) (2 * s₀) ∈ 𝓝 s₀ :=
  Icc_mem_nhds (by linarith) (by linarith)

/-- A function with a continuous derivative in `t`. -/
theorem smooth {f' : ℝ → ℝ → ℝ} (hc : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) positive)
    (hc' : ContinuousOn (fun z : ℝ × ℝ => f' z.1 z.2) positive)
    (hd : ∀ s t, 0 < s → 0 < t → HasDerivAt (f s) (f' s t) t) : Flat f := by
  refine ⟨hc, fun s₀ hs₀ => ⟨_, nhd hs₀, ?_⟩⟩
  obtain ⟨C, hC, h⟩ := bounded hc hs₀
  obtain ⟨D, hD, h'⟩ := bounded hc' hs₀
  refine ⟨C + D, by positivity, fun s hs => ⟨?_, fun d hd₀ hd₁ => ?_⟩⟩
  · linarith [h s hs s ⟨hs.1, by linarith [hs.2]⟩]
  · have hs' : 0 < s := (by positivity : 0 < s₀ / 2).trans_le hs.1
    have key := (convex_Icc s (s + d)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := D)
      (fun x hx => (hd s x hs' (hs'.trans_le hx.1)).hasDerivWithinAt)
      (fun x hx => h' s hs x ⟨hs.1.trans hx.1, by linarith [hs.2, hx.2]⟩)
      (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    rw [add_sub_cancel_left, Real.norm_of_nonneg hd₀.le] at key
    exact key.trans (mul_le_mul_of_nonneg_right (by linarith) hd₀.le)

theorem const (c : ℝ) : Flat fun _ _ => c :=
  smooth (f' := fun _ _ => 0) continuousOn_const continuousOn_const
    fun _ t _ _ => hasDerivAt_const t c

/-- A function of `s` alone. -/
theorem first {r : ℝ → ℝ} (hr : ContinuousOn r (Ioi 0)) : Flat fun s _ => r s :=
  smooth (f' := fun _ _ => 0) (hr.comp continuousOn_fst fun _ hz => hz.1) continuousOn_const
    fun s t _ _ => hasDerivAt_const t (r s)

/-- A function of `t` alone. -/
theorem second {r r' : ℝ → ℝ} (hr : ∀ t, 0 < t → HasDerivAt r (r' t) t)
    (hr' : ContinuousOn r' (Ioi 0)) : Flat fun _ t => r t :=
  smooth (f' := fun _ t => r' t)
    (ContinuousOn.comp (g := r) (t := Ioi 0) (fun t ht => (hr t ht).continuousAt.continuousWithinAt)
      continuousOn_snd fun _ hz => hz.2)
    (hr'.comp continuousOn_snd fun _ hz => hz.2) fun _ t _ ht => hr t ht

theorem fst : Flat fun s _ => s := first continuousOn_id
theorem snd : Flat fun _ t => t := second (fun t _ => hasDerivAt_id' t) continuousOn_const

theorem neg (hf : Flat f) : Flat fun s t => -f s t := by
  simpa only [neg_one_mul] using (const (-1)).mul hf

theorem sub (hf : Flat f) (hg : Flat g) : Flat fun s t => f s t - g s t := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Flat f) : ∀ n : ℕ, Flat fun s t => f s t ^ n
  | 0 => by simpa only [pow_zero] using const 1
  | n + 1 => by simpa only [pow_succ] using (pow hf n).mul hf

/-- The reciprocal of a function without zeros. -/
theorem inv (hf : Flat f) (h₀ : ∀ s t, 0 < s → 0 < t → f s t ≠ 0) : Flat fun s t => (f s t)⁻¹ := by
  have hc := hf.cont.inv₀ fun z hz => h₀ z.1 z.2 hz.1 hz.2
  refine ⟨hc, fun s₀ hs₀ => ?_⟩
  obtain ⟨U, hU, C, hC, h⟩ := hf.near s₀ hs₀
  obtain ⟨D, hD, h'⟩ := bounded (f := fun s t => (f s t)⁻¹) hc hs₀
  refine ⟨U ∩ Icc (s₀ / 2) (2 * s₀), inter_mem hU (nhd hs₀), D + D * D * C, by positivity,
    fun s hs => ?_⟩
  have hs' : 0 < s := (by positivity : 0 < s₀ / 2).trans_le hs.2.1
  have a := h' s hs.2 s ⟨hs.2.1, by linarith [hs.2.2]⟩
  refine ⟨a.trans (by have : 0 ≤ D * D * C := by positivity
                      linarith), fun d hd₀ hd₁ => ?_⟩
  have b := h' s hs.2 (s + d) ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  have n₁ := h₀ s s hs' hs'
  have n₂ := h₀ s (s + d) hs' (by positivity)
  have e : (f s (s + d))⁻¹ - (f s s)⁻¹ =
      -((f s (s + d))⁻¹ * (f s s)⁻¹ * (f s (s + d) - f s s)) := by field_simp; ring
  rw [e, abs_neg, abs_mul, abs_mul]
  have c := (h s hs.1).2 d hd₀ hd₁
  calc |(f s (s + d))⁻¹| * |(f s s)⁻¹| * |f s (s + d) - f s s| ≤ D * D * (C * d) := by gcongr
    _ ≤ (D + D * D * C) * d := by nlinarith [mul_nonneg hD hd₀.le]

theorem div (hf : Flat f) (hg : Flat g) (h₀ : ∀ s t, 0 < s → 0 < t → g s t ≠ 0) :
    Flat fun s t => f s t / g s t := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h₀)

/-- The averages of the system, from the bounds near `t = s`. -/
theorem joined {n : Fin 7} (h : ∀ s₀, 0 < s₀ → Close n s₀) : Flat (Diag.joined n) :=
  ⟨joined_cont n, fun s₀ hs₀ => by
    obtain ⟨e, he, he'⟩ := (((h s₀ hs₀).near hs₀).and self_mem_nhdsWithin).exists
    have he' : 0 < e := he'
    exact ⟨_, Ioo_mem_nhds (by linarith) (by linarith), he⟩⟩

end Flat

/-! ### The sum of the two derivatives -/

/-- The derivatives of the averages when both squares move together. -/
def glide : Fin 7 → ℝ → ℝ → ℝ
  | 0, s, t =>
    (-(s - 3 * t - 2) / t - joined 0 s t - (s + t + 4) * joined 1 s t - 3 * joined 3 s t) /
      (s * t)
  | 1, s, t =>
    ((s ^ 2 - 6 * s * t + 2 * s - t ^ 2 - 6 * t - 8) / t -
      (s ^ 2 - 2 * s * t + 3 * s + t ^ 2 + 3 * t - 4) * joined 0 s t -
      (s ^ 3 - s ^ 2 * t + 7 * s ^ 2 - s * t ^ 2 + 2 * s * t + 8 * s + t ^ 3 + 7 * t ^ 2 + 8 * t -
        16) * joined 1 s t + 3 * (s + t + 4) * joined 3 s t) / (s * t * quad s t)
  | 2, s, t =>
    (s + t) / (s * t) - 2 * joined 1 s t - (s + t) / (s * t) * joined 3 s t + (t - s) / t ^ 2
  | 3, s, t =>
    (s + t) / (s * t) - 2 * joined 1 s t - (s + t) / (s * t) * joined 3 s t
  | 4, s, t =>
    (-(s ^ 2 - 3 * s * t + 2 * s - t ^ 2 - 6 * t - 8) / t - s * (s + 4) * phi s +
      (s ^ 2 + 3 * s + t ^ 2 + 3 * t - 4) * joined 0 s t +
      (s ^ 2 - 4 * s * t + t ^ 2 - 16) * joined 1 s t - 3 * (s + t + 4) * joined 3 s t -
      2 * (s ^ 2 + 4 * s + t ^ 2 + 4 * t) * joined 4 s t) / (s * t * (s + 4) * (t + 4))
  | 5, s, t =>
    (-(3 * s ^ 2 - 3 * s * t + 10 * s - 3 * t ^ 2 - 14 * t - 8) / t - t * (t + 4) * phi t +
      (s ^ 2 + 3 * s + t ^ 2 + 3 * t - 4) * joined 0 s t +
      (s ^ 2 - 4 * s * t + t ^ 2 - 16) * joined 1 s t - 3 * (s + t + 4) * joined 3 s t -
      2 * (s ^ 2 + 4 * s + t ^ 2 + 4 * t) * joined 5 s t) / (s * t * (s + 4) * (t + 4))
  | 6, s, t =>
    (-(2 * (s ^ 2 - 2 * s * t + s - t ^ 2 - 7 * t - 12)) / t - (s - t - 4) * (s + 4) * phi s +
      (s - t + 4) * (t + 4) * phi t - (s ^ 2 + 4 * s + t ^ 2 + 4 * t) * (phi s * phi t) +
      (s ^ 2 - 2 * s * t - 5 * s + t ^ 2 - 5 * t - 36) * joined 0 s t +
      (s ^ 2 - 6 * s * t - 8 * s + t ^ 2 - 8 * t - 48) * joined 1 s t -
      3 * (s + t + 4) * joined 3 s t - (s ^ 2 + 4 * s + t ^ 2 + 4 * t) * joined 4 s t -
      (s ^ 2 + 4 * s + t ^ 2 + 4 * t) * joined 5 s t) / (s * t * (s + 4) * (t + 4) * (s + t + 4)) -
      (s + t) / (s * t) * joined 6 s t

/-- **The poles at `t = s` cancel.** -/
theorem glide_eq (hs : 0 < s) (h : s < t) (n : Fin 7) :
    speed (mirror n) t s + speed n s t = glide n s t := by
  have ht := hs.trans h
  have hd := averages.left s t hs ht h.ne
  have he := averages.right s t hs ht h.ne
  have e : average (-1) 0 1 s t = average 0 (-1) 1 s t + (s - t) / t := by
    rw [hd, he, max_eq_right h.le]; ring
  have j (m : Fin 7) : joined m s t = entry m s t := (joined_eq hs ht h.ne m).symm
  have hq := (quad_pos hs ht).ne'
  have hq' : quad t s = quad s t := by unfold quad; ring
  have h₂ : s - t ≠ 0 := sub_ne_zero.mpr h.ne
  have h₃ : t - s ≠ 0 := sub_ne_zero.mpr h.ne'
  have h₄ : t - s = -(s - t) := by ring
  have e₁ := averages.swap 0 0 1 s t hs ht
  have e₂ := averages.swap 0 0 2 s t hs ht
  have e₃ := averages.swap (-1) 0 1 s t hs ht
  have e₄ := averages.swap 0 (-1) 1 s t hs ht
  have e₅ := averages.swap 1 0 1 s t hs ht
  have e₆ := averages.swap 0 1 1 s t hs ht
  have e₇ := averages.swap 1 1 1 s t hs ht
  have p₁ : s + 4 ≠ 0 := by positivity
  have p₂ : t + 4 ≠ 0 := by positivity
  have p₃ : s + t + 4 ≠ 0 := by positivity
  have p₄ : t + s + 4 ≠ 0 := by positivity
  have p₅ : t + s + 4 = s + t + 4 := by ring
  fin_cases n
  · change speed 0 t s + speed 0 s t = glide 0 s t
    simp only [glide, j]
    simp only [entry, label, Matrix.cons_val]
    rw [speedOne hs ht, speedOne ht hs, e₁, e₂, e₃, e₄, e, h₄]
    field_simp; ring
  · change speed 1 t s + speed 1 s t = glide 1 s t
    simp only [glide, j]
    simp only [entry, label, Matrix.cons_val]
    rw [speedTwo hs ht, speedTwo ht hs, e₁, e₂, e₃, e₄, e, hq', h₄]
    field_simp
    ring
  · change speed 3 t s + speed 2 s t = glide 2 s t
    simp only [glide, j]
    simp only [entry, label, Matrix.cons_val]
    rw [speedLeft hs ht, speedRight ht hs, e₁, e₂, e₃, e₄, e, h₄]
    field_simp; ring
  · change speed 2 t s + speed 3 s t = glide 3 s t
    simp only [glide, j]
    simp only [entry, label, Matrix.cons_val]
    rw [speedRight hs ht, speedLeft ht hs, e₁, e₂, e₃, e₄, e, h₄]
    field_simp; ring
  · change speed 5 t s + speed 4 s t = glide 4 s t
    simp only [glide, j]
    simp only [entry, label, Matrix.cons_val]
    rw [speedFirst hs ht, speedSecond ht hs, e₁, e₂, e₃, e₄, e₆, e, h₄]
    field_simp; ring
  · change speed 4 t s + speed 5 s t = glide 5 s t
    simp only [glide, j]
    simp only [entry, label, Matrix.cons_val]
    rw [speedSecond hs ht, speedFirst ht hs, e₁, e₂, e₃, e₄, e₅, e, h₄]
    field_simp; ring
  · change speed 6 t s + speed 6 s t = glide 6 s t
    simp only [glide, j]
    simp only [entry, label, Matrix.cons_val]
    rw [speedKite hs ht, speedKite ht hs, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e, p₅, h₄]
    field_simp; ring

/-! ### The averages of `1/C`, `1/C²` and `B/C` -/

theorem flat_one : Flat (joined 0) := .joined fun _ h => Edge.close h (.inl rfl)
theorem flat_two : Flat (joined 1) := .joined fun _ h => Edge.close h (.inr (.inl rfl))
theorem flat_right : Flat (joined 3) := .joined fun _ h => Edge.close h (.inr (.inr rfl))

/-- **The derivative of the integral of the average of `1/C` over `t - s`.** Let `F s` be the finite
part of this integral for `t > s`, and `G` the same for the average of `1/C²` at `s₀`. Then
`F' = 2 G / s₀ - log s₀ / s₀² + a / s₀`, where `a` is the average of `1/C` at `t = s₀`. -/
theorem first_deriv (hs₀ : 0 < s₀) {F : ℝ → ℝ} {G : ℝ}
    (hF : ∀ᶠ s in 𝓝 s₀, Inner.Part (fun d => average 0 0 1 s (s + d) / d)
      (fun d => average 0 0 1 s s * log d) 0 (F s))
    (hG : Inner.Part (fun d => average 0 0 2 s₀ (s₀ + d) / d)
      (fun d => second s₀ s₀ * log d) 0 G) :
    HasDerivAt F (2 / s₀ * G - log s₀ / s₀ ^ 2 + average 0 0 1 s₀ s₀ / s₀) s₀ :=
  integral_deriv hs₀ (Edge.close hs₀ (.inl rfl)) (Edge.close hs₀ (.inr (.inl rfl)))
    (Edge.close hs₀ (.inr (.inr rfl))) hF hG

/-- The finite parts in `first_deriv` exist. -/
theorem first_exists (hs₀ : 0 < s₀) : ∃ I, Inner.Part (fun d => average 0 0 1 s₀ (s₀ + d) / d)
    (fun d => average 0 0 1 s₀ s₀ * log d) 0 I :=
  (integral_exists hs₀ (Edge.close hs₀ (.inl rfl)) (Edge.close hs₀ (.inr (.inl rfl)))
    (Edge.close hs₀ (.inr (.inr rfl)))).self_of_nhds

end Forms
end
end QED.ChainPilot.Twin.Space
end
