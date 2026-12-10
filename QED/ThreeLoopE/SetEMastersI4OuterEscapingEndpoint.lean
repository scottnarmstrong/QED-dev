/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalEndpoint
import QED.ThreeLoopE.SetEMastersI4OuterWordConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Set (e), master I₄: limits when the other roots escape

The endpoint roots retain their unit positions. A root whose
normalized coordinate goes to infinity in absolute value contributes
a zero limiting kernel. At the midpoint the two word limits can
be combined by the finite Chen transport sum.
-/

@[expose] public section

open Set Real Filter Topology

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- The limiting reciprocal kernel supported on the two endpoint roots. -/
noncomputable def i4OuterTwoRootKernel (a b e : α) (t : ℝ) : ℝ :=
  if e = a then t⁻¹ else if e = b then (t - 1)⁻¹ else 0

/-- The endpoint transport value with the kernels supported on the endpoints. -/
noncomputable def i4OuterTwoRootEndpoint (a b : α) (w : List α) : ℝ :=
  i4OuterWordTransport (i4OuterWord (i4OuterTwoRootKernel a b) a)
    (fun u x => i4OuterWord (i4OuterTwoRootKernel b a) b u (1 - x)) [] w (1 / 2)

private theorem abs_sub_lower_bound (t r : ℝ) : |r| - |t| ≤ |t - r| := by
  have h := abs_add_le t (r - t)
  rw [add_sub_cancel, abs_sub_comm r t] at h
  linarith

private theorem i4_reciprocal_kernel_tendsto_two_root {l : Filter ℝ}
    {r : ℝ → α → ℝ} {a b e : α} (hab : a ≠ b)
    (hinj : ∀ᶠ u in l, Function.Injective (r u))
    (hEscape : e ≠ a → e ≠ b →
      Tendsto (fun u => |i4ReciprocalCoordinate (r u) a b e|) l atTop)
    (t : ℝ) :
    Tendsto (fun u => i4ReciprocalKernel (r u) a b e t) l
      (𝓝 (i4OuterTwoRootKernel a b e t)) := by
  by_cases ha : e = a
  · subst e
    simpa only [i4_reciprocal_kernel_at_start, i4OuterTwoRootKernel, ite_true]
      using (tendsto_const_nhds : Tendsto (fun _ : ℝ => t⁻¹) l (𝓝 t⁻¹))
  by_cases hb : e = b
  · subst e
    have H : (fun u => i4ReciprocalKernel (r u) a b b t) =ᶠ[l] fun _ => (t - 1)⁻¹ :=
      hinj.mono fun u hu => by
        simp only [i4ReciprocalKernel, i4_reciprocal_coordinate_at_end hu hab]
    simpa only [i4OuterTwoRootKernel, ite_eq_right hab.symm, ite_true]
      using (tendsto_const_nhds.congr' H.symm)
  simp only [i4OuterTwoRootKernel, ite_eq_right ha, ite_eq_right hb]
  have h : Tendsto (fun u => |t - i4ReciprocalCoordinate (r u) a b e|) l atTop := by
    refine tendsto_atTop_mono (fun u => abs_sub_lower_bound _ _) ?_
    exact tendsto_atTop_add_const_right l (-|t|) (hEscape ha hb)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine (tendsto_inv_atTop_zero.comp h).congr fun u => ?_
  exact (abs_inv _).symm

theorem i4_reciprocal_word_tendsto_two_root {l : Filter ℝ} [l.IsCountablyGenerated]
    {r : ℝ → α → ℝ} {a b : α} (hab : a ≠ b)
    (hinj : ∀ᶠ u in l, Function.Injective (r u))
    (hFar : ∀ᶠ u in l, ∀ e ≠ a, e ≠ b → (2 : ℝ) ≤ |i4ReciprocalCoordinate (r u) a b e|)
    (hEscape : ∀ e ≠ a, e ≠ b →
      Tendsto (fun u => |i4ReciprocalCoordinate (r u) a b e|) l atTop)
    (w : List α) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fun u => i4ReciprocalWord (r u) a b w t) l
      (𝓝 (i4OuterWord (i4OuterTwoRootKernel a b) a w t)) := by
  let U := {u | Function.Injective (r u) ∧
    ∀ e ≠ a, e ≠ b → (2 : ℝ) ≤ |i4ReciprocalCoordinate (r u) a b e|}
  have hU : U ∈ l := hinj.and hFar
  have hAvoid (u : ℝ) (hu : u ∈ U) (e : α) :
      i4ReciprocalCoordinate (r u) a b e ∉ Ioo 0 1 := by
    by_cases ha : e = a
    · subst e
      simp [i4ReciprocalCoordinate]
    by_cases hb : e = b
    · subst e
      simp [i4_reciprocal_coordinate_at_end hu.1 hab]
    intro hx
    have h := hu.2 e ha hb
    rw [abs_of_pos hx.1] at h
    linarith [hx.2]
  apply i4_outer_word_tendsto_family hU (fun u _ => i4_reciprocal_kernel_at_start (r u) a b)
    (fun u hu => i4_reciprocal_kernel_continuous (hAvoid u hu)) _ _ w ht
  · intro e he q hq
    refine ⟨max 1 (1 - q)⁻¹, le_trans zero_le_one (le_max_left _ _), ?_⟩
    intro u hu x hx
    by_cases hb : e = b
    · subst e
      rw [i4ReciprocalKernel, i4_reciprocal_coordinate_at_end hu.1 hab, abs_inv,
        abs_of_neg (sub_lt_zero.mpr (hx.2.trans_lt hq)), neg_sub]
      exact (inv_anti₀ (sub_pos.mpr hq) (sub_le_sub_left hx.2 _)).trans (le_max_right _ _)
    · have h := abs_sub_lower_bound x (i4ReciprocalCoordinate (r u) a b e)
      rw [abs_of_pos hx.1] at h
      have h₁ : 1 ≤ |x - i4ReciprocalCoordinate (r u) a b e| := by
        linarith [hu.2 e he hb, hx.2, hq]
      rw [i4ReciprocalKernel, abs_inv]
      exact
        (by simpa only [inv_one] using inv_anti₀ zero_lt_one h₁ :
        |x - i4ReciprocalCoordinate (r u) a b e|⁻¹ ≤ 1).trans (le_max_left 1 (1 - q)⁻¹)
  · intro e x _
    exact i4_reciprocal_kernel_tendsto_two_root hab hinj (hEscape e) x

omit [DecidableEq α] in
private theorem i4_outer_transport_tendsto_midpoint {l : Filter ℝ}
    {F G : ℝ → List α → ℝ → ℝ} {F₀ G₀ : List α → ℝ → ℝ}
    (hF : ∀ w, Tendsto (fun u => F u w (1 / 2)) l (𝓝 (F₀ w (1 / 2))))
    (hG : ∀ w, Tendsto (fun u => G u w (1 / 2)) l (𝓝 (G₀ w (1 / 2))))
    (v w : List α) :
    Tendsto (fun u => i4OuterWordTransport (F u) (G u) v w (1 / 2)) l
      (𝓝 (i4OuterWordTransport F₀ G₀ v w (1 / 2))) := by
  induction w generalizing v with
  | nil => exact (hG v).mul (hF [])
  | cons e w ih =>
    exact ((hG v).mul (hF (e :: w))).sub (ih (e :: v))

theorem i4_reciprocal_endpoint_tendsto_two_root {l : Filter ℝ} [l.IsCountablyGenerated]
    {r : ℝ → α → ℝ} {a b : α} (hab : a ≠ b)
    (hinj : ∀ᶠ u in l, Function.Injective (r u))
    (hFar : ∀ᶠ u in l, ∀ e ≠ a, e ≠ b → (3 : ℝ) ≤ |i4ReciprocalCoordinate (r u) a b e|)
    (hEscape : ∀ e ≠ a, e ≠ b →
      Tendsto (fun u => |i4ReciprocalCoordinate (r u) a b e|) l atTop)
    (w : List α) :
    Tendsto (fun u => i4ReciprocalEndpointWord (r u) a b w) l
      (𝓝 (i4OuterTwoRootEndpoint a b w)) := by
  have hmid : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hFar₁ := hFar.mono fun u hu e ha hb => le_trans (by norm_num : (2 : ℝ) ≤ 3) (hu e ha hb)
  have hCon (u : ℝ) (hu : Function.Injective (r u)) (e : α) :
      |i4ReciprocalCoordinate (r u) a b e| - 1 ≤ |i4ReciprocalCoordinate (r u) b a e| := by
    rw [i4_reciprocal_coordinate_reverse hu hab]
    simpa only [abs_one] using
      abs_sub_lower_bound 1 (i4ReciprocalCoordinate (r u) a b e)
  have hFar₂ : ∀ᶠ u in l, ∀ e ≠ b, e ≠ a →
      (2 : ℝ) ≤ |i4ReciprocalCoordinate (r u) b a e| := by
    filter_upwards [hinj, hFar] with u hu hf e hb ha
    linarith [hCon u hu e, hf e ha hb]
  have hEscape₂ (e : α) (hb : e ≠ b) (ha : e ≠ a) :
      Tendsto (fun u => |i4ReciprocalCoordinate (r u) b a e|) l atTop :=
    tendsto_atTop_mono' l (hinj.mono fun u hu => hCon u hu e)
      (tendsto_atTop_add_const_right l (-1) (hEscape e ha hb))
  simpa only [i4ReciprocalEndpointWord, i4OuterTwoRootEndpoint] using
    i4_outer_transport_tendsto_midpoint
      (fun v => i4_reciprocal_word_tendsto_two_root hab hinj hFar₁ hEscape v hmid)
      (fun v => show Tendsto (fun u => i4ReciprocalWord (r u) b a v (1 - 1 / 2)) l
          (𝓝 (i4OuterWord (i4OuterTwoRootKernel b a) b v (1 - 1 / 2))) by
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        exact i4_reciprocal_word_tendsto_two_root hab.symm hinj hFar₂ hEscape₂ v hmid)
      [] w

end QED.ThreeLoopE

end
