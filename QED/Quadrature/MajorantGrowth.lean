/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth of a vector below a majorant

* `le_of_majorant`: if the derivative of a vector is bounded by `κ` times its weighted maximum norm
  plus `g`, and `κ W + g ≤ W'`, the norm stays below `W`.
* `le_of_order`: a solution of `D' = B D + r` for `0 < x ≤ b`, with a singular point of the first
  kind at `0`, that vanishes at `0` faster than the growth `κ` of the system, is bounded by the
  inhomogeneity alone.
-/

public section

open Filter Set
open scoped Topology

namespace QED.Quadrature

variable {n : ℕ} {w : Fin n → ℝ} {κ : ℝ}

/-- **The norm of a vector stays below a majorant.** -/
theorem le_of_majorant {y y' : ℝ → Fin n → ℝ} {W W' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ∀ i, 0 < w i)
    (hy : ∀ u ∈ Icc a b, ∀ i, HasDerivAt (fun u => y u i) (y' u i) u)
    (h : ∀ u ∈ Icc a b, ∀ M, 0 ≤ M → (∀ j, |y u j| ≤ w j * M) →
      ∀ i, |y' u i| ≤ w i * (κ * M + g u))
    (hW : ∀ u ∈ Icc a b, HasDerivAt W (W' u) u) (hW' : ∀ u ∈ Icc a b, κ * W u + g u ≤ W' u)
    (h0 : ∀ i, |y a i| ≤ w i * W a) (i : Fin n) : |y b i| ≤ w i * W b := by
  set z : ℝ → Fin n → ℝ := fun u j => (w j)⁻¹ * y u j with hz
  have hn (u : ℝ) (j : Fin n) : ‖z u j‖ = |y u j| / w j := by
    rw [hz, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (hw j)), inv_mul_eq_div]
  have hle (u : ℝ) (j : Fin n) : |y u j| ≤ w j * ‖z u‖ := by
    have h1 := norm_le_pi_norm (z u) j
    rwa [hn, div_le_iff₀ (hw j), mul_comm] at h1
  have hz' : ∀ u ∈ Icc a b, HasDerivAt z (fun j => (w j)⁻¹ * y' u j) u := fun u hu =>
    hasDerivAt_pi.2 fun j => (hy u hu j).const_mul (w j)⁻¹
  have hWa : 0 ≤ W a := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h0 i)) (hw i)
  have key (ε : ℝ) (hε : 0 < ε) : ‖z b‖ ≤ W b + ε * Real.exp ((κ + 1) * (b - a)) := by
    have hE (u : ℝ) : HasDerivAt (fun u => ε * Real.exp ((κ + 1) * (u - a)))
        ((κ + 1) * (ε * Real.exp ((κ + 1) * (u - a)))) u := by
      have := ((((hasDerivAt_id u).sub_const a).const_mul (κ + 1)).exp).const_mul ε
      exact this.congr_deriv (by simp; ring)
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := z)
      (f' := fun u j => (w j)⁻¹ * y' u j)
      (B := fun u => W u + ε * Real.exp ((κ + 1) * (u - a)))
      (B' := fun u => W' u + (κ + 1) * (ε * Real.exp ((κ + 1) * (u - a))))
      (fun u hu => (hz' u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hz' u (Ico_subset_Icc_self hu)).hasDerivWithinAt) ?_
      (fun u hu => ((hW u hu).add (hE u)).continuousAt.continuousWithinAt)
      (fun u hu => ((hW u (Ico_subset_Icc_self hu)).add (hE u)).hasDerivWithinAt)
      (fun u hu he => ?_) ⟨hab, le_rfl⟩
    · have h1 : 0 ≤ ε * Real.exp ((κ + 1) * (a - a)) := by positivity
      refine le_trans ((pi_norm_le_iff_of_nonneg hWa).2 fun j => ?_) (le_add_of_nonneg_right h1)
      rw [hn, div_le_iff₀ (hw j), mul_comm]
      exact h0 j
    · have hu' := Ico_subset_Icc_self hu
      have h1 := h u hu' ‖z u‖ (norm_nonneg _) (hle u)
      have h2 : 0 ≤ κ * ‖z u‖ + g u :=
        nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h1 i)) (hw i)
      have h3 : ‖fun j => (w j)⁻¹ * y' u j‖ ≤ κ * ‖z u‖ + g u :=
        (pi_norm_le_iff_of_nonneg h2).2 fun j => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (hw j)), inv_mul_le_iff₀ (hw j)]
          exact h1 j
      have h4 : 0 < ε * Real.exp ((κ + 1) * (u - a)) := by positivity
      have h5 := hW' u hu'
      refine h3.trans_lt ?_
      rw [he]
      linarith
  have h1 : ‖z b‖ ≤ W b := by
    refine ge_of_tendsto (f := fun ε : ℝ => W b + ε * Real.exp ((κ + 1) * (b - a)))
      (x := 𝓝[>] 0) ?_ (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
    have : ContinuousAt (fun ε : ℝ => W b + ε * Real.exp ((κ + 1) * (b - a))) 0 := by fun_prop
    have h2 := this.tendsto
    simp only [zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact (hle b i).trans (mul_le_mul_of_nonneg_left h1 (hw i).le)

/-- **A solution that vanishes at a singular point of the first kind** of an order `m'` larger than
the growth `κ` is bounded by the inhomogeneity. -/
theorem le_of_order {B : ℝ → Fin n → Fin n → ℝ} {D r : ℝ → Fin n → ℝ} {b m m' δ C : ℝ}
    (hw : ∀ i, 0 < w i)
    (hB : ∀ x ∈ Ioc (0 : ℝ) b, ∀ i, ∑ l, x * |B x i l| * w l ≤ κ * w i)
    (hD : ∀ x ∈ Ioc (0 : ℝ) b, ∀ i,
      HasDerivAt (fun x => D x i) (∑ l, B x i l * D x l + r x i) x)
    (hr : ∀ x ∈ Ioc (0 : ℝ) b, ∀ i, x * |r x i| ≤ w i * (δ * x ^ m)) (hm : κ < m)
    (h0 : ∀ x ∈ Ioc (0 : ℝ) b, ∀ i, |D x i| ≤ w i * (C * x ^ m')) (hm' : κ < m')
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) b) (i : Fin n) : |D x i| ≤ w i * (δ * x ^ m / (m - κ)) := by
  have hmk : 0 < m - κ := sub_pos.2 hm
  have hE (u : ℝ) (hu : u ≤ Real.log x) : Real.exp u ∈ Ioc (0 : ℝ) b :=
    ⟨Real.exp_pos u, (Real.exp_le_exp.2 hu).trans ((Real.exp_log hx.1).le.trans hx.2)⟩
  have hb0 : 0 < b := hx.1.trans_le hx.2
  have hδ : 0 ≤ δ := by
    have h1 := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ b * |r b i|).trans
      (hr b ⟨hb0, le_rfl⟩ i)) (hw i)
    exact nonneg_of_mul_nonneg_left h1 (Real.rpow_pos_of_pos hb0 m)
  -- the bound from a point `x₀` on
  have key (x₀ : ℝ) (h1 : x₀ ∈ Ioc 0 x) :
      |D x i| ≤ w i * (x ^ κ * (C * x₀ ^ (m' - κ)) + δ * x ^ m / (m - κ)) := by
    have hx₀ : x₀ ∈ Ioc (0 : ℝ) b := ⟨h1.1, h1.2.trans hx.2⟩
    have hW (u : ℝ) : HasDerivAt
        (fun u => Real.exp (κ * u) * (C * x₀ ^ (m' - κ)) + δ * Real.exp (m * u) / (m - κ))
        (κ * (Real.exp (κ * u) * (C * x₀ ^ (m' - κ))) + m * (δ * Real.exp (m * u) / (m - κ)))
        u := by
      have e1 := (((hasDerivAt_id u).const_mul κ).exp).mul_const (C * x₀ ^ (m' - κ))
      have e2 := ((((hasDerivAt_id u).const_mul m).exp).const_mul δ).div_const (m - κ)
      exact (e1.add e2).congr_deriv (by simp; ring)
    have h2 := le_of_majorant (κ := κ) (w := w) (y := fun u j => D (Real.exp u) j)
      (y' := fun u j => (∑ l, B (Real.exp u) j l * D (Real.exp u) l + r (Real.exp u) j) *
        Real.exp u) (g := fun u => δ * Real.exp (m * u))
      (Real.log_le_log h1.1 h1.2) hw
      (fun u hu j => (hD _ (hE u hu.2) j).comp u (Real.hasDerivAt_exp u))
      (fun u hu M hM hj j => by
        have hu' := hE u hu.2
        have e0 : Real.exp u ^ m = Real.exp (m * u) := by
          rw [← Real.exp_mul, mul_comm]
        have e1 := hr _ hu' j
        rw [e0] at e1
        rw [abs_mul, abs_of_pos (Real.exp_pos u)]
        calc _ ≤ (∑ l, |B (Real.exp u) j l * D (Real.exp u) l| + |r (Real.exp u) j|) *
              Real.exp u := by
              refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (Real.exp_pos u).le
              exact add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
          _ ≤ (∑ l, |B (Real.exp u) j l| * (w l * M) + |r (Real.exp u) j|) * Real.exp u := by
              refine mul_le_mul_of_nonneg_right (add_le_add (Finset.sum_le_sum fun l _ => ?_)
                le_rfl) (Real.exp_pos u).le
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hj l) (abs_nonneg _)
          _ = (∑ l, Real.exp u * |B (Real.exp u) j l| * w l) * M +
              Real.exp u * |r (Real.exp u) j| := by
              rw [add_mul, Finset.sum_mul, Finset.sum_mul]
              congr 1
              · exact Finset.sum_congr rfl fun _ _ => by ring
              · ring
          _ ≤ κ * w j * M + w j * (δ * Real.exp (m * u)) :=
              add_le_add (mul_le_mul_of_nonneg_right (hB _ hu' j) hM) e1
          _ = _ := by ring)
      (fun u _ => hW u) (fun u _ => le_of_eq (by field_simp; ring))
      (fun j => by
        rw [Real.exp_log h1.1]
        refine (h0 x₀ hx₀ j).trans (mul_le_mul_of_nonneg_left ?_ (hw j).le)
        have e1 : Real.exp (κ * Real.log x₀) * (C * x₀ ^ (m' - κ)) = C * x₀ ^ m' := by
          rw [mul_comm κ, ← Real.rpow_def_of_pos h1.1, mul_left_comm, ← Real.rpow_add h1.1]
          congr 2
          ring
        rw [e1]
        exact le_add_of_nonneg_right (by positivity)) i
    simp only [Real.exp_log hx.1] at h2
    rwa [mul_comm κ, ← Real.rpow_def_of_pos hx.1, mul_comm m, ← Real.rpow_def_of_pos hx.1] at h2
  have h1 : Tendsto (fun x₀ : ℝ => w i * (x ^ κ * (C * x₀ ^ (m' - κ)) + δ * x ^ m / (m - κ)))
      (𝓝[>] 0) (𝓝 (w i * (x ^ κ * (C * 0 ^ (m' - κ)) + δ * x ^ m / (m - κ)))) := by
    have e1 := (Real.continuousAt_rpow_const 0 (m' - κ) (Or.inr (sub_pos.2 hm').le)).tendsto
    exact (((((e1.mono_left nhdsWithin_le_nhds).const_mul C).const_mul _).add_const _).const_mul _)
  rw [Real.zero_rpow (sub_pos.2 hm').ne', mul_zero, mul_zero, zero_add] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioc_mem_nhdsGT hx.1] with x₀ h2 using key x₀ h2

end QED.Quadrature
end
