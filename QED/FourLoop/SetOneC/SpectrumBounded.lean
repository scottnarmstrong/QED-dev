/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumSquare

/-!
# The residual flows are bounded uniformly in the Feynman parameters

The shift which completes the square solves a weighted least squares problem. Its size has a bound
which does not depend on the weights (`shift_bounded`), and hence so do the residuals
(`resid_bounded`).

If the bound failed, the normalized shifts would have a limit `d ≠ 0` along a sequence of weights.
For all lines with `a i · d ≠ 0` the residual would eventually have the sign opposite to
`a i · d`, which contradicts the normal equations tested with `d`.
-/

@[expose] public section

open Filter Topology
open QED.Integration.Feynman (simplexPoint)
open QED.Integration.ChengWu (openSimplex)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {L m : ℕ} {a : Fin (m + 1) → Fin L → ℤ} {c : Fin (m + 1) → ℝ}

/-- The normal equations tested with a vector. -/
theorem normal_test (ha : Spanning a) {x : Fin m → ℝ} (hx : x ∈ openSimplex m)
    (d : Fin L → ℝ) :
    ∑ i, simplexPoint x i * (resid a c x i * ∑ s, rows a i s * d s) = 0 := by
  have h1 : ∑ i, simplexPoint x i * (resid a c x i * ∑ s, rows a i s * d s) =
      ∑ s, (∑ i, simplexPoint x i * (resid a c x i * rows a i s)) * d s := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  exact Finset.sum_eq_zero fun s _ => by rw [resid_normal ha hx, zero_mul]

/-- **The shift is bounded uniformly on the open simplex.** -/
theorem shift_bounded (ha : Spanning a) (c : Fin (m + 1) → ℝ) :
    ∃ B : ℝ, ∀ x ∈ openSimplex m, ‖shift a c x‖ ≤ B := by
  by_contra! h
  choose x hx hB using fun n : ℕ => h (n + 1)
  have hu : ∀ n, 0 < ‖shift a c (x n)‖ := fun n =>
    lt_trans (by positivity) (hB n)
  let d : ℕ → Fin L → ℝ := fun n => ‖shift a c (x n)‖⁻¹ • shift a c (x n)
  have hd : ∀ n, d n ∈ Metric.sphere (0 : Fin L → ℝ) 1 := fun n => by
    simp only [d, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hu n).ne'
  obtain ⟨e, he, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin L → ℝ) 1).tendsto_subseq hd
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  let r : Fin (m + 1) → (Fin L → ℝ) → ℝ := fun i v => ∑ s, rows a i s * v s
  have hr : ∀ i, Continuous (r i) := fun i => by simp only [r]; fun_prop
  have hgrow : Tendsto (fun n => ‖shift a c (x (φ n))‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have h1 : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
    linarith [hB (φ n)]
  have hscale : ∀ i n, r i (shift a c (x n)) = ‖shift a c (x n)‖ * r i (d n) := by
    intro i n
    simp only [r, d, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := (hu n).ne'
    field_simp
  have hev : ∀ i, r i e ≠ 0 → ∀ᶠ n in atTop, resid a c (x (φ n)) i * r i e < 0 := by
    intro i hi
    have h1 : Tendsto (fun n => r i (d (φ n)) * r i e) atTop (𝓝 (r i e * r i e)) :=
      (((hr i).tendsto e).comp hlim).mul_const _
    have h2 := hgrow.atTop_mul_pos (mul_self_pos.mpr hi) h1
    filter_upwards [h2.eventually_gt_atTop (c i * r i e)] with n hn
    have h3 : resid a c (x (φ n)) i = c i - r i (shift a c (x (φ n))) := rfl
    rw [h3, hscale]
    nlinarith
  have hall : ∀ᶠ n in atTop, ∀ i, r i e ≠ 0 → resid a c (x (φ n)) i * r i e < 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : r i e = 0
    · exact Eventually.of_forall fun n h => absurd hi h
    · filter_upwards [hev i hi] with n hn _ using hn
  obtain ⟨n, hn⟩ := hall.exists
  have hzero := normal_test (c := c) ha (hx (φ n)) e
  obtain ⟨i, hi⟩ : ∃ i, r i e ≠ 0 := by
    by_contra! h0
    exact he0 (ha e h0)
  have hneg : ∑ i, simplexPoint (x (φ n)) i * (resid a c (x (φ n)) i * r i e) < 0 := by
    refine Finset.sum_neg' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · have hp := (point_pos (hx (φ n)) j).le
      by_cases hj : r j e = 0
      · simp [hj]
      · exact mul_nonpos_of_nonneg_of_nonpos hp (hn j hj).le
    · exact mul_neg_of_pos_of_neg (point_pos (hx (φ n)) i) (hn i hi)
  exact hneg.ne hzero

/-- **The residuals are bounded uniformly on the open simplex.** -/
theorem resid_bounded (ha : Spanning a) (c : Fin (m + 1) → ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ openSimplex m, ∀ i, |resid a c x i| ≤ B := by
  obtain ⟨B, hB⟩ := shift_bounded ha c
  refine ⟨1 + (∑ i, |c i| + ∑ i, (∑ s, |rows a i s|) * |B|), ?_, fun x hx i => ?_⟩
  · exact le_add_of_nonneg_right (by positivity)
  have h1 : |∑ s, rows a i s * shift a c x s| ≤ (∑ s, |rows a i s|) * |B| := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact ((norm_le_pi_norm (shift a c x) s).trans (hB x hx)).trans (le_abs_self B)
  have h2 : |c i| ≤ ∑ i, |c i| :=
    Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 : (∑ s, |rows a i s|) * |B| ≤ ∑ i, (∑ s, |rows a i s|) * |B| :=
    Finset.single_le_sum (f := fun i => (∑ s, |rows a i s|) * |B|)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have h4 : |resid a c x i| ≤ |c i| + |∑ s, rows a i s * shift a c x s| := by
    unfold resid
    exact abs_sub _ _
  linarith

end

end QED.FourLoop.DressedLoop.Spectrum

end
