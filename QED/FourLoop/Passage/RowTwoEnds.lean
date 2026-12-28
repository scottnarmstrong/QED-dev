/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.Row
import Mathlib.Algebra.BigOperators.Field

/-!
# A row between two ends

`RowData.Passed.near` compares the limit of a row at infinity with a number at a target. Here the
row has no target: it has limits at both ends of the path, and the path may begin at `0`.

`abs_sub_le_of_ends`: the two limits differ at most by the sum `totalLegs` of the errors of the
legs and the joints.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Set Matrix

variable {ι : Type*} [Fintype ι] {e : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ} {G : ℝ → ι → ℝ}

/-- **All finite checks of a row without a target.** The first leg may begin at `0`; the last leg
begins at a positive number. -/
structure Checked (D : RowData ι) (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) : Prop where
  pos : 0 ≤ D.p 0
  last : 0 < D.p D.K
  mono : ∀ k < D.K, D.p k < D.p (k + 1)
  reg : ∀ k ≤ D.K, ∀ x ∈ D.leg k, ∀ i, e i x ≠ 0
  deriv : ∀ k ≤ D.K, ∀ x ∈ D.leg k, HasDerivAt (D.lam k) (D.lam' k x) x
  residual : ∀ k < D.K, ∀ x ∈ D.leg k, ∀ i, |(D.lam' k x + D.lam k x ᵥ* mat e m x) i| ≤ D.ε k i
  far : ∀ x ∈ D.leg D.K, ∀ i,
    |(D.lam' D.K x + D.lam D.K x ᵥ* mat e m x) i| ≤ D.ε D.K i / x ^ D.a i / x ^ 2
  joint : ∀ k < D.K, D.JointOk e m k

/-- The sum of the errors of the legs and the joints. -/
noncomputable def totalLegs (D : RowData ι) : ℝ := ∑ k ∈ Finset.range D.K,
  (D.ε k ⬝ᵥ D.B k * (D.p (k + 1) - D.p k) + D.δ (k + 1)) + D.ε D.K ⬝ᵥ D.B D.K / D.p D.K

theorem Checked.p_nonneg {D : RowData ι} (h : Checked D e m) : ∀ k ≤ D.K, 0 ≤ D.p k
  | 0, _ => h.pos
  | k + 1, hk => (h.p_nonneg k (by omega)).trans (h.mono k (by omega)).le

/-- **Two ends.** If the row, applied to the solution, tends to `a` at the first point and to `c` at
infinity, then `a` and `c` differ at most by the sum of the errors. -/
theorem abs_sub_le_of_ends {D : RowData ι} (h : Checked D e m) (hG : Solution e m G)
    (hB : D.Bounded G) {a c : ℝ} (h0 : Tendsto (fun x => D.lam 0 x ⬝ᵥ G x) (𝓝[>] D.p 0) (𝓝 a))
    (hc : Tendsto (fun x => D.lam D.K x ⬝ᵥ G x) atTop (𝓝 c)) : |a - c| ≤ totalLegs D := by
  have hd (k : ℕ) (hk : k ≤ D.K) (x : ℝ) (hx : x ∈ D.leg k) := hG.hasDerivAt_row
    ((h.p_nonneg k hk).trans_lt
      (by unfold RowData.leg at hx; split_ifs at hx; exacts [hx.1, hx]))
    (h.reg k hk x hx) (h.deriv k hk x hx)
  -- the limits from the right
  have key : ∀ k ≤ D.K, ∃ L, Tendsto (fun x => D.lam k x ⬝ᵥ G x) (𝓝[>] D.p k) (𝓝 L) ∧
      |a - L| ≤ ∑ k ∈ Finset.range k,
        (D.ε k ⬝ᵥ D.B k * (D.p (k + 1) - D.p k) + D.δ (k + 1)) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨a, h0, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨L, h1, h2⟩ := ih (by omega)
      obtain ⟨R, L', h3, h4, h5⟩ := h.joint k (by omega) G hG hB
      have hleg : D.leg k = Ioo (D.p k) (D.p (k + 1)) := ite_eq_left (by omega : k < D.K)
      have h6 := abs_sub_le_of_limits (h.mono k (by omega))
        (fun x hx => hd k (by omega) x (hleg ▸ hx))
        (fun x hx => abs_dot_le (h.residual k (by omega) x (hleg ▸ hx))
          fun i => (hB k (by omega) x (hleg ▸ hx) i).trans_eq (by
            rw [RowData.bound, ite_eq_left (by omega : k < D.K), mul_one])) h1 h3
      refine ⟨L', h4, ?_⟩
      rw [Finset.sum_range_succ]
      have e1 := abs_sub_le a L L'
      have e2 := abs_sub_le L R L'
      rw [abs_sub_comm] at h6
      linarith
  obtain ⟨L, h1, h2⟩ := key D.K le_rfl
  have hleg : D.leg D.K = Ioi (D.p D.K) := ite_eq_right (lt_irrefl _)
  have h3 := abs_sub_le_far (K := D.ε D.K ⬝ᵥ D.B D.K) h.last
    (fun x hx => hd D.K le_rfl x (hleg ▸ hx)) (fun x hx => ?_) h1 hc
  · have e1 := abs_sub_le a L c
    rw [totalLegs]
    linarith
  · refine (abs_dot_le (h.far x (hleg ▸ hx)) (hB D.K le_rfl x (hleg ▸ hx))).trans_eq ?_
    simp only [dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : x ^ D.a i ≠ 0 := zpow_ne_zero _ (h.last.trans hx).ne'
    rw [RowData.bound, ite_eq_right (lt_irrefl _)]
    field_simp

end QED.FourLoop.Passage
