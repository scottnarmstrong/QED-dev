/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetData
public import QED.FourLoop.Passage.PathRows

/-!
# The value of a set from two rows
-/

open Finset Filter Topology Matrix
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.SetThree.Num (toFour)

@[expose] public section

namespace QED.FourLoop.GroupV

/-- The weights of the first row at `t = 0` are the coefficients of the final
integrals up to `η`; the number at infinity is `N v` up to `ε∞`. -/
theorem isNumber_of_rows {S : SetData} {e : Fin S.n → ℝ → ℝ} {m : Fin S.n → Fin S.n → ℝ → ℝ}
    {bad : Finset ℝ} (hG : Solution e m S.G) (hc : Coeffs e m bad) {r r' : RowFunctions (n := S.n)}
    (a : RowFromZero e m bad S.G r) (b : RowToInfinity e m bad S.G r') {δ : ℚ}
    (hJ : JointAtOne r r' a.l S.G δ) {η β : Fin S.n → ℚ}
    (hw : ∀ i, |a.weight i - ∑ k ∈ S.I with S.loc k = i, S.C k| ≤ η i)
    (hβ : ∀ i, η i ≠ 0 → |S.G 0 i| ≤ β i) {ε : ℚ}
    (hε : ∑ i, η i * β i + a.ε + δ + b.ε + |b.u - S.N * S.v| ≤ ε) : S.IsNumber ε := by
  obtain ⟨L, h1, h2⟩ := a.ends hG hc
  obtain ⟨L', h3, h4⟩ := b.ends hG hc
  have h5 := hJ L L' h1 h3
  have h6 : S.total = ∑ i, ((∑ k ∈ S.I with S.loc k = i, S.C k : ℚ) : ℝ) * S.G 0 i := by
    rw [SetData.total, ← sum_fiberwise S.I S.loc]
    refine sum_congr rfl fun i _ => ?_
    rw [Rat.cast_sum, sum_mul]
    exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
  have h7 : |∑ i, (a.weight i : ℝ) * S.G 0 i - S.total| ≤ ((∑ i, η i * β i : ℚ) : ℝ) := by
    rw [h6, ← sum_sub_distrib, Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have h8 : |(a.weight i : ℝ) - ((∑ k ∈ S.I with S.loc k = i, S.C k : ℚ) : ℝ)| ≤ η i := by
      exact_mod_cast hw i
    rw [← sub_mul, abs_mul, Rat.cast_mul]
    by_cases h9 : η i = 0
    · rw [h9, Rat.cast_zero] at h8 ⊢
      rw [le_antisymm h8 (abs_nonneg _), zero_mul, zero_mul]
    · exact mul_le_mul h8 (hβ i h9) (abs_nonneg _) ((abs_nonneg _).trans h8)
  have h8 : ((∑ i, η i * β i : ℚ) : ℝ) + a.ε + δ + b.ε + |(b.u : ℝ) - S.N * S.v| ≤ ε := by
    exact_mod_cast hε
  rw [abs_sub_comm] at h7
  have e1 := abs_sub_le S.total (∑ i, (a.weight i : ℝ) * S.G 0 i) L
  have e2 := abs_sub_le S.total L L'
  have e3 := abs_sub_le S.total L' b.u
  have e4 := abs_sub_le S.total b.u (S.N * S.v)
  rw [SetData.IsNumber]
  linarith

/-- **The whole chain for any set.** `P` is the sum of the table of the traces, `Claim A` the
statement of the frame, that the set contributes `A`. -/
theorem exists_coefficient_near (S : SetData) {P : ℝ → ℂ} {Claim : ℝ → Prop}
    (frame : ∀ A : ℝ, Tendsto P toFour (𝓝 (A : ℂ)) → Claim A)
    (hq : Tendsto S.q toFour (𝓝 S.N)) (hN : 0 < S.N)
    (h1 : S.IsTarget P) (h2 : S.IsReduced) {ε : ℚ} (h6 : S.IsNumber ε) :
    ∃ A : ℝ, Claim A ∧ |A - S.v| ≤ ε / S.N := by
  obtain ⟨A, h3, h4⟩ := S.limit hq hN h1 h2 h6
  exact ⟨A, frame A h3, h4⟩

end QED.FourLoop.GroupV
