/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointDirect
public import QED.FourLoop.GroupV.OtherFive.JointRates

/-!
# Endpoint tests on a row of weights

The estimates on the functions have already been proved. It is
enough to check the decay of the row times the corresponding
powers, and the limits of the weights of the constant terms.
-/

open Filter Topology
open QED.FourLoop.Passage (SizesAtZero SizesAtInfinity)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

variable {n : ℕ} {G w : ℝ → Fin n → ℝ}

/-- Multiply a pointwise asymptotic estimate by a row and take the limit. -/
theorem pairing_tendsto {l : Filter ℝ} {v : Fin n → ℝ} {u : Fin n → ℚ}
    {r : Fin n → ℝ → ℝ}
    (h : ∀ i, ∃ C, ∀ᶠ t in l, |G t i - v i| ≤ C * r i t)
    (small : ∀ i, Tendsto (fun t => w t i * r i t) l (𝓝 0))
    (hw : ∀ i, v i ≠ 0 → Tendsto (fun t => w t i) l (𝓝 (u i : ℝ))) :
    Tendsto (pairing w G) l (𝓝 (∑ i, (u i : ℝ) * v i)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨C, hc⟩ := h i
  have h0 : Tendsto (fun t => w t i * (G t i - v i)) l (𝓝 0) := by
    have ht : Tendsto (fun t => |w t i * r i t| * |C|) l (𝓝 0) := by
      simpa only [abs_zero, zero_mul] using (small i).abs.mul_const |C|
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have he := ht.trans (le_abs_self (C * r i t))
    rw [abs_mul, mul_comm] at he
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have h1 : Tendsto (fun t => w t i * v i) l (𝓝 ((u i : ℝ) * v i)) := by
    by_cases hi : v i = 0
    · simpa only [hi, mul_zero] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
    exact (hw i hi).mul_const _
  have h2 := h0.add h1
  simp only [zero_add] at h2
  exact h2.congr fun _ => by ring

/-- At the shell the singular functions must have vanishing limiting weight. -/
theorem pairing_zero (Z : SizesAtZero G) {u : Fin n → ℚ}
    (off : ∀ i, Z.c i = false → u i = 0)
    (small : ∀ i, Tendsto (fun t => w t i * t ^ ((Z.p i : ℝ) / 16)) (𝓝[>] 0) (𝓝 0))
    (hw : ∀ i, Z.c i = true → Tendsto (fun t => w t i) (𝓝[>] 0) (𝓝 (u i : ℝ))) :
    Tendsto (pairing w G) (𝓝[>] 0) (𝓝 (∑ i, (u i : ℝ) * G 0 i)) := by
  let v (i : Fin n) := if Z.c i then G 0 i else 0
  have he : ∑ i, (u i : ℝ) * v i = ∑ i, (u i : ℝ) * G 0 i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hc : Z.c i with
    | true => simp [v, hc]
    | false => simp [v, hc, off i hc]
  rw [← he]
  exact pairing_tendsto (G := G) (r := fun i t => t ^ ((Z.p i : ℝ) / 16)) Z.val small
    fun i hi => hw i (by by_contra! h; simp [v, h] at hi)

/-- At infinity the nonconstant terms are tested with the signed powers of their rates. -/
theorem pairing_far (Z : SizesAtInfinity G) {u : Fin n → ℚ}
    (small : ∀ i, Tendsto (fun t => w t i * t ^ (-((Z.q i : ℝ) / 16))) atTop (𝓝 0))
    (hw : ∀ i, Z.known i ≠ some 0 → Tendsto (fun t => w t i) atTop (𝓝 (u i : ℝ))) :
    Tendsto (pairing w G) atTop (𝓝 (∑ i, (u i : ℝ) * Z.v i)) :=
  pairing_tendsto (r := fun i t => t ^ (-((Z.q i : ℝ) / 16))) Z.val small
    fun i hi => hw i fun he => hi (by rw [Z.eq i 0 he, Rat.cast_zero])

end QED.FourLoop.GroupV.OtherFive
