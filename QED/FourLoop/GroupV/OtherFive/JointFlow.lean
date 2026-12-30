/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointDirectional
public import QED.FourLoop.GroupV.OtherFive.JointScalar
public import QED.FourLoop.GroupV.OtherFive.JointInfinity

/-!
# Proving the scalar estimate directly along the path

This proof does not use an inserted system, or any system of
differential equations. Each segment can come with a different proof
of the directional bound. Each jump is charged exactly once.
-/

open Finset Filter Topology

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

variable {n : ℕ} {G : ℝ → Fin n → ℝ}

/-- The data of one segment, allowing an improper integral at either end. -/
structure Segment (G : ℝ → Fin n → ℝ) (a b : ℝ) (ε : ℚ) where
  W : Window
  w : ℝ → Fin n → ℝ
  left : Tendsto (pairing w G) W.l (𝓝 a)
  right : Tendsto (pairing w G) W.r (𝓝 b)
  B : ℝ → ℝ
  c : ℝ
  d : ℝ
  first : Tendsto B W.l (𝓝 c)
  last : Tendsto B W.r (𝓝 d)
  test : ∀ x ∈ W.I, ∃ v u, HasDerivAt (pairing w G) v x ∧ HasDerivAt B u x ∧ |v| ≤ u
  cost : d - c ≤ ε

/-- The pointwise tests pay for the variation, even on the infinite leg. -/
theorem Segment.bound {a b : ℝ} {ε : ℚ} (S : Segment G a b ε) : |a - b| ≤ ε :=
  S.W.variation S.left S.right S.first S.last S.test S.cost

/-- For the segment test it suffices to check a single linear combination of
the derivatives, in the same normalization as the undifferentiated functions. -/
theorem test_of_action {w : ℝ → Fin n → ℝ} {B : ℝ → ℝ} {x : ℝ}
    {w' b A : Fin n → ℝ} {δ D : ℝ}
    (hw : ∀ i, HasDerivAt (fun t => w t i) (w' i) x)
    (hg : ∀ i, DifferentiableAt ℝ (fun t => G t i) x)
    (ha : Action G x (w x) b δ)
    (hA : ∀ i, w' i + b i ≠ 0 → |G x i| ≤ A i)
    (hB : HasDerivAt B D x) (hD : δ + ∑ i, |w' i + b i| * A i ≤ D) :
    ∃ v u, HasDerivAt (pairing w G) v x ∧ HasDerivAt B u x ∧ |v| ≤ u := by
  obtain ⟨v, hv, h⟩ := pairing_bound hw hg ha hA hD
  exact ⟨v, D, hv, hB, h⟩

/-- A finite sequence of segments with independent upper bounds on all jumps.
The last jump may be zero by taking `L N` equal to the right limit. -/
structure Flow (G : ℝ → Fin n → ℝ) where
  N : ℕ
  L : ℕ → ℝ
  R : ℕ → ℝ
  ε : ℕ → ℚ
  μ : ℕ → ℚ
  segment : ∀ i < N, Segment G (L i) (R i) (ε i)
  jump : ∀ i < N, |R i - L (i + 1)| ≤ μ i

namespace Flow

/-- Total error spent between the two ends, in units of the target. -/
def cost (F : Flow G) : ℚ := ∑ i ∈ range F.N, (F.ε i + F.μ i)

/-- Add up the losses from all the segments and the intervening joints. -/
theorem bound (F : Flow G) : |F.L 0 - F.L F.N| ≤ F.cost := by
  have aux (k : ℕ) (hk : k ≤ F.N) :
      |F.L 0 - F.L k| ≤ ((∑ i ∈ range k, (F.ε i + F.μ i) : ℚ) : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Rat.cast_add, Rat.cast_add]
      refine (abs_sub_le _ (F.L k) _).trans (add_le_add (ih (by omega)) ?_)
      exact (abs_sub_le _ (F.R k) _).trans (add_le_add (F.segment k hk).bound (F.jump k hk))
  exact aux _ le_rfl

/-- If all that is known about the last constants is an interval for each,
their combined uncertainty is weighted after collecting equal constants. -/
theorem last_error (F : Flow G) {w u r : Fin n → ℚ} {v : Fin n → ℝ}
    (last : F.L F.N = ∑ i, (w i : ℝ) * v i)
    (ends : ∀ i, w i ≠ 0 → |v i - u i| ≤ r i) :
    |F.L F.N - ((∑ i, w i * u i : ℚ) : ℝ)| ≤ ((∑ i, |w i| * r i : ℚ) : ℝ) := by
  rw [last]
  exact weighted_error ends

/-- A direct numerical proof of the single scalar fed to the diagram reduction. -/
theorem scalar {G : ℝ → Fin 857 → ℝ} (F : Flow G) {c : ℕ → ℕ → ℚ}
    {v ε η u ρ : ℚ} (start : |total G c - F.L 0| ≤ η)
    (finish : |F.L F.N - u| ≤ ρ)
    (err : η + F.cost + ρ + |u - 196608 * v| ≤ 196608 * ε) :
    ScalarBound G c v ε := by
  refine le_trans ?_ (Rat.cast_le (K := ℝ) |>.mpr err)
  rw [Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_abs, Rat.cast_sub, Rat.cast_mul]
  refine (abs_sub_le _ (u : ℝ) _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub_le _ (F.L F.N) _).trans (add_le_add ?_ finish)
  exact (abs_sub_le _ (F.L 0) _).trans (add_le_add start F.bound)

end Flow

end QED.FourLoop.GroupV.OtherFive
