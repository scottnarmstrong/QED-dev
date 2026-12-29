/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointFlow
public import QED.FourLoop.GroupV.OtherFive.JointMatching

/-!
# The shell weights in the direct transport proof

The limit at the first endpoint is a linear functional of the
857 functions at zero. The weight changes only require bounds
for the functions whose coefficients change.
-/

open Finset

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- Exact coefficients, including zeros outside the 283 shell slots. -/
def weight (c : ℕ → ℕ → ℚ) (i : Fin 857) : ℚ :=
  ∑ k ∈ range 283 with shellSlot k = i, c k 0

/-- The same readout in the 857 coordinates of the path. -/
theorem total_eq (G : ℝ → Fin 857 → ℝ) (c : ℕ → ℕ → ℚ) :
    total G c = ∑ i, (weight c i : ℝ) * G 0 i := by
  rw [total, ← sum_fiberwise (range 283) shellSlot]
  refine sum_congr rfl fun i _ => ?_
  rw [weight, Rat.cast_sum, sum_mul]
  exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]

/-- The cost of the initial rounding, before the first segment. -/
theorem Flow.first_error {G : ℝ → Fin 857 → ℝ} (F : Flow G) {c : ℕ → ℕ → ℚ}
    {w η β : Fin 857 → ℚ}
    (first : F.L 0 = ∑ i, (w i : ℝ) * G 0 i)
    (hw : ∀ i, |w i - weight c i| ≤ η i)
    (hβ : ∀ i, η i ≠ 0 → |G 0 i| ≤ β i) :
    |total G c - F.L 0| ≤ ((∑ i, η i * β i : ℚ) : ℝ) := by
  rw [first, total_eq, abs_sub_comm, ← sum_sub_distrib, Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hi : |(w i : ℝ) - (weight c i : ℝ)| ≤ η i := by exact_mod_cast hw i
  rw [← sub_mul, abs_mul, Rat.cast_mul]
  by_cases h : η i = 0
  · rw [h, Rat.cast_zero] at hi ⊢
    rw [le_antisymm hi (abs_nonneg _), zero_mul, zero_mul]
  exact mul_le_mul hi (hβ i h) (abs_nonneg _) ((abs_nonneg _).trans hi)

/-- A single list of legs with both weighted ends and a rational check of all costs. -/
structure Direct (G : ℝ → Fin 857 → ℝ) (c : ℕ → ℕ → ℚ) (v ε : ℚ) where
  path : Flow G
  start : Fin 857 → ℚ
  η : Fin 857 → ℚ
  β : Fin 857 → ℚ
  first : path.L 0 = ∑ i, (start i : ℝ) * G 0 i
  weights : ∀ i, |start i - weight c i| ≤ η i
  bound : ∀ i, η i ≠ 0 → |G 0 i| ≤ β i
  finish : Fin 857 → ℚ
  value : Fin 857 → ℝ
  centre : Fin 857 → ℚ
  radius : Fin 857 → ℚ
  last : path.L path.N = ∑ i, (finish i : ℝ) * value i
  ends : ∀ i, finish i ≠ 0 → |value i - centre i| ≤ radius i
  error : ∑ i, η i * β i + path.cost + ∑ i, |finish i| * radius i +
    |∑ i, finish i * centre i - 196608 * v| ≤ 196608 * ε

/-- No equation of the full system was required. -/
theorem Direct.scalar {G : ℝ → Fin 857 → ℝ} {c : ℕ → ℕ → ℚ} {v ε : ℚ} (H : Direct G c v ε) :
    ScalarBound G c v ε :=
  H.path.scalar (H.path.first_error H.first H.weights H.bound)
    (H.path.last_error H.last H.ends) H.error

end QED.FourLoop.GroupV.OtherFive
