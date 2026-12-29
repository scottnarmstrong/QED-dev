/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointLimits

/-!
# Joining open segments without intermediate values

Each jump test may quantify over any pair of one-sided limits. The
proof supplies the limits from the derivative bounds. The final
segment has no subsequent jump.
-/

open Finset Filter Topology

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- A nonempty sequence of legs. The last segment is indexed by `N`.
Intermediate limits are not inputs. -/
structure OpenPath {n : ℕ} (G : ℝ → Fin n → ℝ) where
  N : ℕ
  ε : ℕ → ℚ
  μ : ℕ → ℚ
  leg : ∀ i ≤ N, OpenSegment G (ε i)
  jump : ∀ i, (hi : i < N) → ∀ a b,
    Tendsto (pairing (leg i hi.le).w G) (leg i hi.le).W.r (𝓝 a) →
    Tendsto (pairing (leg (i + 1) hi).w G) (leg (i + 1) hi).W.l (𝓝 b) →
    |a - b| ≤ μ i

namespace OpenPath

variable {n : ℕ} {G : ℝ → Fin n → ℝ} (P : OpenPath G)

/-- Fill in exactly the limits whose existence follows from the estimates. -/
noncomputable def flow : Flow G where
  N := P.N + 1
  L i := if h : i ≤ P.N then (P.leg i h).start else (P.leg P.N le_rfl).finish
  R i := if h : i ≤ P.N then (P.leg i h).finish else 0
  ε := P.ε
  μ i := if i < P.N then P.μ i else 0
  segment i hi := by
    rw [dite_eq_left (Nat.lt_succ_iff.1 hi), dite_eq_left (Nat.lt_succ_iff.1 hi)]
    exact (P.leg i (Nat.lt_succ_iff.1 hi)).close
  jump i hi := by
    rw [dite_eq_left (Nat.lt_succ_iff.1 hi)]
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
    · rw [dite_eq_left (Nat.succ_le_iff.2 h), ite_eq_left h]
      exact P.jump i h _ _ (P.leg i h.le).close.right (P.leg (i + 1) h).close.left
    · rw [dite_eq_right (Nat.not_succ_le_self _), ite_eq_right (lt_irrefl _), sub_self, abs_zero,
        Rat.cast_zero]

/-- The first value of the flow is the left limit of the first segment. -/
theorem first : P.flow.L 0 = (P.leg 0 (Nat.zero_le _)).start := by
  simp only [flow, dite_eq_left (Nat.zero_le _)]

/-- The far value is the actual last limit. -/
theorem last : P.flow.L P.flow.N = (P.leg P.N le_rfl).finish := by
  simp only [flow, dite_eq_right (Nat.not_succ_le_self _)]

/-- The last allowance is used once, with no extra value to match. -/
theorem cost : P.flow.cost = ∑ i ∈ range P.N, (P.ε i + P.μ i) + P.ε P.N := by
  simp only [Flow.cost, flow, sum_range_succ, ite_eq_right (lt_irrefl _), add_zero]
  exact congrArg (· + P.ε P.N) (sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)])

end OpenPath

end QED.FourLoop.GroupV.OtherFive
