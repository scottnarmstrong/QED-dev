/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The sum of the six graphs in terms of the listed averages
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
variable {s t : ℝ}

/-- The exponents which occur in the reduced coefficients. -/
def indices : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (0, 0, 2), (-1, 0, 1), (0, -1, 1),
    (1, 0, 1), (0, 1, 1), (1, 1, 1)]

theorem ladder_indices : ∀ r ∈ ladderCoefs, r.1 ∈ indices := by decide
theorem self_indices : ∀ r ∈ selfCoefs, r.1 ∈ indices := by decide
theorem corner_indices : ∀ r ∈ cornerCoefs, r.1 ∈ indices := by decide
theorem cross_indices : ∀ r ∈ crossCoefs, r.1 ∈ indices := by decide

theorem reduced_congr {L : List ((ℤ × ℤ × ℤ) × Ratio)} (hL : ∀ r ∈ L, r.1 ∈ indices)
    {V : ℤ → ℤ → ℤ → ℝ → ℝ → ℝ} {v : Fin 11 → ℝ}
    (hv : ∀ i j k : ℤ, (i, j, k) ∈ indices → V i j k s t = table v i j k) :
    reduced L V s t = reduced L (fun i j k _ _ => table v i j k) s t := by
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [hv _ _ _ (hL r hr)]

/-- The averages at `(s, t)`. -/
theorem table_here (h : Averages) (hs : 0 < s) (ht : 0 < t) (hn : s ≠ t) (i j k : ℤ)
    (hi : (i, j, k) ∈ indices) : average i j k s t =
      table ![1, phi s, phi t, phi s * phi t, average 0 0 1 s t, average 0 0 2 s t,
        (1 + (s - t) / max s t - tilted s t) / 2, (1 - (s - t) / max s t - tilted s t) / 2,
        average 1 0 1 s t, average 0 1 1 s t, average 1 1 1 s t] i j k := by
  simp only [indices, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    obtain ⟨rfl, rfl, rfl⟩ := hi <;>
    simp [table, h.one s t hs ht, h.first s t hs ht, h.second s t hs ht, h.both s t hs ht,
      h.left s t hs ht hn, h.right s t hs ht hn]

/-- The averages at `(t, s)`. -/
theorem table_there (h : Averages) (hs : 0 < s) (ht : 0 < t) (hn : s ≠ t) (i j k : ℤ)
    (hi : (i, j, k) ∈ indices) : average i j k t s =
      table ![1, phi t, phi s, phi s * phi t, average 0 0 1 s t, average 0 0 2 s t,
        (1 - (s - t) / max s t - tilted s t) / 2, (1 + (s - t) / max s t - tilted s t) / 2,
        average 0 1 1 s t, average 1 0 1 s t, average 1 1 1 s t] i j k := by
  rw [h.swap i j k s t hs ht]
  simp only [indices, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    obtain ⟨rfl, rfl, rfl⟩ := hi <;>
    simp [table, h.one s t hs ht, h.first s t hs ht, h.second s t hs ht, h.both s t hs ht,
      h.left s t hs ht hn, h.right s t hs ht hn]

/-- **All open graphs**: the averages of the six integrands give the open density. -/
theorem levels (h : Steps) (hs : 0 < s) (ht : 0 < t) (hn : s ≠ t) :
    2 * level crossTerms t s + 2 * (level cornerTerms s t + level cornerTerms t s) +
      (level ladderTerms s t + level ladderTerms t s) +
      2 * (level selfTerms s t + level selfTerms t s) = openDensity s t := by
  have hm : max s t ≠ 0 := (hs.trans_le (le_max_left _ _)).ne'
  rw [certified h.rotations h.certX ht hs hn.symm, certified h.rotations h.certC hs ht hn,
    certified h.rotations h.certC ht hs hn.symm, certified h.rotations h.certL hs ht hn,
    certified h.rotations h.certL ht hs hn.symm, certified h.rotations h.certS hs ht hn,
    certified h.rotations h.certS ht hs hn.symm,
    reduced_congr cross_indices (table_there h.averages hs ht hn),
    reduced_congr corner_indices (table_here h.averages hs ht hn),
    reduced_congr corner_indices (table_there h.averages hs ht hn),
    reduced_congr ladder_indices (table_here h.averages hs ht hn),
    reduced_congr ladder_indices (table_there h.averages hs ht hn),
    reduced_congr self_indices (table_here h.averages hs ht hn),
    reduced_congr self_indices (table_there h.averages hs ht hn)]
  exact h.combine s t (max s t) (phi s) (phi t) (tilted s t) (average 0 0 1 s t)
    (average 0 0 2 s t) (average 1 0 1 s t) (average 0 1 1 s t) (average 1 1 1 s t) hs ht hn hm
end
end QED.ChainPilot.Twin.Space
end
