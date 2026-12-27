/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceStart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The start values at `s = 4/3`: the functions at `t = s`

The seven functions `Edge.edge` at `s = 4/3` are limits of the sixteen functions for `t → s`. The
last one is the coefficient of `(t - s)²` in the average of `1/C`.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Start
noncomputable section

/-- The number of the function whose limit is the function with number `k` at `t = s`. -/
def rimIndex : Fin 6 → Fin 16 := ![0, 5, 6, 7, 8, 9]

theorem joined_tendsto (n : Fin 7) : Tendsto (fun d => Flow.entry n base (base + d)) (𝓝[>] 0)
    (𝓝 (Diag.joined n base base)) := by
  have h := (Edge.joined_unit base_pos n) 0 ⟨le_rfl, zero_le_one⟩
  have h' := h.tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))
  simp only [add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd : 0 < d := hd
  have h₀ := base_pos
  exact (Diag.joined_eq base_pos (by linarith) (by linarith : base < base + d).ne n).symm

/-- **The values at `t = s`.** -/
theorem rim_tendsto (k : Fin 6) : Tendsto (fun d => state (base + d) (rimIndex k)) (𝓝[>] 0)
    (𝓝 (Edge.edge (k.castLE (by norm_num)) base)) := by
  fin_cases k
  · exact tendsto_const_nhds
  · exact joined_tendsto 1
  · exact joined_tendsto 3
  · exact joined_tendsto 4
  · exact joined_tendsto 5
  · exact joined_tendsto 6

/-- The average of `1/C` at `t = s` by the averages of `1/C²` and `B/C`. -/
theorem rim_first : average 0 0 1 base base =
    9 / 2 - 28 / 3 * Edge.edge 1 base - 3 * Edge.edge 2 base := by
  have h := Edge.edge_zero base_pos
  have e : Diag.joined 0 base base = average 0 0 1 base base := rfl
  rw [e] at h
  change _ = 9 / 2 - 28 / 3 * Edge.twoAt base - 3 * Edge.rightAt base
  norm_num [base] at h ⊢
  linarith

/-- **The coefficient of `(t - s)²`** in the average of `1/C`. -/
theorem rim_second : Tendsto (fun d => (state (base + d) 4 - (9 / 2 - 28 / 3 * Edge.edge 1 base -
    3 * Edge.edge 2 base + Edge.tiltOne base * d +
      Edge.gamma base / (2 * base) * (d ^ 2 * log d))) / d ^ 2) (𝓝[>] 0)
    (𝓝 (Edge.edge 6 base)) := by
  have h := (Edge.second_limits base_pos).1
  rw [rim_first] at h
  exact h

end
end QED.ChainPilot.Twin.Space.Start
end
