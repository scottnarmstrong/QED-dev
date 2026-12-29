/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Below

/-!
# The functions without numerators of the differential system for @@NAME@@

`functions` is the list of the @@NPLAIN@@ labels of the system that have no numerator. The functions of the
system with a product of two momenta in the numerator are not in the list. Each label comes with the
certificate of `Prob.mixOk`: the number of a base with all its photons, and a list of bases with
weights.

* `functions_ok`: **all these labels have no pole** at `d = 4` for `z < 1`;
* `functions_limit`: each has a limit for `d → 4`, which is a real analytic function of
  `t = 1 - z > 0`, and the derivatives converge to the derivative of the limit.
-/

@[expose] public section

open Filter Topology Set QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace @@NS@@

@@if manyfunctions@@
@@tableparts@@
/-- The labels of the functions without numerators, each with its certificate. -/
def functions : List (ℕ × ℕ × List (ℕ × ℕ)) :=
@@tablenames@@
@@else@@
/-- The labels of the functions without numerators, each with its certificate. -/
def functions : List (ℕ × ℕ × List (ℕ × ℕ)) := [
@@table@@]
@@fi@@

/-- The check of one entry of the list. -/
def functionOk (u : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  Nat.blt (u.1 / 16 ^ 14) 17 && prob.mixOk 14 baseTable u.1 u.2.1 u.2.2

/-- **The labels of the functions have no pole.** -/
theorem functions_ok : functions.all functionOk = true := by decide +kernel

/-- The list `functions` has @@NPLAIN@@ entries. -/
theorem length_functions : functions.length = @@NPLAIN@@ := by decide +kernel

/-- **The functions**: the limit of each label for `d → 4` exists locally uniformly in
`t = 1 - z > 0`, it is analytic in `t`, and the derivatives converge. -/
theorem functions_limit {u : ℕ × ℕ × List (ℕ × ℕ)} (hu : u ∈ functions) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    ∃ g : ℝ → ℂ, AnalyticOnNhd ℝ g (Ioi 0) ∧ ∀ t₀ : ℝ, 0 < t₀ →
      Tendsto (fun x : ℝ × ℝ => prob.packVal 14 x.1 (1 - x.2) u.1) (l ×ˢ 𝓝 t₀) (𝓝 (g t₀)) ∧
      Tendsto (fun x : ℝ × ℝ => deriv (fun t : ℝ => prob.packVal 14 x.1 (1 - t) u.1) x.2)
        (l ×ˢ 𝓝 t₀) (𝓝 (deriv g t₀)) := by
  have h := List.all_eq_true.1 functions_ok u hu
  rw [functionOk, Bool.and_eq_true, Nat.blt_eq] at h
  exact limit_mix h.1 h.2 hl hi

end @@NS@@

end
