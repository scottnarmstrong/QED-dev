/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.System
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Extending a restricted row by zero on the remaining functions -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Finset QED.FourLoop.Passage

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Place each component at its selected index and use zero outside the selected indices. -/
noncomputable def extendZero (f : ι ↪ κ) (w : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, if f i = j then w i else 0

omit [Fintype κ] in
/-- Zero extension preserves each selected component. -/
theorem extendZero_on (f : ι ↪ κ) (w : ι → ℝ) (i : ι) : extendZero f w (f i) = w i := by
  unfold extendZero
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right (fun h => hji (f.injective h))
  · simp

omit [Fintype κ] in
/-- Zero extension has zero value at every excluded index. -/
theorem extendZero_off (f : ι ↪ κ) (w : ι → ℝ) {j : κ} (hj : j ∉ Set.range f) :
    extendZero f w j = 0 := by
  unfold extendZero
  exact sum_eq_zero fun i _ => ite_eq_right fun h => hj ⟨i, h⟩

/-- The extended scalar pairing agrees with the scalar pairing on the selected indices. -/
theorem extendZero_pairing (f : ι ↪ κ) (w : ι → ℝ) (G : κ → ℝ) :
    ∑ j, extendZero f w j * G j = ∑ i, w i * G (f i) := by
  simp only [extendZero, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (f i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- A closed selection of the differential equations holds for the restricted solution. -/
theorem restrict_solution (f : ι ↪ κ) {e : κ → ℝ → ℝ} {m : κ → κ → ℝ → ℝ}
    {G : ℝ → κ → ℝ} (h : Solution e m G)
    (hc : ∀ i j, j ∉ Set.range f → ∀ x, m (f i) j x = 0) :
    Solution (fun i => e (f i)) (fun i j => m (f i) (f j)) (fun x i => G x (f i)) := by
  refine ⟨fun x hx => analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 (h.smooth x hx) (f i), ?_⟩
  intro x hx i
  have hd : HasDerivAt (fun y j => G y (f j)) (fun j => deriv G x (f j)) x :=
    hasDerivAt_pi.2 fun j => hasDerivAt_pi.1
      (h.smooth x hx).differentiableAt.hasDerivAt (f j)
  rw [hd.deriv, h.eqn x hx (f i)]
  have hs (j : κ) : m (f i) j x = extendZero f (fun k => m (f i) (f k) x) j := by
    by_cases hj : j ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hj
      rw [extendZero_on]
    · rw [hc i j hj, extendZero_off f _ hj]
  calc
    (∑ j, m (f i) j x * G x j) =
        ∑ j, extendZero f (fun k => m (f i) (f k) x) j * G x j :=
      sum_congr rfl fun j _ => congrArg (· * G x j) (hs j)
    _ = _ := extendZero_pairing f _ _

end QED.FourLoop.GroupV.LegsGraded.Feed478
