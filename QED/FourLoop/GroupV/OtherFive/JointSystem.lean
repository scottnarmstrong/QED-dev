/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointLayout
public import QED.FourLoop.Passage.System
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.Constructions

/-!
# Restricting a differential system to a closed set of functions

The full reduction may use extra functions before the limit in the
dimension. Only the equations after the limit have to close on the
retained indices. The argument includes zeros of the leading coefficients.
-/

open Finset QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- Once the unused coefficients vanish, an analytic solution restricts to the selected rows. -/
theorem solution_restrict {n m : ℕ} {e : Fin n → ℝ → ℝ} {a : Fin n → Fin n → ℝ → ℝ}
    {G : ℝ → Fin n → ℝ} (h : Solution e a G) {f : Fin m → Fin n}
    (hf : Function.Injective f)
    (zero : ∀ i j, j ∉ Set.range f → ∀ x : ℝ, 0 < x → a (f i) j x = 0) :
    Solution (fun i => e (f i)) (fun i j => a (f i) (f j)) (fun x i => G x (f i)) := by
  refine ⟨analyticOnNhd_pi_iff.2 (fun i => analyticOnNhd_pi_iff.1 h.smooth (f i)), ?_⟩
  intro x hx i
  have hd : HasDerivAt (fun t j => G t (f j)) (fun j => deriv G x (f j)) x :=
    hasDerivAt_pi.2 (fun j =>
      hasDerivAt_pi.1 (h.smooth x hx).differentiableAt.hasDerivAt (f j))
  rw [hd.deriv]
  let v (j : Fin n) := a (f i) j x * G x j
  refine (h.eqn x hx (f i)).trans ?_
  calc
    ∑ j, v j = ∑ j ∈ univ.image f, v j := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      have hj' : j ∉ Set.range f := fun ⟨k, hk⟩ =>
        hj (mem_image.mpr ⟨k, mem_univ _, hk⟩)
      exact mul_eq_zero_of_left (zero i j hj' x hx) _
    _ = ∑ j, v (f j) := sum_image hf.injOn

/-- A polynomial support check for the omitted 27 columns of the system. -/
def Closed (a : Fin 884 → Fin 884 → Polynomial ℤ) : Prop :=
  ∀ i j, j ∉ Set.range fullSlot → a (fullSlot i) j = 0

/-- The 857 equations needed for transport follow from the larger system and its support. -/
theorem solution_closed {e : Fin 884 → Polynomial ℤ}
    {a : Fin 884 → Fin 884 → Polynomial ℤ} {G : ℝ → Fin 884 → ℝ}
    (h : Solution (fun i (x : ℝ) => (e i).aeval x)
      (fun i j (x : ℝ) => (a i j).aeval x) G) (hc : Closed a) :
    Solution (fun i (x : ℝ) => (e (fullSlot i)).aeval x)
      (fun i j (x : ℝ) => (a (fullSlot i) (fullSlot j)).aeval x)
      (fun t i => G t (fullSlot i)) :=
  solution_restrict h fullSlot_injective fun i j hj x _ => by
    simp only [hc i j hj, map_zero]

end QED.FourLoop.GroupV.OtherFive
