/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Monoid

/-!
# Linear systems on `x > 0` and their analytic solutions

* `mat`, `Coeffs`: a system `e i G i' = ∑ j, m i j G j` with continuous coefficients, where the
  functions `e i` vanish at most at the points of the finite set `bad`;
* `Solution`: a solution that is analytic for all `x > 0`, also at the points of `bad`;
* `solution_of_hasDerivAt`: it is enough that the equations hold outside `bad`.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Set Matrix Asymptotics

variable {ι : Type*} [Fintype ι] {e : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ}
  {bad : Finset ℝ} {G : ℝ → ι → ℝ}

/-- The matrix of the system `e i G i' = ∑ m i j G j`. -/
noncomputable def mat (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (x : ℝ) :
    Matrix ι ι ℝ := of fun i j => m i j x / e i x

/-- **A smooth solution** of the system at `d = 4`. The equations hold at every `x > 0`, also where
`e i` vanishes. -/
structure Solution (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (G : ℝ → ι → ℝ) : Prop where
  smooth : AnalyticOnNhd ℝ G (Ioi 0)
  eqn : ∀ x, 0 < x → ∀ i, e i x * deriv G x i = ∑ j, m i j x * G x j

/-- The coefficients of the system at `d = 4`: polynomials, in applications. -/
structure Coeffs (e : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (bad : Finset ℝ) : Prop where
  den : ∀ i, Continuous (e i)
  num : ∀ i j, Continuous (m i j)
  ne : ∀ i x, 0 < x → x ∉ bad → e i x ≠ 0

theorem tendsto_single {X Y : Type*} {l : Filter X} [TopologicalSpace Y] {y : Y} :
    Tendsto (fun z : X => (z, y)) l (l ×ˢ 𝓝 y) := tendsto_id.prodMk tendsto_const_nhds

/-- **The equations hold also at the points of `bad`**, for a function that is analytic there. -/
theorem solution_of_hasDerivAt (hc : Coeffs e m bad) (hG : AnalyticOnNhd ℝ G (Ioi 0))
    (key : ∀ x, 0 < x → x ∉ bad → HasDerivAt G (mat e m x *ᵥ G x) x) : Solution e m G := by
  refine ⟨hG, fun x hx i => ?_⟩
  -- both sides are continuous
  have h1 : ContinuousAt (fun y => e i y * deriv G y i) x := (hc.den i).continuousAt.mul
    (continuousAt_pi.1 (hG x hx).deriv.continuousAt i)
  have h2 : ContinuousAt (fun y => ∑ j, m i j y * G y j) x := tendsto_finsetSum _ fun j _ =>
    (hc.num i j).continuousAt.mul (continuousAt_pi.1 (hG x hx).continuousAt j)
  have h3 : ∀ᶠ y in 𝓝[≠] x, e i y * deriv G y i = ∑ j, m i j y * G y j := by
    have h4 : ∀ᶠ y in 𝓝[≠] x, y ∉ bad := by
      have h5 : ∀ᶠ y in 𝓝 x, y ∉ (bad.erase x : Finset ℝ) :=
        (bad.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds h5, self_mem_nhdsWithin] with y h6 h7 h8
      exact h6 (Finset.mem_erase.2 ⟨h7, h8⟩)
    filter_upwards [h4, nhdsWithin_le_nhds (lt_mem_nhds hx)] with y h5 h6
    rw [(key y h6 h5).deriv]
    simp only [mulVec, dotProduct, mat, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hc.ne i y h6 h5
    field_simp
  exact tendsto_nhds_unique ((h1.tendsto.mono_left nhdsWithin_le_nhds).congr' h3)
    (h2.tendsto.mono_left nhdsWithin_le_nhds)

/-- The equation in the form with the matrix, outside `bad`. -/
theorem Solution.hasDerivAt (hG : Solution e m G) (hc : Coeffs e m bad) {x : ℝ} (hx : 0 < x)
    (hb : x ∉ bad) : HasDerivAt G (mat e m x *ᵥ G x) x := by
  refine (hG.smooth x hx).differentiableAt.hasDerivAt.congr_deriv (funext fun i => ?_)
  simp only [mulVec, dotProduct, mat, of_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [← hG.eqn x hx i, mul_div_cancel_left₀ _ (hc.ne i x hx hb)]

end QED.FourLoop.Passage
