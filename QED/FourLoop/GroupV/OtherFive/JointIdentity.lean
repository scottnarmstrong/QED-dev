/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.Passage.System
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Topology

/-!
# A local identity suffices for the differential equations

Only the equations in dimension four for the functions used by
the numerical row are required. Neither a choice of reduction
algorithm nor auxiliary columns are part of this statement.
-/

open Filter Topology Set QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

variable {n : ℕ} {e : Fin n → Polynomial ℤ} {m : Fin n → Fin n → Polynomial ℤ}
  {G : ℝ → Fin n → ℝ}

/-- The identity at one point after clearing the leading polynomial. -/
def EquationAt (G : ℝ → Fin n → ℝ) (e : Fin n → Polynomial ℤ)
    (m : Fin n → Fin n → Polynomial ℤ) (i : Fin n) (t : ℝ) : Prop :=
  (e i).aeval t * deriv (fun x => G x i) t = ∑ j, (m i j).aeval t * G t j

/-- The points may depend on the equation. One accumulation point per equation suffices. -/
def Identities (G : ℝ → Fin n → ℝ) (e : Fin n → Polynomial ℤ)
    (m : Fin n → Fin n → Polynomial ℤ) : Prop :=
  ∀ i, ∃ a : ℝ, 0 < a ∧ ∃ᶠ t in 𝓝[≠] a, EquationAt G e m i t

/-- In particular the identities may be proved on any open interval inside the path. -/
theorem identities_of_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : ∀ t ∈ Ioo a b, ∀ i, EquationAt G e m i t) : Identities G e m := by
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  refine fun i => ⟨x, ha.trans_lt hax, ?_⟩
  have hx : ∀ᶠ t in 𝓝[≠] x, t ∈ Ioo a b := nhdsWithin_le_nhds (Ioo_mem_nhds hax hxb)
  exact (hx.mono fun t ht => h t ht i).frequently

/-- Analytic continuation fills in the entire positive axis, including the exceptional points. -/
theorem Identities.solution (h : Identities G e m)
    (ha : ∀ i, AnalyticOnNhd ℝ (fun t => G t i) (Ioi 0)) :
    Solution (fun i t => (e i).aeval t) (fun i j t => (m i j).aeval t) G := by
  have hg : AnalyticOnNhd ℝ G (Ioi 0) := analyticOnNhd_pi_iff.2 ha
  refine ⟨hg, fun t ht i => ?_⟩
  have hd : HasDerivAt (fun x => G x i) (deriv G t i) t :=
    hasDerivAt_pi.1 (hg t ht).differentiableAt.hasDerivAt i
  rw [← hd.deriv]
  have l : AnalyticOnNhd ℝ (fun x : ℝ => (e i).aeval x * deriv (fun z => G z i) x)
      (Ioi 0) := fun x hx =>
    ((analyticAt_id (𝕜 := ℝ) (z := x)).aeval_polynomial (e i)).mul (ha i x hx).deriv
  have r : AnalyticOnNhd ℝ (fun x : ℝ => ∑ j, (m i j).aeval x * G x j) (Ioi 0) :=
    fun x hx => Finset.analyticAt_fun_sum _ fun j _ =>
      ((analyticAt_id (𝕜 := ℝ) (z := x)).aeval_polynomial (m i j)).mul (ha j x hx)
  obtain ⟨a, ha0, he⟩ := h i
  exact l.eqOn_of_preconnected_of_frequently_eq r (convex_Ioi (0 : ℝ)).isPreconnected ha0 he ht

end QED.FourLoop.GroupV.OtherFive
