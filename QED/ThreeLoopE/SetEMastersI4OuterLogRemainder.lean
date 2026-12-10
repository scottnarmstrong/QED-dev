/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterWordAlgebra
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Set (e), master I₄: uniqueness from an ordinary logarithmic remainder

For expressions with the same derivative, the difference is
constant. A logarithmic polynomial that differs from that constant
by a function tending to zero has degree at most zero.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

theorem i4_outer_eq_of_deriv_of_log_remainders {f g d : ℝ → ℝ} {P Q : Polynomial ℝ}
    {b : ℝ} (hb : 0 < b)
    (hf : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt f (d x) x)
    (hg : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt g (d x) x)
    (hf0 : Tendsto (fun x => f x - P.eval (log x)) (𝓝[>] 0) (𝓝 0))
    (hg0 : Tendsto (fun x => g x - Q.eval (log x)) (𝓝[>] 0) (𝓝 0))
    (hcoeff : P.coeff 0 = Q.coeff 0) :
    EqOn f g (Ioo 0 b) := by
  intro x hx
  let F : ℝ → ℝ := f - g
  have hd (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt F 0 t :=
    ((hf t ht).sub (hg t ht)).congr_deriv (sub_self _)
  have he : Tendsto F (𝓝[>] 0) (𝓝 (F x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    exact ((IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo) isPreconnected_Ioo
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r hr).deriv) ht hx).symm
  have hr : Tendsto (fun y => (P - Q).eval (log y)) (𝓝[>] 0) (𝓝 (F x)) := by
    refine (by simpa only [sub_self, sub_zero] using he.sub (hf0.sub hg0) :
      Tendsto (fun y => F y - ((f y - P.eval (log y)) - (g y - Q.eval (log y))))
        (𝓝[>] 0) (𝓝 (F x))).congr ?_
    intro y
    simp only [F, Pi.sub_apply, eval_sub]
    ring
  have hp : (P - Q).degree ≤ 0 := by
    by_contra! hpos
    have hu := (Polynomial.abs_tendsto_atBot (P - Q) hpos).comp tendsto_log_nhdsGT_zero
    exact (not_tendsto_atTop_of_tendsto_nhds hr.abs) hu
  rw [(P - Q).eq_C_of_degree_le_zero hp] at hr
  simp only [eval_C, coeff_sub, hcoeff, sub_self] at hr
  exact sub_eq_zero.mp (tendsto_nhds_unique hr tendsto_const_nhds)

end QED.ThreeLoopE

end
