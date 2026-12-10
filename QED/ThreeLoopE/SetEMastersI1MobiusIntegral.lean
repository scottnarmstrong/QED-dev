/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleMobius
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Definite integration in the scale ratio

The inverse scale ratio is defined throughout the open interval
between its two distinct endpoint values. Its absolute derivative
gives the change of variables for an integrable radial slice.
-/

public section

open Set MeasureTheory

namespace QED.ThreeLoopE

private theorem i1ScaleMobiusInv_deriv {a d α β z : ℝ} (hz : z*β-α ≠ 0) :
    HasDerivAt (i1ScaleMobiusInv a d α β) (-(a*β-d*α)/(z*β-α)^2) z := by
  have hn : HasDerivAt (fun z : ℝ => a-z*d) (-d) z := by
    simpa only [one_mul] using ((hasDerivAt_id' z).mul_const d).const_sub a
  have hd : HasDerivAt (fun z : ℝ => z*β-α) β z := by
    simpa only [one_mul] using ((hasDerivAt_id' z).mul_const β).sub_const α
  apply (hn.fun_div hd hz).congr_deriv
  congr 1
  ring

private theorem i1ScaleMobius_inverse_data {a d α β : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hΔ : a*β-d*α ≠ 0) :
    let I := Ioo (min (a/d) (α/β)) (max (a/d) (α/β))
    i1ScaleMobiusInv a d α β '' I = Ioi (0 : ℝ) ∧ InjOn (i1ScaleMobiusInv a d α β) I ∧
      ∀ z ∈ I, z*β-α ≠ 0 := by
  let I := Ioo (min (a/d) (α/β)) (max (a/d) (α/β))
  have hi : i1ScaleMobius a d α β '' Ioi (0 : ℝ) = I := i1ScaleMobius_image hd hβ hΔ
  have H (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      i1ScaleMobiusInv a d α β (i1ScaleMobius a d α β s) = s := by
    have hs' : 0 < s := hs
    exact i1ScaleMobius_leftInverse hΔ (by positivity)
  have he (z : ℝ) (hz : z ∈ I) : ∃ s ∈ Ioi (0 : ℝ), i1ScaleMobius a d α β s = z := by
    have H' : z ∈ i1ScaleMobius a d α β '' Ioi (0 : ℝ) := hi ▸ hz
    exact H'
  refine ⟨?_,?_,?_⟩
  · ext s
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨t,ht,rfl⟩ := he z hz
      rwa [H t ht]
    · intro hs
      have hs' : i1ScaleMobius a d α β s ∈ I := hi ▸ mem_image_of_mem _ hs
      exact ⟨i1ScaleMobius a d α β s, hs', H s hs⟩
  · intro x hx y hy heq
    obtain ⟨s,hs,rfl⟩ := he x hx
    obtain ⟨t,ht,rfl⟩ := he y hy
    rw [H s hs,H t ht] at heq
    rw [heq]
  · intro z hz h
    have H' : z = α/β := (eq_div_iff hβ.ne').mpr (sub_eq_zero.mp h)
    subst z
    rcases le_total (a/d) (α/β) with h | h
    · exact lt_irrefl (α/β) (by simpa only [max_eq_right h] using hz.2)
    · exact lt_irrefl (α/β) (by simpa only [min_eq_right h] using hz.1)

/-- Change variables from the positive scale to the interval between the two scale ratios. -/
theorem i1ScaleMobius_integral {a d α β : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hΔ : a*β-d*α ≠ 0) (f : ℝ → ℝ) :
    let I := Ioo (min (a/d) (α/β)) (max (a/d) (α/β))
    let g (z : ℝ) := |a*β-d*α|/(z*β-α)^2 * f (i1ScaleMobiusInv a d α β z)
    (IntegrableOn f (Ioi (0 : ℝ)) ↔ IntegrableOn g I) ∧
      (∫ s in Ioi (0 : ℝ), f s) = ∫ z in I, g z := by
  let I := Ioo (min (a/d) (α/β)) (max (a/d) (α/β))
  let g (z : ℝ) := |a*β-d*α|/(z*β-α)^2 * f (i1ScaleMobiusInv a d α β z)
  obtain ⟨hi,hinj,hn⟩ := i1ScaleMobius_inverse_data hd hβ hΔ
  have hD (z : ℝ) (hz : z ∈ I) :
      HasDerivWithinAt (i1ScaleMobiusInv a d α β) (-(a*β-d*α)/(z*β-α)^2) I z :=
    (i1ScaleMobiusInv_deriv (hn z hz)).hasDerivWithinAt
  have H (z : ℝ) : |-(a*β-d*α)/(z*β-α)^2| • f (i1ScaleMobiusInv a d α β z) = g z := by
    unfold g
    simp only [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (z*β-α)), smul_eq_mul]
  have hi' := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hD hinj f
  have hv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hD hinj f
  rw [hi] at hi' hv
  simp only [H] at hi' hv
  exact ⟨hi',hv⟩

end QED.ThreeLoopE
