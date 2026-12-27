/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopFourC
public import QED.FourLoop.SetFour.InnerWard
import QED.FourLoop.SetFour.InnerOrders

/-!
# Group IV(c): the closed loop without momentum transfer vanishes

At zero momentum transfer the sum over the six orders of the photons on the loop is the integrand
of the light-by-light tensor `box` of IV(d) with one photon momentum zero. For one mass its integral
over the loop momentum does not converge absolutely. For several masses with weights of sum zero it
converges, and it is zero.

* `sum_fourE`: the six orders are `ordersR`;
* `integral_fourE_zero`: the integral of the sum over the masses is zero.
-/

public section

open Complex Matrix MeasureTheory
open QED.TotalProof.Lbl
open QED.FourLoop.InnerLight (propAt sqC ringProp ringWord ringMom ordersR sum_orders lineDen box
  box_integral box_soft_real)

namespace QED.FourLoop.LoopC

open QED.FourLoop.Ring QED.FourLoop.LoopB

/-- The four photon momenta which leave the loop, the external one first. -/
def fourMom (k₁ k₃ : E4) : Fin 4 → E4 := ![0, k₁, k₃ - k₁, -k₃]

theorem sum_fourMom (k₁ k₃ : E4) : ∑ j, fourMom k₁ k₃ j = 0 := by
  simp [fourMom, Fin.sum_univ_four]

private theorem fourE_ringProp (i : Fin 6) (M : ℝ) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u : Fin 4)
    {b c d : Fin 4} (hb : (source i 0).succ = b) (hc : (source i 1).succ = c)
    (hd : (source i 2).succ = d) :
    fourE i M (massAt M 0) 0 (castE k₁) (castE k₃) (castE L) a u =
      ringProp (fun j => gammaE ((Fin.cons u a : Fin 4 → Fin 4) (![0, b, c, d] j))) M
        (ringMom ![0, b, c, d] fun j => castE (fourMom k₁ k₃ j)) L := by
  subst hb hc hd
  have hr (j : Fin 3) : castE (fourMom k₁ k₃ j.succ) = threeE 0 (castE k₁) (castE k₃) j := by
    fin_cases j <;> funext μ <;> simp [fourMom, threeE, castE]
  have hp (v : Fin 4 → ℂ) : propAt M (massAt M 0) v = (sqC v + (M : ℂ) ^ 2)⁻¹ • numE M v := by
    simp [propAt, massAt]
  have g0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have g1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have g2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have g3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  simp only [ringProp, ringWord, ringMom, lineDen, g0, g1, g2, g3, fourE, hp]
  simp [Finset.sum_insert, hr, sub_eq_add_neg, Matrix.mul_assoc, add_assoc]

/-- **The six orders of the loop** at zero momentum transfer. -/
theorem sum_fourE (M : ℝ) (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u : Fin 4) :
    ∑ i, fourE i M (massAt M 0) 0 (castE k₁) (castE k₃) (castE L) a u =
      ordersR (fun j => gammaE ((Fin.cons u a : Fin 4 → Fin 4) j)) (fourMom k₁ k₃) M L := by
  rw [ordersR, sum_orders fun o => ringProp (fun j => gammaE ((Fin.cons u a : Fin 4 → Fin 4) (o j)))
    M (ringMom o fun j => castE (fourMom k₁ k₃ j)) L, Fin.sum_univ_six,
    fourE_ringProp 0 M k₁ k₃ L a u (b := 1) (c := 2) (d := 3) rfl rfl rfl,
    fourE_ringProp 1 M k₁ k₃ L a u (b := 1) (c := 3) (d := 2) rfl rfl rfl,
    fourE_ringProp 2 M k₁ k₃ L a u (b := 2) (c := 1) (d := 3) rfl rfl rfl,
    fourE_ringProp 3 M k₁ k₃ L a u (b := 3) (c := 1) (d := 2) rfl rfl rfl,
    fourE_ringProp 4 M k₁ k₃ L a u (b := 2) (c := 3) (d := 1) rfl rfl rfl,
    fourE_ringProp 5 M k₁ k₃ L a u (b := 3) (c := 2) (d := 1) rfl rfl rfl]
  abel

/-- **The loop without momentum transfer vanishes** after the sum over the masses `M f` with weights
of sum zero, for all momenta `k₁`, `k₃ - k₁`, `-k₃` of the three photons. -/
theorem integral_fourE_zero {ι : Type*} [Fintype ι] {c : ι → ℂ} {M : ι → ℝ} (hc : ∑ f, c f = 0)
    (hM : ∀ f, 0 < M f) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u : Fin 4) :
    Integrable (fun L : E4 => ∑ f, c f *
        ∑ i, fourE i (M f) (massAt (M f) 0) 0 (castE k₁) (castE k₃) (castE L) a u) ∧
      ∫ L : E4, ∑ f, c f *
        ∑ i, fourE i (M f) (massAt (M f) 0) 0 (castE k₁) (castE k₃) (castE L) a u = 0 := by
  set ν : Fin 4 → Fin 4 := Fin.cons u a
  set R : ℝ → E4 → ℂ := fun M L => ordersR (fun j => gammaE (ν j)) (fourMom k₁ k₃) M L with hR
  have hb (f : ι) := box_integral (sum_fourMom k₁ k₃) ν (hM f) one_pos
  have hz {t : ℝ} : box (((t : ℝ) : ℂ) • fun j => castE (fourMom k₁ k₃ j)) ν = 0 := by
    rw [InnerLight.smul_castE]
    refine box_soft_real (j := 0) ?_ ν ?_
    · simp only [Pi.smul_apply, ← Finset.smul_sum, sum_fourMom, smul_zero]
    · simp [fourMom]
  have e : (fun L : E4 => ∑ f, c f *
      ∑ i, fourE i (M f) (massAt (M f) 0) 0 (castE k₁) (castE k₃) (castE L) a u) =
        fun L => ∑ f, c f * (R (M f) L - R 1 L) := by
    funext L
    simp only [sum_fourE, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc, zero_mul,
      sub_zero]
    rfl
  rw [e]
  refine ⟨integrable_finsetSum _ fun f _ => (hb f).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun f _ => (hb f).1.const_mul _]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [integral_const_mul]
  refine mul_eq_zero_of_right _ ((hb f).2.trans ?_)
  rw [hz, hz, sub_zero, mul_zero]

end QED.FourLoop.LoopC

end
