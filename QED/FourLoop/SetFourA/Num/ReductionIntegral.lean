/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionOrder
import QED.TotalProof.LblRemInt
import QED.TotalProof.LblGrow

/-!
# The coefficient of group IV(a) is the integral of the weighted integrand

* `weightedMeasurable`: the integrand is measurable;
* `weightedIntegral`: it is absolutely integrable over `x ∈ ℝ`, `0 < r, w < 1`, and its integral is
  `a1EightSetIVa`, also as an iterated integral.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl (kernel loopFun loopInt thirdSq integrand photonSum weight
  integrableOn_a1EightSetIVa a1EightSetIVa)
open QED.ThreeLoop (piHatTwo)

namespace QED.FourLoop.SetFourA.Num.Reduction

/-! ### Measurability -/

theorem measurable_loopFun (i : Fin 12) :
    Measurable fun q : ℝ × ℝ × ℝ => loopFun q.1 q.2.1 q.2.2 i := by
  let S : Set ((ℝ × ℝ × ℝ) × ℝ × ℝ) := {q | 0 < q.2.2 ∧ q.2.2 ≤ 1 - q.2.1}
  have m1 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => q.2.2 := by fun_prop
  have m2 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => 1 - q.2.1 := by fun_prop
  have mS : MeasurableSet S := (measurableSet_lt measurable_const m1).inter (measurableSet_le m1 m2)
  let F : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ := S.indicator fun q =>
    loopInt (q.1.1 ^ 2) (q.1.2.1 ^ 2) (thirdSq q.1.1 q.1.2.1 q.1.2.2) q.2.1 q.2.2 i
  have mF : Measurable F := (QED.TotalProof.Lbl.measurable_loopInt i).indicator mS
  have h1 : StronglyMeasurable fun p : (ℝ × ℝ × ℝ) × ℝ => ∫ y, F (p.1, p.2, y) := by
    have : Measurable fun z : ((ℝ × ℝ × ℝ) × ℝ) × ℝ => F (z.1.1, z.1.2, z.2) :=
      mF.comp (by fun_prop)
    exact this.stronglyMeasurable.integral_prod_right
  have h2 : StronglyMeasurable fun q : ℝ × ℝ × ℝ => ∫ x in Ioc (0 : ℝ) 1, ∫ y, F (q, x, y) :=
    h1.integral_prod_right
  have e : (fun q : ℝ × ℝ × ℝ => loopFun q.1 q.2.1 q.2.2 i) =
      fun q => ∫ x in Ioc (0 : ℝ) 1, ∫ y, F (q, x, y) := ?_
  · rw [e]; exact h2.measurable
  funext q
  rw [loopFun, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  rw [intervalIntegral.integral_of_le (sub_nonneg.2 hx.2), ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ Ioc 0 (1 - x)
  · have : (q, x, y) ∈ S := hy
    simp only [F, indicator_of_mem hy, indicator_of_mem this]
  · have : (q, x, y) ∉ S := hy
    simp only [F, indicator_of_notMem hy, indicator_of_notMem this]

theorem measurable_family {ι : Type*} [Fintype ι] {f : ι → ℝ × ℝ × ℝ → ℝ}
    (h : ∀ i, Measurable (f i)) : Measurable fun q => ∑ i, f i q :=
  Finset.measurable_fun_sum _ fun i _ => h i

/-- Three measurable arguments in a function of three variables. -/
theorem measurable_three {f : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ × ℝ × ℝ → ℝ}
    (h : Measurable fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2) (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) : Measurable fun q => f (a q) (b q) (c q) :=
  h.comp (ha.prodMk (hb.prodMk hc))

theorem measurable_orderTerm :
    Measurable fun q : ℝ × ℝ × ℝ => orderTerm q.1 q.2.1 q.2.2 := by
  have hc : Measurable fun q : ℝ × ℝ × ℝ => outerCos q.1 q.2.1 q.2.2 := by
    unfold outerCos; fun_prop
  have h (i : Fin 12) : Measurable fun q : ℝ × ℝ × ℝ =>
      kernel q.1 q.2.1 (outerCos q.1 q.2.1 q.2.2) 1 i *
        loopFun q.1 q.2.1 (outerCos q.1 q.2.1 q.2.2) i :=
    (measurable_three (f := fun a b t => kernel a b t 1 i)
      (QED.TotalProof.Lbl.measurable_kernel 1 i) measurable_fst (by fun_prop) hc).mul
      (measurable_three (f := fun a b t => loopFun a b t i) (measurable_loopFun i) measurable_fst
        (by fun_prop) hc)
  exact measurable_family h

theorem measurable_sideLen (i : Fin 3) :
    Measurable fun p : ℝ × ℝ × ℝ => sideLen p.1 p.2.1 p.2.2 i := by
  fin_cases i <;> simp only [sideLen, ratioLen] <;> dsimp <;> fun_prop

/-- The integrand is measurable. -/
theorem weightedMeasurable : WeightedMeasurable := by
  have h1 : Measurable fun p : ℝ × ℝ × ℝ => jacobian p.1 p.2.1 p.2.2 := by
    unfold jacobian areaFactor; fun_prop
  have h2' (σ : Equiv.Perm (Fin 3)) : Measurable fun p : ℝ × ℝ × ℝ =>
      orderTerm (sideLen p.1 p.2.1 p.2.2 (σ 0)) (sideLen p.1 p.2.1 p.2.2 (σ 1))
        (sideLen p.1 p.2.1 p.2.2 (σ 2)) :=
    measurable_three (f := orderTerm) measurable_orderTerm (measurable_sideLen (σ 0))
      (measurable_sideLen (σ 1)) (measurable_sideLen (σ 2))
  have h2 : Measurable fun p : ℝ × ℝ × ℝ => sixSum (sideLen p.1 p.2.1 p.2.2) := by
    exact measurable_family h2'
  have h3' (i : Fin 3) : Measurable fun p : ℝ × ℝ × ℝ =>
      piHatTwo (sideLen p.1 p.2.1 p.2.2 i ^ 2) :=
    QED.TotalProof.Lbl.measurable_piHatTwo.comp ((measurable_sideLen i).pow_const 2)
  have h3 : Measurable fun p : ℝ × ℝ × ℝ => photonWeight p.1 p.2.1 p.2.2 := by
    exact measurable_family h3'
  exact (h1.mul h2).mul h3

/-! ### The integrand as a function of the three lengths -/

/-- Four times the square of twice the area, as a symmetric function of the lengths. -/
def gramSum (v : Fin 3 → ℝ) : ℝ := (∑ i, v i ^ 2) ^ 2 - 2 * ∑ i, v i ^ 4

/-- The factors of the integrand that are symmetric in the lengths. -/
noncomputable def symPart (v : Fin 3 → ℝ) : ℝ :=
  √(gramSum v) / 2 * (∏ i, v i) * ∑ i, piHatTwo (v i ^ 2)

theorem symPart_perm (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    symPart (fun i => v (σ i)) = symPart v := by
  rw [symPart, symPart, gramSum, gramSum, Equiv.sum_comp σ fun i => v i ^ 2,
    Equiv.sum_comp σ fun i => v i ^ 4, Equiv.prod_comp σ v,
    Equiv.sum_comp σ fun i => piHatTwo (v i ^ 2)]

theorem integrand_lengths {v : Fin 3 → ℝ} (h : v ∈ triangles) :
    v 2 / (v 0 * v 1) * (integrand 1 (v 0, v 1, outerCos (v 0) (v 1) (v 2)) *
      photonSum piHatTwo (v 0, v 1, outerCos (v 0) (v 1) (v 2))) =
        symPart v * orderTerm (v 0) (v 1) (v 2) := by
  obtain ⟨h0, h1, h2⟩ := h.1
  have hS : thirdSq (v 0) (v 1) (outerCos (v 0) (v 1) (v 2)) = v 2 ^ 2 := by
    rw [thirdSq, outerCos]; field_simp; ring
  have hg : √(gramSum v) = 2 * v 0 * v 1 * √(1 - outerCos (v 0) (v 1) (v 2) ^ 2) := by
    have e : gramSum v = (2 * v 0 * v 1) ^ 2 * (1 - outerCos (v 0) (v 1) (v 2) ^ 2) := by
      rw [gramSum, outerCos]
      simp only [Fin.sum_univ_three]
      field_simp
      ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  simp only [integrand, photonSum, weight, symPart, hg, hS, orderTerm, Fin.sum_univ_three,
    Fin.prod_univ_three]
  field_simp

theorem gramSum_sideLen (x r w : ℝ) :
    gramSum (sideLen x r w) = (Real.exp x ^ 2 * r) ^ 2 * areaFactor r w := by
  simp only [gramSum, sideLen, ratioLen, areaFactor, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem weighted_eq {x r w : ℝ} (hr : 0 < r) :
    Real.exp x ^ 3 * r * (symPart (sideLen x r w) * sixSum (sideLen x r w)) =
      24 * Real.pi * weighted x r w := by
  have hp := Real.pi_pos
  rw [symPart, gramSum_sideLen, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    weighted,
    jacobian, photonWeight]
  simp only [Fin.prod_univ_three, sideLen, ratioLen, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-! ### The integral -/

theorem weighted_box : IntegrableOn (fun p : ℝ × ℝ × ℝ => weighted p.1 p.2.1 p.2.2) box ∧
    a1EightSetIVa = ∫ p in box, weighted p.1 p.2.1 p.2.2 := by
  have hp := Real.pi_pos
  have mb : MeasurableSet box :=
    MeasurableSet.univ.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  obtain ⟨a1, a2⟩ := integral_angle fun q => integrand 1 q * photonSum piHatTwo q
  have b1 : IntegrableOn (fun v => symPart v * orderTerm (v 0) (v 1) (v 2)) triangles :=
    (a1.1 integrableOn_a1EightSetIVa).congr_fun (fun v hv => integrand_lengths hv)
      measurableSet_triangles
  have b2 := a2.trans (setIntegral_congr_fun measurableSet_triangles fun v hv =>
    integrand_lengths hv)
  obtain ⟨c1, c2⟩ := integral_orders b1
  have e (v : Fin 3 → ℝ) : (∑ σ : Equiv.Perm (Fin 3), symPart (fun i => v (σ i)) *
      orderTerm (v (σ 0)) (v (σ 1)) (v (σ 2))) = symPart v * sixSum v := by
    simp only [symPart_perm, sixSum, Finset.mul_sum]
  simp only [e] at c1 c2
  obtain ⟨d1, d2⟩ := integral_ordered fun v => symPart v * sixSum v
  have f1 : ∀ p ∈ box, Real.exp p.1 ^ 3 * p.2.1 *
      (symPart (sideLen p.1 p.2.1 p.2.2) * sixSum (sideLen p.1 p.2.1 p.2.2)) =
        24 * Real.pi * weighted p.1 p.2.1 p.2.2 := fun p hp => weighted_eq hp.2.1.1
  have g1 := (d1.1 c1).congr_fun f1 mb
  have g2 := d2.trans (setIntegral_congr_fun mb f1)
  constructor
  · have g3 : IntegrableOn (fun p : ℝ × ℝ × ℝ => 1 / (24 * Real.pi) *
        (24 * Real.pi * weighted p.1 p.2.1 p.2.2)) box := g1.const_mul _
    refine g3.congr_fun (fun p _ => ?_) mb
    dsimp only
    field_simp
  · rw [a1EightSetIVa, b2, c2, g2, integral_const_mul]
    field_simp

/-- **The coefficient is the integral of the weighted integrand.** -/
theorem weightedIntegral : WeightedIntegral := by
  obtain ⟨h1, h2⟩ := weighted_box
  let ν : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict (Ioo 0 1 ×ˢ Ioo 0 1)
  have hν : ν = (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hb : (volume : Measure (ℝ × ℝ × ℝ)).restrict box = (volume : Measure ℝ).prod ν := by
    rw [box, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h3 : Integrable (fun p : ℝ × ℝ × ℝ => weighted p.1 p.2.1 p.2.2)
      ((volume : Measure ℝ).prod ν) := hb ▸ h1
  have h4 : (fun x => ∫ p, weighted x p.1 p.2 ∂ν) =ᵐ[volume] scaleIntegral := by
    filter_upwards [h3.prod_right_ae] with x hx
    rw [hν] at hx ⊢
    exact integral_prod _ hx
  refine ⟨h1, h2, h3.integral_prod_left.congr h4, ?_⟩
  rw [h2, hb, integral_prod _ h3]
  exact integral_congr_ae h4

end QED.FourLoop.SetFourA.Num.Reduction

end
