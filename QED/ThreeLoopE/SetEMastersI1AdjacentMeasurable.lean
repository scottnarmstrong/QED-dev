/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1AdjacentPeriod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the regrouped endpoint and ratio density

The real dilogarithm in the photon endpoint is defined by a
one-parameter interval integral. The two oriented interval indicators
give its measurability on the entire real line.
-/

public section

open MeasureTheory Set Real Polynomial
open QED.TwoLoop.UnitXClose (dilogI dilogKer)

namespace QED.ThreeLoopE

private theorem i1DilogKer_measurable : Measurable dilogKer := by
  unfold dilogKer
  refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
  fun_prop

@[fun_prop] private theorem i1DilogI_measurable : Measurable dilogI := by
  let L : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ z.1}
  let U : Set (ℝ × ℝ) := {z | z.1 < z.2 ∧ z.2 ≤ 0}
  have hL : MeasurableSet L :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hU : MeasurableSet U :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  let f (z : ℝ × ℝ) := dilogKer z.2
  have hf : Measurable f := i1DilogKer_measurable.comp measurable_snd
  have H := (((hf.indicator hL).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable.sub
    ((hf.indicator hU).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).neg
  convert H using 1
  funext x
  unfold dilogI intervalIntegral
  have h₁ (t : ℝ) : L.indicator f (x,t) = (Ioc 0 x).indicator dilogKer t := by rfl
  have h₂ (t : ℝ) : U.indicator f (x,t) = (Ioc x 0).indicator dilogKer t := by rfl
  have H₁ : (fun t => L.indicator f (x,t)) = (Ioc 0 x).indicator dilogKer := funext h₁
  have H₂ : (fun t => U.indicator f (x,t)) = (Ioc x 0).indicator dilogKer := funext h₂
  change -((∫ t in Ioc 0 x, dilogKer t) - (∫ t in Ioc x 0, dilogKer t)) =
    -((∫ t, L.indicator f (x,t)) - (∫ t, U.indicator f (x,t)))
  rw [H₁,H₂,integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc]


@[fun_prop] private theorem i1LogSlope_measurable : Measurable i1LogSlope := by
  unfold i1LogSlope dslope
  simp only [Function.update_apply]
  refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
  unfold slope
  fun_prop

private theorem i1LastPoleMoment_measurable : Measurable fun v : Fin 5 → ℝ =>
    i1LastPoleMoment (v 0) (v 1) (v 2) (v 3) (v 4) := by
  unfold i1LastPoleMoment
  refine Measurable.ite (measurableSet_eq_fun
    (measurable_pi_apply (0 : Fin 5)) measurable_const) ?_ ?_
  · fun_prop
  · have H : Measurable (fun v : Fin 5 → ℝ =>
        i1ThirdDoublePrim (v 0) (v 1 + v 0*v 2) (-v 2)) := by
      unfold i1ThirdDoublePrim
      refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) ?_ ?_
      all_goals fun_prop
    unfold i1ThirdReciprocalPrim
    fun_prop (disch := assumption)

private theorem i1LastCenteredMoment_measurable : Measurable fun v : Fin 5 → ℝ =>
    i1LastCenteredMoment (v 0) (v 1) (v 2) (v 3) (v 4) := by
  unfold i1LastCenteredMoment i1ThirdCenteredOne i1ThirdCenteredTwo
  fun_prop

private theorem i1Pole_measurable {ι : Type} [Fintype ι] [DecidableEq ι] (r : (Fin 8 → ℝ) → ι → ℝ)
    (P : (Fin 8 → ℝ) → ℝ[X]) (hr : ∀ i, Measurable fun y => r y i)
    (he : ∀ i, Measurable fun y => (P y).eval (r y i))
    (hd : ∀ i, Measurable fun y => (P y).derivative.eval (r y i)) (i : ι) :
    Measurable (fun y => i1SimplePole (r y) (P y) i) ∧
      Measurable fun y => i1DoublePole (r y) (P y) i := by
  unfold i1SimplePole i1DoublePole i1PoleComplement
  simp only [Polynomial.derivative_prod_finset, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.derivative_pow,
    Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, sub_zero, mul_one,
    Nat.reduceSub, Nat.cast_ofNat, pow_one]
  have hm (j : ι) : Measurable fun y => r y i - r y j := (hr i).sub (hr j)
  have hprod (s : Finset ι) : Measurable (fun y => ∏ j ∈ s, (r y i - r y j)^2) :=
    Finset.measurable_fun_prod _ fun j _ => (hm j).pow_const 2
  have hder : Measurable (fun y => ∑ j ∈ Finset.univ.erase i,
      (∏ k ∈ (Finset.univ.erase i).erase j, (r y i-r y k)^2) *
        (2*(r y i-r y j))) := by
    exact Finset.measurable_fun_sum _ fun j _ => (hprod _).mul ((hm j).const_mul 2)
  exact ⟨((hd i).sub (((he i).div (hprod _)).mul hder)).div (hprod _),
    (he i).div (hprod _)⟩

private theorem i1LastEdgePole_measurable
    (hr : ∀ i, Measurable fun y => i1LastRoot y i)
    (_hA : ∀ i, Measurable fun y => (i1LastAffine y i).1)
    (_hB : ∀ i, Measurable fun y => (i1LastAffine y i).2) (i : Fin 2) :
    Measurable (fun y => i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) i) ∧
      Measurable fun y => i1DoublePole (i1LastEdgeRoot y) (i1LastEdgePoly y) i := by
  apply i1Pole_measurable i1LastEdgeRoot i1LastEdgePoly _ _ _ i
  · intro j
    exact hr (Fin.castLE (by decide : 2 ≤ 6) j)
  · intro j
    simp only [i1LastEdgePoly, i1LastPoly, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    unfold i1LastEdgeRoot
    fun_prop
  · intro j
    simp only [i1LastEdgePoly, i1LastPoly, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
    unfold i1LastEdgeRoot
    fun_prop

private theorem i1LastWeightPole_measurable
    (hr : ∀ i, Measurable fun y => i1LastRoot y i)
    (hA : ∀ i, Measurable fun y => (i1LastAffine y i).1)
    (hB : ∀ i, Measurable fun y => (i1LastAffine y i).2) (j : Fin 4) (i : Fin 3) :
      Measurable (fun y => i1SimplePole (i1LastWeightRoot y j) (i1LastWeightPoly y j) i) ∧
      Measurable fun y => i1DoublePole (i1LastWeightRoot y j) (i1LastWeightPoly y j) i := by
  apply i1Pole_measurable (fun y => i1LastWeightRoot y j) (fun y => i1LastWeightPoly y j) _ _ _ i
  · intro k
    unfold i1LastWeightRoot
    exact hr _
  · intro k
    simp only [i1LastWeightPoly, i1LastPoly, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    unfold i1LastWeightRoot
    fun_prop
  · intro k
    simp only [i1LastWeightPoly, i1LastPoly, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_zero, Polynomial.eval_one]
    unfold i1LastWeightRoot
    fun_prop

/-- The grouped photon endpoint is measurable in the electron parameters. -/
theorem measurable_i1LastPhotonGrouped : Measurable i1LastPhotonGrouped := by
  have hr (i : Fin 6) : Measurable fun y => i1LastRoot y i := by
    unfold i1LastRoot i1LastAffine
    fin_cases i <;> norm_num <;> fun_prop
  have hA (i : Fin 14) : Measurable fun y => (i1LastAffine y i).1 := by
    unfold i1LastAffine
    fin_cases i <;> norm_num <;> fun_prop
  have hB (i : Fin 14) : Measurable fun y => (i1LastAffine y i).2 := by
    unfold i1LastAffine
    fin_cases i <;> norm_num <;> fun_prop
  have hEdge := i1LastEdgePole_measurable hr hA hB
  have hWeight := i1LastWeightPole_measurable hr hA hB
  have hm {p s r a b : (Fin 8 → ℝ) → ℝ}
      (hp : Measurable p) (hs : Measurable s) (hr : Measurable r)
      (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun y => i1LastPoleMoment (p y) (s y) (r y) (a y) (b y)) :=
    i1LastPoleMoment_measurable.comp (by fun_prop : Measurable fun y => ![p y,s y,r y,a y,b y])
  have hc {p s r a b : (Fin 8 → ℝ) → ℝ}
      (hp : Measurable p) (hs : Measurable s) (hr : Measurable r)
      (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun y => i1LastCenteredMoment (p y) (s y) (r y) (a y) (b y)) :=
    i1LastCenteredMoment_measurable.comp (by fun_prop : Measurable fun y => ![p y,s y,r y,a y,b y])
  have hrE (i : Fin 2) : Measurable fun y => i1LastEdgeRoot y i :=
    hr (Fin.castLE (by decide : 2 ≤ 6) i)
  have hrW (j : Fin 4) (i : Fin 3) : Measurable fun y => i1LastWeightRoot y j i := hr _
  let M (i : Fin 14) (y : Fin 8 → ℝ) :=
    i1LastPoleMoment (i1LastAffine y i).2 (i1LastAffine y i).1 (i1LastEdgeRoot y 1)
      (i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 1)
      (i1DoublePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 1)
  have hM (i : Fin 14) : Measurable (M i) := hm (hB i) (hA i) (hrE 1)
    (hEdge 1).1 (hEdge 1).2
  let C (i : Fin 4) (y : Fin 8 → ℝ) :=
    i1LastCenteredMoment (i1LastEdgeSlope y i) (i1LastEdgeOffset y i) (i1LastEdgeRoot y 0)
      (i1SimplePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 0)
      (i1DoublePole (i1LastEdgeRoot y) (i1LastEdgePoly y) 0)
  have hC (i : Fin 4) : Measurable (C i) := hc (hB _) (hA _) (hrE 0)
    (hEdge 0).1 (hEdge 0).2
  let B (j : Fin 4) (k i : Fin 3) (y : Fin 8 → ℝ) :=
    let L := i1LastAffine y (i1LastLogIndex j i)
    i1LastPoleMoment L.2 L.1 (i1LastWeightRoot y j k)
      (i1SimplePole (i1LastWeightRoot y j) (i1LastWeightPoly y j) k)
      (i1DoublePole (i1LastWeightRoot y j) (i1LastWeightPoly y j) k)
  have hb (j : Fin 4) (k i : Fin 3) : Measurable (B j k i) := hm (hB _) (hA _) (hrW j k)
    (hWeight j k).1 (hWeight j k).2
  exact (Finset.measurable_fun_sum _ fun i _ =>
    ((hC i).add (hM (i1LastRawIndex i))).const_mul (i1LastEdgeSigns i)).add
    (Finset.measurable_fun_sum _ fun j _ =>
      (Finset.measurable_fun_sum _ fun i _ =>
        ((hb j 1 i).add (hb j 2 i)).const_mul (i1LastLogSigns i)).const_mul (i1LastTermSigns j))

/-- The physical scale-ratio density is measurable jointly in shape and ratio. -/
theorem measurable_i1AdjacentRatioDensity :
    Measurable (fun w : (Fin 3 → ℝ) × ℝ => i1AdjacentRatioDensity w.1 w.2) := by
  have ha (i : Fin 4) : Measurable (fun w : (Fin 3 → ℝ) × ℝ => i1AdjacentAmplitudes w.1 i) := by
    fin_cases i <;> simp [i1AdjacentAmplitudes] <;> fun_prop
  let a (w : (Fin 3 → ℝ) × ℝ) := i1AdjacentAmplitudes w.1 0
  let d (w : (Fin 3 → ℝ) × ℝ) := i1AdjacentAmplitudes w.1 3
  let α (w : (Fin 3 → ℝ) × ℝ) := i1AdjacentAmplitudes w.1 2 *
    (i1AdjacentAmplitudes w.1 0 + i1AdjacentAmplitudes w.1 1)
  let β (w : (Fin 3 → ℝ) × ℝ) := i1AdjacentAmplitudes w.1 1 *
    (i1AdjacentAmplitudes w.1 2 + i1AdjacentAmplitudes w.1 3)
  have hα : Measurable α := (ha 2).mul ((ha 0).add (ha 1))
  have hβ : Measurable β := (ha 1).mul ((ha 2).add (ha 3))
  let s (w : (Fin 3 → ℝ) × ℝ) := i1ScaleMobiusInv (a w) (d w) (α w) (β w) w.2
  have H := (measurable_snd.mul hβ).sub hα
  have hs : Measurable s := ((ha 0).sub (measurable_snd.mul (ha 3))).div H
  have hp : Measurable fun w : (Fin 3 → ℝ) × ℝ => (@Fin.cons 3 (fun _ => ℝ) (s w) w.1) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact hs
    · exact (measurable_pi_apply 0).comp measurable_fst
    · exact (measurable_pi_apply 1).comp measurable_fst
    · exact (measurable_pi_apply 2).comp measurable_fst
  have hval : Measurable (fun w => i1UnitElectronSection (i1AdjacentPairMap w)) := by
    apply Measurable.of_eval
    intro i
    fin_cases i <;> simp [i1UnitElectronSection,i1AdjacentPairMap] <;> fun_prop
  have hj : Measurable i1AdjacentPairJacobian := by unfold i1AdjacentPairJacobian; fun_prop
  have hv : Measurable i1AdjacentPairDensity :=
    hj.mul (measurable_i1LastPhotonGrouped.comp hval)
  have hn := continuous_abs.measurable.comp (((ha 0).mul hβ).sub ((ha 3).mul hα))
  exact (hn.div (H.pow_const 2)).mul (hv.comp hp)

end QED.ThreeLoopE
