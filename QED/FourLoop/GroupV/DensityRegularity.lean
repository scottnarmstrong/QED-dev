/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Words
public import QED.FourLoop.ProperTime.KernelIntegral

/-!
# The density: real values, measurability, continuity in the dimension

* `im_integral_density`: the integral of the density in four dimensions is real if the values of the
  words are real, and those of `wickWords` are (`wickWords_isReal`).
* `aestronglyMeasurable_density`, `continuousOn_density`: if the renormalized moments are finite
  sums of Gaussian loop integrals, the density is measurable in the photon parameters and continuous
  in the dimension.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF)
open QED.FourLoop.ProperTime (dimBand IsGaussianSum
  aestronglyMeasurable_integral_kernel continuousOn_integral_kernel)
open scoped Classical
open Filter Topology

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- Taking imaginary parts commutes with a finite sum. -/
private theorem im_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum Complex.imLm f s

/-- The values of the words are real. -/
def IsReal (W : WordValues) : Prop := ∀ d t w p j k,
  (W.selfEnergy d t w j).im = 0 ∧ ∀ mag, (W.vertex mag d t w p j k).im = 0

/-- The values by Wick's rule are real. -/
theorem wickWords_isReal : IsReal wickWords := fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩

/-- The series operations preserve zero imaginary part in every coefficient. -/
private theorem im_renormalizedMoment {W : WordValues} (hW : IsReal W) (d : ℝ) (t : Times)
    (c : Sides) : ∀ T, (renormalizedMoment W d t c T).im = 0 := by
  let realSeries : Series → Prop := fun a => ∀ T, (a T).im = 0
  have hz : realSeries 0 := fun _ => rfl
  have ho : realSeries Series.one := by
    intro T
    by_cases h : T = ∅ <;> simp [Series.one, h]
  have ha {a b : Series} (ha : realSeries a) (hb : realSeries b) :
      realSeries (a + b) := fun T => by
    simp [Pi.add_apply, Complex.add_im, ha T, hb T]
  have hn {a : Series} (ha : realSeries a) : realSeries (-a) := fun T => by
    simp [Pi.neg_apply, Complex.neg_im, ha T]
  have hm {a b : Series} (ha : realSeries a) (hb : realSeries b) :
      realSeries (Series.mul a b) := fun T => by
    simp [Series.mul, Complex.mul_im, show ∀ T, (a T).im = 0 from ha,
      show ∀ T, (b T).im = 0 from hb]
  have hsum {α : Type} (s : Finset α) (f : α → Series)
      (hf : ∀ i ∈ s, realSeries (f i)) : realSeries (∑ i ∈ s, f i) := fun T => by
    rw [Finset.sum_apply, im_finset_sum]
    exact Finset.sum_eq_zero fun i hi => hf i hi T
  have hp {a : Series} (h : realSeries a) (n : ℕ) : realSeries (Series.pow a n) := by
    induction n with
    | zero => exact ho
    | succ n ih => exact hm h ih
  have hs (a : Side) (j : ℕ) : realSeries (bareSelfEnergy W d t c a j) := fun T => by
    unfold bareSelfEnergy
    split_ifs
    · simp [fun w => (hW d t (List.ofFn w) 0 j 0).1]
    · rfl
  have hv (mag : Bool) (j k : ℕ) : realSeries (bareVertex W mag d t c j k) := fun T => by
    simp only [bareVertex, im_finset_sum]
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun p _ => ?_
    split_ifs
    · exact (hW d t (List.ofFn w) p j k).2 mag
    · rfl
  have hmass (a : Side) : realSeries (massShift W d t c a) := by
    unfold massShift Series.massSolution
    suffices h : ∀ n : ℕ, realSeries ((fun m =>
        -Series.subst (bareSelfEnergy W d t c a) m)^[n] 0) from h 4
    intro n
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hn (hsum _ _ fun j _ => hm (hs a j) (hp ih j))
  have hr (mag : Bool) : realSeries (vertexSeries W mag d t c) := by
    unfold vertexSeries
    refine ha ?_ (hsum _ _ fun j _ => hsum _ _ fun k _ =>
      hm (hv mag j k) (hm (hp (hmass Side.before) j) (hp (hmass Side.after) k)))
    cases mag
    · exact ho
    · exact hz
  unfold renormalizedMoment Series.inv
  exact hm (hr true) (hsum _ _ fun k _ =>
    hp (show realSeries (Series.one - vertexSeries W false d t c) by
      rw [sub_eq_add_neg]
      exact ha ho (hn (hr false))) k)

/-- **The integral of the density in four dimensions is real** if the values of the words are. -/
theorem im_integral_density {W : WordValues} (hW : IsReal W) (s : SetIndex) :
    (∫ t in orth Photon, density W s 4 t).im = 0 := by
  by_cases h : IntegrableOn (density W s 4) (orth Photon)
  · change Complex.imCLM (∫ t in orth Photon, density W s 4 t) = 0
    rw [← Complex.imCLM.integral_comp_comm h]
    have hreal (t : Times) : (density W s 4 t).im = 0 := by
      have hs : (∑ c : Sides,
          if IsInSet s c then renormalizedMoment W 4 t c Finset.univ else 0).im = 0 := by
        rw [im_finset_sum]
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs
        · exact im_renormalizedMoment hW 4 t c _
        · rfl
      rw [density, Complex.div_im, logDensity, Complex.mul_im, hs]
      simp only [Complex.ofReal_im, mul_zero, zero_mul, add_zero, sub_zero, zero_div]
    simp [hreal]
  · rw [integral_undef h]
    rfl

/-- A finite kernel expansion makes a single painted answer measurable on the orthant. -/
private theorem aestronglyMeasurable_renormalizedMoment {W : WordValues} {c : Sides} (h :
    IsGaussianSum fun d t => renormalizedMoment W d t c Finset.univ)
    {d : ℝ} (hd : d ∈ dimBand) :
    AEStronglyMeasurable (fun t =>
        renormalizedMoment W d t c Finset.univ) (volume.restrict (orth Photon)) := by
  obtain ⟨n, L, w, a, _, heq⟩ := h
  have hm : AEStronglyMeasurable (fun t => ∑ i, a i d * ∫ z, (L i).kernel (w i) d t z)
      (volume.restrict (orth Photon)) :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _ =>
        aestronglyMeasurable_integral_kernel (L i) (w i) d |>.const_mul (a i d))
  apply hm.congr
  filter_upwards [ae_restrict_mem measurableSet_orth] with t ht
  exact ((heq t ht).2 d hd).symm

/-- A finite kernel expansion makes a single painted answer continuous in dimension. -/
private theorem continuousOn_renormalizedMoment {W : WordValues} {c : Sides} (h :
    IsGaussianSum fun d t => renormalizedMoment W d t c Finset.univ)
    {t : Times} (ht : t ∈ orth Photon) :
    ContinuousOn (fun d => renormalizedMoment W d t c Finset.univ) dimBand := by
  obtain ⟨n, L, w, a, ha, heq⟩ := h
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    (ha i).mul (continuousOn_integral_kernel (L i) (w i) ht)).congr ?_
  exact (heq t ht).2

/-- **The density is measurable in the photon parameters**, in each dimension of the band. -/
theorem aestronglyMeasurable_density {W : WordValues} {s : SetIndex}
    (h : ∀ c, IsInSet s c → IsGaussianSum fun d t => renormalizedMoment W d t c Finset.univ) {d : ℝ}
    (hd : d ∈ dimBand) : AEStronglyMeasurable (density W s d) (volume.restrict (orth Photon)) := by
  unfold density logDensity
  have hsum : AEStronglyMeasurable
      (fun t : Times => ∑ c : Sides,
          if IsInSet s c then renormalizedMoment W d t c Finset.univ else 0)
      (volume.restrict (orth Photon)) := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro c _
    by_cases hc : IsInSet s c
    · simp only [ite_eq_left hc]
      exact aestronglyMeasurable_renormalizedMoment (h c hc) hd
    · simpa only [ite_eq_right hc] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Times => (0 : ℂ)) _)
  have hprod : AEStronglyMeasurable (fun t : Times => ((∏ i, t i : ℝ) : ℂ))
      (volume.restrict (orth Photon)) :=
    (Complex.continuous_ofReal.comp
      (continuous_finsetProd _ fun i _ => continuous_apply i)).aestronglyMeasurable
  exact (hsum.const_mul (normFactor d : ℂ)).div₀ hprod

/-- **The density is continuous in the dimension** at positive photon parameters. -/
theorem continuousOn_density {W : WordValues} {s : SetIndex}
    (h : ∀ c, IsInSet s c → IsGaussianSum fun d t => renormalizedMoment W d t c Finset.univ) {t :
        Times}
    (ht : t ∈ orth Photon) : ContinuousOn (fun d => density W s d t) dimBand := by
  have hnorm : Continuous (fun d => (normFactor d : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    unfold normFactor
    exact (Real.continuous_const_rpow (a := 4 * Real.pi) (by positivity) |>.comp
      ((continuous_const.sub (continuous_id.div_const 2)).const_mul 4)).div_const _
  unfold density logDensity
  refine (hnorm.continuousOn.mul (continuousOn_finsetSum Finset.univ ?_)).div continuousOn_const ?_
  · intro c _
    by_cases hc : IsInSet s c
    · simpa only [ite_eq_left hc] using continuousOn_renormalizedMoment (h c hc) ht
    · simp only [ite_eq_right hc]
      exact continuousOn_const
  · intro d _
    exact Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun i _ => mem_orth.mp ht i).ne'

end

end QED.FourLoop.GroupV.Word

end
