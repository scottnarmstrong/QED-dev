/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1UpperFirstMoments
public import QED.TwoLoop.UnitXCloseDilog

/-!
# Constant and centered photon moments at the first-large-pair endpoint

The intercept in the constant row tends to the square of the common
pole magnitude. At the centered pole every nonconstant logarithm
has the same limit after cancellation of the slope.
-/

public section

open Set Filter Topology Real
open QED.TwoLoop.UnitXClose (dilogI hasDerivAt_dilogI)

namespace QED.ThreeLoopE

private theorem i1FirstLargeSpecial_slope_pos {p q v : ℝ} (hp : p ∈ Ioo 0 1)
    (hq : q ∈ Ioo 0 1) (hv : 0 < v) {i : Fin 14} (hi : i ≠ 5) :
    0 < (i1FirstLargePhotonUnit p q v 0 i).2 := by
  have hp₁ := sub_pos.mpr hp.2
  have hq₁ := sub_pos.mpr hq.2
  have hp₀ := hp.1
  rw [i1FirstLargePhotonUnit_zero]
  fin_cases i
  all_goals first
    | exact (hi rfl).elim
    | norm_num [i1FirstLargeSlopeLead]
      try positivity
  all_goals exact hp.2

private theorem i1FirstLargeSpecial_intercept {p q v : ℝ} {i : Fin 14}
    (hi₅ : i ≠ 5) (hi₈ : i ≠ 8) :
    (i1FirstLargePhotonUnit p q v 0 i).1 = (1+v)*(i1FirstLargePhotonUnit p q v 0 i).2 := by
  simp only [i1FirstLargePhotonUnit_zero,hi₅,hi₈,ite_false]

private theorem i1FirstLargeSpecial_root {p q v t : ℝ} (ht : 0 < t) (r : Fin 14) :
    i1FourPhotonRoot (i1FractionPairs p q (1/t) v) r =
      -((i1FirstLargePhotonUnit p q v t r).1/(i1FirstLargePhotonUnit p q v t r).2) := by
  unfold i1FourPhotonRoot
  rw [i1FirstLargePhotonAffine_eq ht.ne', neg_div, mul_div_mul_left _ _ (zpow_ne_zero _ ht.ne')]

/-- At a regular negative pole, the constant row tends to minus twice the log squared. -/
theorem tendsto_i1FirstLargeConstantMoment {p q : ℝ} {v : ℝ → ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hv : DifferentiableAt ℝ v 0)
    (hv₀ : 0 < v 0) {r : Fin 14} (hr₅ : r ≠ 5) (hr₈ : r ≠ 8) :
    Tendsto (fun t => i1FourPhotonAtPole (i1FractionPairs p q (1/t) (v t)) r 5 1 0)
      (𝓝[>] 0) (𝓝 (-2*log (1+v 0)^2)) := by
  let Z := 1+v 0
  let S (j : Fin 14) (t : ℝ) := (i1FirstLargePhotonUnit p q (v t) t j).1
  let B (j : Fin 14) (t : ℝ) := (i1FirstLargePhotonUnit p q (v t) t j).2
  let R (t : ℝ) := S r t/B r t
  have hB := i1FirstLargeSpecial_slope_pos hp hq hv₀ hr₅
  have hZ : 0 < Z := add_pos zero_lt_one hv₀
  have hR : ContinuousAt R 0 :=
    (differentiableAt_i1FirstLargePhotonUnit_intercept hv r).continuousAt.div
      (differentiableAt_i1FirstLargePhotonUnit_slope hv r).continuousAt hB.ne'
  have hR₀ : R 0 = Z := by
    change S r 0/B r 0 = Z
    rw [show S r 0 = Z*B r 0 from i1FirstLargeSpecial_intercept hr₅ hr₈,
      mul_div_cancel_right₀ _ hB.ne']
  have hS₀ : S 5 0 = Z^2 := by simp [S,Z,i1FirstLargePhotonUnit_zero]
  have hL := ((differentiableAt_i1FirstLargePhotonUnit_intercept hv 5).continuousAt.log
      (show S 5 0 ≠ 0 by rw [hS₀]; positivity)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hM := (hR.log (hR₀.symm ▸ hZ.ne')).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have H := (hL.mul hM).neg
  change Tendsto (fun t => -(log (S 5 t)*log (R t))) (𝓝[>] 0)
    (𝓝 (-(log (S 5 0)*log (R 0)))) at H
  rw [hS₀,hR₀,log_pow,show ((2 : ℕ) : ℝ) = 2 by norm_num] at H
  rw [show -2*log (1+v 0)^2 = -(2*log Z*log Z) by unfold Z; ring]
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
  have ht' : 0 < t := ht
  have he := i1FirstLargePhotonAffine_eq ht'.ne' (p := p) (q := q) (v := v t) 5
  simp only [i1FourPhotonAtPole,hr₈,ite_false,i1LastAffine_five_slope,
    i1FirstLargeSpecial_root ht',i1LastPoleMoment_constant_simple]
  have hS : (i1LastAffine (i1FractionPairs p q (1/t) (v t)) 5).1 = S 5 t := by
    simpa [i1UpperFirstAffineOrder,S] using congrArg Prod.fst he
  rw [hS]
  exact (neg_mul _ _).symm

private theorem i1CenteredMoment_common_monomial (a b r c : ℝ) (hc : c ≠ 0) :
    i1LastCenteredMoment (c*b) (c*a) r 1 0 =
      π^2/6 + log (b/(a+b*r))^2/2 + dilogI (r*(b/(a+b*r))) := by
  have H : (c*b)/(c*a+(c*b)*r) = b/(a+b*r) := by
    rw [mul_assoc, ← mul_add, mul_div_mul_left _ _ hc]
  simp only [i1LastCenteredMoment,i1ThirdCenteredOne,one_mul,zero_mul,add_zero,sub_neg_eq_add,H]
  ring

/-- Every centered logarithm in row zero has the same limit. -/
theorem tendsto_i1FirstLargeCenteredMoment {p q : ℝ} {v : ℝ → ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hv : DifferentiableAt ℝ v 0)
    (hv₀ : 0 < v 0) {i : Fin 14} (hi₅ : i ≠ 5) (hi₈ : i ≠ 8) :
    let R₀ := (p+q-1)/(1-q)
    let K₀ := (1+v 0+R₀)⁻¹
    Tendsto (fun t => i1FourPhotonAtPole (i1FractionPairs p q (1/t) (v t)) 8 i 1 0)
      (𝓝[>] 0) (𝓝 (π^2/6 + log K₀^2/2 + dilogI (R₀*K₀))) := by
  let S (j : Fin 14) (t : ℝ) := (i1FirstLargePhotonUnit p q (v t) t j).1
  let B (j : Fin 14) (t : ℝ) := (i1FirstLargePhotonUnit p q (v t) t j).2
  let R (t : ℝ) := -(S 8 t/B 8 t)
  let K (t : ℝ) := B i t/(S i t+B i t*R t)
  let R₀ := (p+q-1)/(1-q)
  let Z := 1+v 0
  let K₀ := (Z+R₀)⁻¹
  have hB (j : Fin 14) (h : j ≠ 5) : 0 < B j 0 :=
    i1FirstLargeSpecial_slope_pos hp hq hv₀ h
  have hs (j : Fin 14) : ContinuousAt (S j) 0 :=
    (differentiableAt_i1FirstLargePhotonUnit_intercept hv j).continuousAt
  have hb (j : Fin 14) : ContinuousAt (B j) 0 :=
    (differentiableAt_i1FirstLargePhotonUnit_slope hv j).continuousAt
  have hR : ContinuousAt R 0 := ((hs 8).div (hb 8) (hB 8 (by decide)).ne').neg
  have hR₀ : R 0 = R₀ := by
    change -(S 8 0/B 8 0) = R₀
    simp only [S,B,i1FirstLargePhotonUnit_zero]
    norm_num [i1FirstLargeSlopeLead,R₀]
    field_simp [hv₀.ne', (sub_pos.mpr hq.2).ne']
    ring
  have hZR : 0 < Z+R₀ := by
    have H : Z+R₀ = v 0+p/(1-q) := by
      unfold Z R₀
      field_simp [(sub_pos.mpr hq.2).ne']
      ring
    rw [H]
    exact add_pos hv₀ (div_pos hp.1 (sub_pos.mpr hq.2))
  have hd : S i 0+B i 0*R 0 = B i 0*(Z+R₀) := by
    rw [show S i 0 = Z*B i 0 from i1FirstLargeSpecial_intercept hi₅ hi₈, hR₀]
    ring
  have hK : ContinuousAt K 0 := (hb i).div ((hs i).add ((hb i).mul hR))
    (hd ▸ (mul_pos (hB i hi₅) hZR).ne')
  have hk : K 0 = K₀ := by
    change B i 0/(S i 0+B i 0*R 0) = (Z+R₀)⁻¹
    rw [hd]
    field_simp [(hB i hi₅).ne',hZR.ne']
  have harg : R₀*K₀ < 1 := by
    rw [show R₀*K₀ = R₀/(Z+R₀) by simp [K₀,div_eq_mul_inv], div_lt_one hZR]
    linarith only [hv₀]
  have hlog := ((hK.log (hk.symm ▸ (inv_pos.mpr hZR).ne')).pow 2).div_const 2
  have harg' : R 0*K 0 < 1 := by rwa [hR₀,hk]
  have hD : ContinuousAt (fun t => dilogI (R t*K t)) 0 :=
    (hasDerivAt_dilogI harg').continuousAt.comp
      (f := fun t => R t*K t) (hR.mul hK)
  have H := ((hlog.const_add (π^2/6)).add hD).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  change Tendsto (fun t => π^2/6+log (K t)^2/2+dilogI (R t*K t)) (𝓝[>] 0)
    (𝓝 (π^2/6+log (K 0)^2/2+dilogI (R 0*K 0))) at H
  rw [hR₀,hk] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
  have ht' : 0 < t := ht
  have he := i1FirstLargePhotonAffine_eq ht'.ne' (p := p) (q := q) (v := v t) i
  simp only [i1FourPhotonAtPole,ite_true,i1FirstLargeSpecial_root ht', he]
  let m : ℤ := -(↑(i1UpperFirstAffineOrder i).1)
  change π^2/6+log (K t)^2/2+dilogI (R t*K t) =
    i1LastCenteredMoment (t^m*B i t) (t^m*S i t) (R t) 1 0
  exact (i1CenteredMoment_common_monomial _ _ _ _ (zpow_ne_zero _ ht'.ne')).symm

end QED.ThreeLoopE
