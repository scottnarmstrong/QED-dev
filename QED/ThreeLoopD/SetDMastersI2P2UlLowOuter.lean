/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowLength
import QED.ThreeLoopD.SetDMastersI2P2UlHighTransport
import QED.ThreeLoopD.SetDMastersI2P2UlElectron
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Rationalized scalar integral in the low branch

The strict low branch is supported below one quarter. The rational
threshold parameter maps the unit interval onto its support.
The known electron and length moments give the scalar kernel.
-/

public section

open Set Real MeasureTheory QED.Polylog

namespace QED.ThreeLoopD

private theorem i2P2Ul_lowQ_diff {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_lowQ t-i2P2Ul_lowQ s = (t-s)*(1-s*t)/((1+s)^2*(1+t)^2) := by
  have hS : 0 < 1+s := by linarith [hs.1]
  have hT : 0 < 1+t := by linarith [ht.1]
  unfold i2P2Ul_lowQ
  field_simp [hS.ne',hT.ne']
  ring

private theorem i2P2Ul_lowQ_inj : InjOn i2P2Ul_lowQ (Ioo 0 1) := by
  apply StrictMonoOn.injOn
  intro s hs t ht hst
  have h : 0 < 1-s*t := by nlinarith [mul_pos hs.1 (sub_pos.mpr ht.2),hs.2]
  apply sub_pos.mp
  rw [i2P2Ul_lowQ_diff hs ht]
  exact div_pos (mul_pos (sub_pos.mpr hst) h)
    (mul_pos (sq_pos_of_pos (by linarith [hs.1])) (sq_pos_of_pos (by linarith [ht.1])))

private theorem i2P2Ul_lowQ_image : i2P2Ul_lowQ '' Ioo 0 1 = Ioo 0 (1/4) := by
  ext q
  constructor
  · rintro ⟨t,ht,rfl⟩
    have d : 0 < 1+t := by linarith [ht.1]
    unfold i2P2Ul_lowQ
    refine ⟨div_pos ht.1 (sq_pos_of_pos d), (div_lt_iff₀ (sq_pos_of_pos d)).2 ?_⟩
    nlinarith [sq_pos_of_pos (sub_pos.mpr ht.2)]
  · intro hq
    have hp : 0 < 1-4*q := by linarith [hq.2]
    let s := sqrt (1-4*q)
    have hs0 : 0 < s := sqrt_pos.2 hp
    have hs1 : s < 1 := (sqrt_lt' zero_lt_one).2 (by nlinarith [hq.1])
    have hd : 0 < 1+s := by linarith
    let t := (1-s)/(1+s)
    have ht : 0 < t := div_pos (sub_pos.mpr hs1) hd
    refine ⟨t,⟨ht,(div_lt_one hd).2 (by linarith)⟩,?_⟩
    have e : 1+t = 2/(1+s) := by unfold t; field_simp; ring
    have hs2 : s^2 = 1-4*q := sq_sqrt hp.le
    rw [i2P2Ul_lowQ,e]
    unfold t
    field_simp [hd.ne']
    nlinarith [congrArg (fun x : ℝ => s*x) hs2]

private theorem i2P2Ul_lowQ_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt i2P2Ul_lowQ ((1-t)/(1+t)^3) (Ioo 0 1) t := by
  have d : 0 < 1+t := by linarith [ht.1]
  have hi := hasDerivAt_id' t
  have hi' := (hi.const_add 1).pow 2
  refine ((hi.div hi' (sq_pos_of_pos d).ne').congr_deriv ?_).hasDerivWithinAt
  simp only [Pi.pow_apply, Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul]
  field_simp [d.ne']
  ring

private theorem i2P2Ul_low_zero {q : ℝ} (hq : 1/4 ≤ q) : i2P2Ul_lowMarginal q = 0 := by
  have he : i2P2Ul_lowSet q = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun u h => ?_
    have hh : q < u*(1-u) := h.2
    nlinarith [sq_nonneg (u-1/2)]
  simp [i2P2Ul_lowMarginal,he]

private theorem integrableOn_i2P2Ul_lowMarginal :
    IntegrableOn i2P2Ul_lowMarginal (Ioi 0) := by
  refine (integrableOn_i2P2Ul_marginal.sub integrableOn_i2P2Ul_highMarginal).congr_fun
    (fun q hq => ?_) measurableSet_Ioi
  change i2P2Ul_marginal q-i2P2Ul_highMarginal q = i2P2Ul_lowMarginal q
  rw [i2P2Ul_marginal_split hq.out]
  ring

/-- Scalar kernel of the low branch in its rationalized momentum. -/
@[expose] noncomputable def i2P2Ul_lowKernel (t : ℝ) : ℝ :=
  let M := i2P2Ul_M t
  let N := M-1+(t-t⁻¹)*Li₂ (-t)+t*π^2/6+t*log t^2/2
  let A := -(π^2/6)-2*Li₂ t-6*Li₂ (-t)-4*log t*log (1+t)
  (1-t)/(t*(1+t))*(M*i2P2Ul_lowF t+N*A)

private theorem i2P2Ul_low_density_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    |(1-t)/(1+t)^3| • i2P2Ul_lowMarginal (i2P2Ul_lowQ t) = i2P2Ul_lowKernel t := by
  have ht1 := sub_pos.mpr ht.2
  have d : 0 < 1+t := by linarith [ht.1]
  rw [abs_of_pos (div_pos ht1 (pow_pos d 3)), smul_eq_mul, i2P2Ul_lowMarginal_eq ht,
    i2P2Ul_lowA_eq ht, i2P2Ul_lowQ, i2P2Ul_elM, i2P2Ul_elN,
    integral_i2P2Ul_electron ht, integral_i2P2Ul_electron_log ht, i2P2Ul_lowKernel]
  field_simp [ht.1.ne',d.ne']

theorem integrableOn_i2P2Ul_lowKernel : IntegrableOn i2P2Ul_lowKernel (Ioo 0 1) := by
  have hi : IntegrableOn i2P2Ul_lowMarginal (Ioo 0 (1/4)) :=
    integrableOn_i2P2Ul_lowMarginal.mono_set Ioo_subset_Ioi_self
  rw [← i2P2Ul_lowQ_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun _ ht => i2P2Ul_lowQ_deriv ht) i2P2Ul_lowQ_inj] at hi
  exact hi.congr_fun (fun _ ht => i2P2Ul_low_density_eq ht) measurableSet_Ioo

theorem integral_i2P2Ul_lowMarginal_eq_kernel :
    (∫ q in Ioi (0:ℝ), i2P2Ul_lowMarginal q) = ∫ t in Ioo (0:ℝ) 1, i2P2Ul_lowKernel t := by
  have he : i2P2Ul_lowMarginal = (Iio (1/4)).indicator i2P2Ul_lowMarginal := by
    funext q
    by_cases h : q ∈ Iio (1/4)
    · exact (indicator_of_mem h _).symm
    · rw [indicator_of_notMem h]
      exact i2P2Ul_low_zero (not_lt.mp h)
  conv_lhs => rw [he,setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  rw [← i2P2Ul_lowQ_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ ht => i2P2Ul_lowQ_deriv ht) i2P2Ul_lowQ_inj]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => i2P2Ul_low_density_eq ht

end QED.ThreeLoopD
