/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighBounds
import QED.Polylog.ParamHPLLog
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute integrability in the three high-branch variables

After scaling the shifted photon coordinate, a separated product
bounds the signed kernel in the photon, simplex and electron coordinates.
-/

public section

open Set Real MeasureTheory

namespace QED.ThreeLoopD

/-- The angular quadratic in the high branch. -/
@[expose] def i2P2Ul_k (u : ℝ) : ℝ := u*(1-u)

theorem i2P2Ul_k_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : i2P2Ul_k u ∈ Ioo 0 1 := by
  refine ⟨mul_pos hu.1 (sub_pos.mpr hu.2),?_⟩
  have hn := mul_le_of_le_one_right hu.1.le (by linarith [hu.1] : 1-u ≤ 1)
  exact hn.trans_lt hu.2

/-- Signed integrand after the photon scaling and the simplex reflection. -/
@[expose] noncomputable def i2P2Ul_highTrip (ρ u z : ℝ) : ℝ :=
  let q := i2P2Ul_k u*ρ
  let G := i2P2Ul_rhoG ρ
  i2P2Ul_ell q z/(2*q)*((2*log q+2-log z)*G-G^2/2)

theorem measurable_i2P2Ul_highTrip :
    Measurable (fun p : ℝ × (ℝ × ℝ) => i2P2Ul_highTrip p.1 p.2.1 p.2.2) := by
  unfold i2P2Ul_highTrip i2P2Ul_k i2P2Ul_rhoG i2P2Ul_ell
  fun_prop

private noncomputable def highRootLog (z : ℝ) : ℝ :=
  z^(-(1/2):ℝ)*(1+|log z|)

private theorem highRootLog_nonneg {z : ℝ} (h : 0 < z) : 0 ≤ highRootLog z := by
  unfold highRootLog
  positivity

private theorem i2P2Ul_rootLog_bound : ∃ C ≥ 0, ∀ z ∈ Ioo (0 : ℝ) 1,
    highRootLog z ≤ C*z^(-(3/4):ℝ) := by
  obtain ⟨A,hA,h⟩ := QED.Polylog.ParamHPL.abs_log_le_rpow
    (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨1+A,by linarith,fun z hz => ?_⟩
  have h1 := one_le_rpow_of_pos_of_le_one_of_nonpos hz.1 hz.2.le
    (show (-(1/4):ℝ) ≤ 0 by norm_num)
  unfold highRootLog
  calc
    _ ≤ z^(-(1/2):ℝ)*((1+A)*z^(-(1/4):ℝ)) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith [h z hz]) (rpow_nonneg hz.1.le _)
    _ = _ := by
      rw [mul_left_comm, ← rpow_add hz.1]
      norm_num

private theorem integrableOn_i2P2Ul_rootLog : IntegrableOn highRootLog (Ioo 0 1) := by
  obtain ⟨C,_,hb⟩ := i2P2Ul_rootLog_bound
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : -1 < (-(3/4):ℝ)))
  have hm : Measurable highRootLog := by unfold highRootLog; fun_prop
  refine (hi.const_mul C).mono' hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun z hz => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (highRootLog_nonneg hz.1)]
  exact hb z hz

private theorem integrableOn_i2P2Ul_rootK :
    IntegrableOn (fun u => highRootLog (i2P2Ul_k u)) (Ioo 0 1) := by
  obtain ⟨C,hC,hb⟩ := i2P2Ul_rootLog_bound
  let e : ℝ := -(3/4)
  have he : -1 < e := by norm_num [e]
  have hi : IntervalIntegrable (fun u : ℝ => u^e) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' he
  have hj : IntervalIntegrable (fun u : ℝ => (1-u)^e) volume 0 1 := by
    simpa using (hi.comp_sub_left 1).symm
  have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (hi.add hj)
  have hm : Measurable (fun u => highRootLog (i2P2Ul_k u)) := by
    unfold highRootLog i2P2Ul_k
    fun_prop
  refine (hI.const_mul (2*C)).mono' hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu => ?_))
  have hk := i2P2Ul_k_mem hu
  rw [Real.norm_eq_abs, abs_of_nonneg (highRootLog_nonneg hk.1)]
  have hu' := sub_pos.mpr hu.2
  have hc : (1/2 : ℝ)^e ≤ 2 := by
    simpa [e, inv_rpow, rpow_neg (by norm_num : (0:ℝ) ≤ 2)] using
      (rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show (3/4:ℝ) ≤ 1 by norm_num))
  have hkm : (i2P2Ul_k u)^e ≤ 2*(u^e+(1-u)^e) := by
    rw [i2P2Ul_k, mul_rpow hu.1.le hu'.le]
    rcases le_total u (1/2) with h | h
    · have h' : (1/2:ℝ) ≤ 1-u := by linarith
      have hh := (rpow_le_rpow_of_nonpos (by norm_num) h'
        (show e ≤ 0 by norm_num [e])).trans hc
      grw [hh]
      nlinarith [rpow_nonneg hu'.le e]
      exact rpow_nonneg hu.1.le e
    · have hh := (rpow_le_rpow_of_nonpos (by norm_num) h
        (show e ≤ 0 by norm_num [e])).trans hc
      grw [hh]
      nlinarith [rpow_nonneg hu.1.le e]
  exact (hb _ hk).trans ((mul_le_mul_of_nonneg_left hkm hC).trans_eq (by ring))

private theorem i2P2Ul_highTrip_bound {ρ u z : ℝ} (hρ : ρ ∈ Ioi (1 : ℝ))
    (hu : u ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    |i2P2Ul_highTrip ρ u z| ≤
      (2*i2P2Ul_rhoBound ρ)*(highRootLog (i2P2Ul_k u)*highRootLog z) := by
  let k := i2P2Ul_k u
  let q := k*ρ
  let G := i2P2Ul_rhoG ρ
  have hk := (i2P2Ul_k_mem hu).1
  have hr := one_pos.trans hρ.out
  have hq : 0 < q := mul_pos hk hr
  have hG : 0 ≤ G := i2P2Ul_rhoG_nonneg hρ.out
  have hl := log_nonneg hρ.out.le
  let A := (1+|log k|)*(1+log ρ)*(1+|log z|)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hX : |2*log q+2-log z| ≤ 2*A := by
    dsimp only [q,A]
    rw [log_mul hk.ne' hr.ne', show 2*(log k+log ρ)+2-log z =
      2*log k+(2*log ρ+(2+-log z)) by ring]
    calc
      _ ≤ |2*log k|+(|2*log ρ|+(|(2:ℝ)|+|-log z|)) := by
        exact (abs_add_le ..).trans (add_le_add (le_refl _)
          ((abs_add_le ..).trans (add_le_add (le_refl _) (abs_add_le ..))))
      _ = 2*|log k|+2*log ρ+2+|log z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_neg, abs_of_pos two_pos]
        ring
      _ ≤ _ := by
        nlinarith [abs_nonneg (log k), abs_nonneg (log z),
          mul_nonneg (abs_nonneg (log k)) hl, mul_nonneg (abs_nonneg (log z)) hl,
          mul_nonneg (abs_nonneg (log k)) (abs_nonneg (log z)),
          mul_nonneg (mul_nonneg (abs_nonneg (log k)) hl) (abs_nonneg (log z))]
  obtain ⟨he,he'⟩ := i2P2Ul_ell_le_sqrt hq hz
  have hdiv : i2P2Ul_ell q z/(2*q) ≤ q^(-(1/2):ℝ)*z^(-(1/2):ℝ) := by
    calc
      _ ≤ (2*sqrt (q/z))/(2*q) := div_le_div_of_nonneg_right he' (by positivity)
      _ = _ := by
        rw [sqrt_eq_rpow, div_rpow hq.le hz.1.le, rpow_neg hz.1.le]
        rw [show (2*(q^(1/2:ℝ)/(z^(1/2:ℝ))))/(2*q) =
          (q^(1/2:ℝ)*q⁻¹)*(z^(1/2:ℝ))⁻¹ by ring]
        rw [← rpow_neg_one, ← rpow_add hq]
        norm_num
  have hbr : |(2*log q+2-log z)*G-G^2/2| ≤ 2*A*(G+G^2) := by
    rw [sub_eq_add_neg]
    calc
      _ ≤ |(2*log q+2-log z)*G|+|-(G^2/2)| := abs_add_le ..
      _ = |2*log q+2-log z| *G+G^2/2 := by
        rw [abs_mul, abs_of_nonneg hG, abs_neg, abs_of_nonneg (by positivity : 0 ≤ G^2/2)]
      _ ≤ _ := by
        have h1 : 1 ≤ A := by
          unfold A
          apply one_le_mul_of_one_le_of_one_le
          · apply one_le_mul_of_one_le_of_one_le <;> linarith [abs_nonneg (log k)]
          · linarith [abs_nonneg (log z)]
        nlinarith [mul_le_mul_of_nonneg_right hX hG,
          mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg G)]
  change |i2P2Ul_ell q z/(2*q)*((2*log q+2-log z)*G-G^2/2)| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ i2P2Ul_ell q z/(2*q))]
  refine (mul_le_mul hdiv hbr (abs_nonneg _)
    (mul_nonneg (rpow_nonneg hq.le _) (rpow_nonneg hz.1.le _))).trans_eq ?_
  unfold i2P2Ul_rhoBound highRootLog
  change (q^(-(1/2):ℝ)*z^(-(1/2):ℝ))*(2*A*(G+G^2)) =
    (2*(ρ^(-(1/2):ℝ)*(1+log ρ)*(G+G^2)))*
      ((k^(-(1/2):ℝ)*(1+|log k|))*(z^(-(1/2):ℝ)*(1+|log z|)))
  rw [show q^(-(1/2):ℝ) = k^(-(1/2):ℝ)*ρ^(-(1/2):ℝ) from mul_rpow hk.le hr.le]
  dsimp only [A]
  ring

/-- The signed high branch on the product of the three coordinate measures. -/
theorem integrable_i2P2Ul_highTrip :
    Integrable (fun p : ℝ × (ℝ × ℝ) => i2P2Ul_highTrip p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioi 1)).prod
        ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1)))) := by
  have h := (integrableOn_i2P2Ul_rhoBound.const_mul 2).mul_prod
    (integrableOn_i2P2Ul_rootK.mul_prod integrableOn_i2P2Ul_rootLog)
  refine h.mono' measurable_i2P2Ul_highTrip.aestronglyMeasurable ?_
  have hI : MeasurableSet (Ioo (0:ℝ) 1) := measurableSet_Ioo
  have hJ : MeasurableSet (Ioi (1:ℝ)) := measurableSet_Ioi
  rw [Measure.prod_restrict (s := Ioo (0:ℝ) 1), Measure.prod_restrict]
  refine (ae_restrict_iff' (hJ.prod (hI.prod hI))).2 (ae_of_all _ fun p hp => ?_)
  rw [Real.norm_eq_abs]
  exact i2P2Ul_highTrip_bound hp.1 hp.2.1 hp.2.2

end QED.ThreeLoopD
