/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighElectron
public import QED.ThreeLoopD.SetDMastersI2P2UlHighAngular
import QED.ThreeLoopD.SetDMastersI2P2UlXi
import QED.ThreeLoopD.SetDMastersI2P1FXi

/-!
# Closed high-branch simplex integral

The rationalized shifted momentum in the electron logarithm depends
only on the simplex coordinate and the rationalizing parameter.
Its two simplex moments leave the three scalar angular weights.
-/

public section

open Set Real MeasureTheory QED.Polylog

namespace QED.ThreeLoopD

/-- The extra angular logarithm integrated on the high simplex. -/
@[expose] noncomputable def i2P2Ul_highD (t : ℝ) : ℝ :=
  2*π^2/3*log t-8*Li₃ t+4*log t*Li₂ t+log t^3/3+8*zeta3

private theorem i2P2Ul_rhoG_eq_high_g {t z : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo t 1) :
    i2P2Ul_rhoG (i2P2Ul_lambda t/i2P2Ul_lambda z) = i2P2Ul_high_g t z := by
  have ht' := sub_pos.mpr ht.2
  have hz0 := ht.1.trans hz.1
  have hz' := sub_pos.mpr hz.2
  have hp := sub_pos.mpr hz.1
  have hh : 0 < 1-t*z := by nlinarith [mul_pos ht.1 hz',ht.2]
  unfold i2P2Ul_rhoG i2P2Ul_lambda i2P2Ul_high_g
  rw [show 1-1/((1-t)^2/t/((1-z)^2/z)) = ((z-t)*(1-t*z))/((1-t)^2*z) by
    field_simp [ht.1.ne',hz0.ne',ht'.ne',hz'.ne']
    ring]
  rw [← inv_div, log_inv, neg_neg]

private theorem i2P2Ul_high_log_rho {t z : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo t 1) :
    2*log (i2P2Ul_lambda t/i2P2Ul_lambda z)-log z =
      2*(2*log (1-t)-log t)+log z-4*log (1-z) := by
  have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hz.1,hz.2⟩
  rw [log_div (i2P2Ul_lambda_pos ht).ne' (i2P2Ul_lambda_pos hz').ne']
  unfold i2P2Ul_lambda
  rw [log_div (pow_ne_zero 2 (sub_pos.mpr ht.2).ne') ht.1.ne',
    log_div (pow_ne_zero 2 (sub_pos.mpr hz.2).ne') hz'.1.ne', log_pow, log_pow]
  norm_num
  ring

private theorem i2P2Ul_high_xi_eval {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let lam0 := i2P2Ul_lambda t
    (∫ u in Ioo (0:ℝ) 1, i2P1FXiF lam0 u) = log t^2 ∧
    (∫ u in Ioo (0:ℝ) 1, i2P2Ul_xiF lam0 u) = i2P2Ul_highD t := by
  dsimp only
  have hp : 1-t ∈ Ico (0:ℝ) 1 := ⟨(sub_pos.mpr ht.2).le,by linarith [ht.1]⟩
  have h0 := i2P1FXi_value hp
  have h1 := integral_i2P2Ul_xi ⟨ht.1,ht.2.le⟩
  rw [show 1-(1-t) = t by ring] at h0
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h0 h1
  exact ⟨h0,h1⟩

private theorem i2P2Ul_highTrip_eq_xi {t z u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo t 1)
    (hu : u ∈ Ioo (0:ℝ) 1) :
    let ρ := i2P2Ul_lambda t/i2P2Ul_lambda z
    let G := i2P2Ul_rhoG ρ
    i2P2Ul_highTrip ρ u z =
      ((2*log ρ+2-log z)*G-G^2/2)/(2*ρ)*i2P1FXiF (i2P2Ul_lambda t) u+
        G/ρ*i2P2Ul_xiF (i2P2Ul_lambda t) u := by
  let lam := i2P2Ul_lambda
  let ρ := lam t/lam z
  let G := i2P2Ul_rhoG ρ
  let k := i2P2Ul_k u
  have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hz.1,hz.2⟩
  have hr : 0 < ρ := div_pos (i2P2Ul_lambda_pos ht) (i2P2Ul_lambda_pos hz')
  have hk : 0 < k := (i2P2Ul_k_mem hu).1
  have he : i2P2Ul_ell (k*ρ) z = log (1+lam t*k) := by
    unfold i2P2Ul_ell
    congr 1
    rw [mul_div_assoc]
    change 1+k*ρ*lam z = 1+lam t*k
    unfold ρ
    rw [mul_assoc, div_mul_cancel₀ _ (show lam z ≠ 0 from (i2P2Ul_lambda_pos hz').ne')]
    ring
  change i2P2Ul_ell (k*ρ) z/(2*(k*ρ))*((2*log (k*ρ)+2-log z)*G-G^2/2) = _
  rw [he, log_mul hk.ne' hr.ne']
  change log (1+lam t*k)/(2*(k*ρ))*((2*(log k+log ρ)+2-log z)*G-G^2/2) =
    ((2*log ρ+2-log z)*G-G^2/2)/(2*ρ)*(log (1+lam t*k)/k)+
      G/ρ*(log k*log (1+lam t*k)/k)
  field_simp [hr.ne',hk.ne']
  ring

/-- The signed high-branch kernel after integrating the simplex coordinate. -/
theorem i2P2Ul_highUAvg_eq {t z : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo t 1) :
    let ρ := i2P2Ul_lambda t/i2P2Ul_lambda z
    let g := i2P2Ul_high_g t z
    let c := 2*log (1-t)-log t
    i2P2Ul_highUAvg (ρ,z) =
      log t^2/2*((2*c+2+log z-4*log (1-z))*g-g^2/2)+i2P2Ul_highD t*g := by
  let ρ := i2P2Ul_lambda t/i2P2Ul_lambda z
  let G := i2P2Ul_rhoG ρ
  let g := i2P2Ul_high_g t z
  have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hz.1,hz.2⟩
  have hr : 0 < ρ := div_pos (i2P2Ul_lambda_pos ht) (i2P2Ul_lambda_pos hz')
  have hμ := (i2P2Ul_lambda_pos ht).le
  have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (i2P1FXi_intervalIntegrable hμ)
  have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (intervalIntegrable_i2P2Ul_xiF hμ)
  change ρ*(∫ u in Ioo (0:ℝ) 1, i2P2Ul_highTrip ρ u z) = _
  rw [setIntegral_congr_fun measurableSet_Ioo (fun _ hu => i2P2Ul_highTrip_eq_xi ht hz hu),
    integral_add (h0.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul]
  obtain ⟨e0,e1⟩ := i2P2Ul_high_xi_eval ht
  rw [e0,e1]
  change ρ*(((2*log ρ+2-log z)*G-G^2/2)/(2*ρ)*log t^2+G/ρ*i2P2Ul_highD t) = _
  have eG : G = g := i2P2Ul_rhoG_eq_high_g ht hz
  have eρ : 2*log ρ+2-log z = 2*(2*log (1-t)-log t)+2+log z-4*log (1-z) := by
    linarith only [i2P2Ul_high_log_rho ht hz]
  rw [eG,eρ]
  field_simp [hr.ne']
  ring

end QED.ThreeLoopD
