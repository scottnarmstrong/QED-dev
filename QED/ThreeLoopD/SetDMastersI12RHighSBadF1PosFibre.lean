/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadF1PosCov
public import QED.ThreeLoopD.SetDMastersI12RHighSBadF1PosPow
import QED.DimReg.BetaPrime
import QED.DimReg.BetaPrimeNested
import QED.ThreeLoopD.SetDMastersI12RHighPt

/-!
# Set (d), master I₁₂: transport of the subtracted positive Mellin kernel

Holding (x) fixed, (z=t/((1-x)(1-t)^2)) carries the half-line
to the unit interval. The Jacobian separates the (x) dependence.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The subtracted positive Mellin kernel before the change of scale. -/
@[expose] noncomputable def i12HSF1PosKernel (ε : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) ^ (-ε - 1) * (i12HSF1PosDensity ε p.1 p.2 - (p.2 : ℂ) ^ (-ε))

private noncomputable def i12HSF1PosZ (x t : ℝ) : ℝ :=
  t / ((1 - x) * (1 - t) ^ 2)

private noncomputable def i12HSF1PosJ (x t : ℝ) : ℝ :=
  (1 + t) / ((1 - x) * (1 - t) ^ 3)

private theorem i12HSF1PosZ_deriv {x t : ℝ} (hx : x < 1) (ht : t < 1) :
    HasDerivAt (i12HSF1PosZ x) (i12HSF1PosJ x t) t := by
  have ha := sub_pos.mpr hx
  have hb := sub_pos.mpr ht
  have hD : 0 < (1 - x) * (1 - t) ^ 2 := by positivity
  have d := (hasDerivAt_id t).div ((((hasDerivAt_id t).const_sub 1).pow 2).const_mul (1 - x))
    hD.ne'
  refine d.congr_deriv ?_
  unfold i12HSF1PosJ
  simp only [Pi.pow_apply, id_eq]
  field_simp
  ring

private theorem i12HSF1PosT_Z {x t : ℝ} (hx : x < 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSF1PosT (i12HSF1PosZ x t) x = t := by
  have ha := sub_pos.mpr hx
  have hb := sub_pos.mpr ht.2
  let v := t / (1 - t)
  have hv := div_pos ht.1 hb
  have he : i12HSF1PosZ x t * (1 - x) = v * (1 + v) := by
    unfold i12HSF1PosZ v
    field_simp
    ring
  have hV : 0 ≤ v * (1 + v) := by positivity
  let w := i12HSWofZ (v * (1 + v))
  have hw : 0 ≤ w := i12HSWofZ_nonneg hV
  have hW : w * (1 + w) = v * (1 + v) := i12HSWofZ_mul_one_add hV
  have hWV : w = v := by
    have e : (w - v) * (1 + w + v) = 0 := by linear_combination hW
    have hn : 1 + w + v ≠ 0 := by positivity
    rcases mul_eq_zero.mp e with H | H
    · linarith
    · exact (hn H).elim
  unfold i12HSF1PosT
  rw [he]
  change w / (1 + w) = t
  rw [hWV]
  have h₁ : 0 < 1 + v := by positivity
  unfold v at h₁ ⊢
  field_simp
  ring

private theorem i12HSF1PosZ_image {x : ℝ} (hx : x < 1) :
    i12HSF1PosZ x '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  have ha := sub_pos.mpr hx
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact div_pos ht.1 (mul_pos ha (sq_pos_of_pos (sub_pos.mpr ht.2)))
  · intro hz
    have hz' : 0 < z := hz
    let w := i12HSWofZ (z * (1 - x))
    have hc := mul_pos hz' ha
    have hw := i12HSWofZ_nonneg hc.le
    have he := i12HSWofZ_mul_one_add hc.le
    change w * (1 + w) = z * (1 - x) at he
    have hw' : 0 < w := by
      by_contra! h
      have hh : w = 0 := le_antisymm h hw
      rw [hh, zero_mul] at he
      exact hc.ne' he.symm
    have hp : 0 < 1 + w := by positivity
    refine ⟨w / (1 + w), ⟨div_pos hw' hp, (div_lt_one hp).2 (by linarith)⟩, ?_⟩
    unfold i12HSF1PosZ
    have h : 1 - w / (1 + w) = (1 + w)⁻¹ := by
      field_simp
      ring
    rw [h]
    field_simp
    linear_combination he

private theorem i12HSF1PosKernel_point (ε : ℂ) {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    |i12HSF1PosJ x t| • i12HSF1PosKernel ε (i12HSF1PosZ x t, x) =
      ((x : ℂ) ^ (-ε) * ((1 - x : ℝ) : ℂ) ^ ε) * i12HSF1PosPower ε t := by
  let a := 1 - x
  let b := 1 - t
  let c := 1 + t
  have ha : 0 < a := sub_pos.mpr hx.2
  have hb : 0 < b := sub_pos.mpr ht.2
  have hc : 0 < c := by have := ht.1; dsimp [c]; positivity
  have haC := ofReal_ne_zero.mpr ha.ne'
  have hbC := ofReal_ne_zero.mpr hb.ne'
  have hcC := ofReal_ne_zero.mpr hc.ne'
  have hJ : 0 < i12HSF1PosJ x t := by
    change 0 < c / (a * b ^ 3)
    positivity
  have hB (n : ℕ) (s : ℂ) : ((b ^ n : ℝ) : ℂ) ^ s = (b : ℂ) ^ ((n : ℂ) * s) := by
    rw [i12_cpow_lin (pow_pos hb n), i12_cpow_lin hb, Real.log_pow]
    push_cast
    ring_nf
  have hP : ((i12HSF1PosZ x t : ℝ) : ℂ) ^ (-ε - 1) =
      (t : ℂ) ^ (-ε - 1) * (a : ℂ) ^ (ε + 1) * (b : ℂ) ^ (2 * (ε + 1)) := by
    change ((t / (a * b ^ 2) : ℝ) : ℂ) ^ (-ε - 1) = _
    rw [div_eq_mul_inv, DimReg.cpow_ofReal_mul ht.1.le (by positivity),
      DimReg.ofReal_inv_cpow (mul_pos ha (pow_pos hb _)),
      DimReg.cpow_ofReal_mul ha.le (pow_nonneg hb.le _),
      show -(-ε - 1) = ε + 1 by ring, hB]
    push_cast
    ring
  have hA : (a : ℂ) ^ (ε + 1) = (a : ℂ) ^ ε * (a : ℂ) := by
    rw [cpow_add _ _ haC, cpow_one]
  have hQ : (b : ℂ) ^ (2 * (ε + 1)) = (b : ℂ) ^ (2 * ε - 1) * (b : ℂ) ^ 3 := by
    rw [show 2 * (ε + 1) = 2 * ε - 1 + 3 by ring, cpow_add _ _ hbC, cpow_ofNat]
  have hR : (b : ℂ) ^ (2 * ε - 1) * (b : ℂ) ^ (3 - 2 * ε) = (b : ℂ) ^ (2 : ℂ) := by
    rw [← cpow_add _ _ hbC]
    congr 1
    ring
  rw [abs_of_pos hJ, Complex.real_smul, i12HSF1PosKernel]
  dsimp only
  rw [hP, hA, hQ, i12HSF1PosDensity, i12HSF1PosT_Z hx.2 ht]
  change ((c / (a * b ^ 3) : ℝ) : ℂ) *
    ((_ * ((a : ℂ) ^ ε * (a : ℂ)) * ((b : ℂ) ^ (2 * ε - 1) * (b : ℂ) ^ 3)) *
      ((x : ℂ) ^ (-ε) * (b : ℂ) ^ (3 - 2 * ε) / (c : ℂ) - (x : ℂ) ^ (-ε))) = _
  rw [ofReal_div, ofReal_mul, ofReal_pow, i12HSF1PosPower]
  change _ = ((_ * (a : ℂ) ^ ε) *
    (_ * ((b : ℂ) ^ (2 : ℂ) - (b : ℂ) ^ (2 * ε - 1) * (c : ℂ))))
  rw [← hR]
  field_simp

/-- Transport of the subtracted fibre, preserving its integral and absolute integral. -/
theorem i12HSF1PosKernel_fibre (ε : ℂ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : IntegrableOn (i12HSF1PosPower ε) (Ioo 0 1)) :
    let C := (x : ℂ) ^ (-ε) * ((1 - x : ℝ) : ℂ) ^ ε
    IntegrableOn (fun z => i12HSF1PosKernel ε (z, x)) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), i12HSF1PosKernel ε (z, x)) =
      C * (∫ t in Ioo (0 : ℝ) 1, i12HSF1PosPower ε t) ∧
    (∫ z in Ioi (0 : ℝ), ‖i12HSF1PosKernel ε (z, x)‖) =
      ‖C‖ * (∫ t in Ioo (0 : ℝ) 1, ‖i12HSF1PosPower ε t‖) := by
  let f := i12HSF1PosZ x
  have hj : InjOn f (Ioo 0 1) := by
    intro t ht u hu e
    simpa only [f, i12HSF1PosT_Z hx.2 ht, i12HSF1PosT_Z hx.2 hu] using
      congrArg (fun z => i12HSF1PosT z x) e
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (i12HSF1PosJ x t) (Ioo 0 1) t :=
    fun t ht => (i12HSF1PosZ_deriv hx.2 ht.2).hasDerivWithinAt
  have he := fun t (ht : t ∈ Ioo (0 : ℝ) 1) => i12HSF1PosKernel_point ε hx ht
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [← i12HSF1PosZ_image hx.2,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hj]
    exact IntegrableOn.congr_fun (hi.const_mul _) (fun t ht => (he t ht).symm) measurableSet_Ioo
  · rw [← i12HSF1PosZ_image hx.2,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hj,
      setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul]
  · rw [← i12HSF1PosZ_image hx.2,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hj, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h := congrArg norm (he t ht)
    simpa only [norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul, norm_mul] using h

end QED.ThreeLoopD
