/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowMarginal
public import QED.ThreeLoopD.SetDMastersI2P2UlMovingKernel
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Affine normalization of the low angular interval

The affine coordinate sends the two threshold roots to zero and one.
The three remaining affine factors have their zeros at the moving
poles of the angular hyperlogarithm.
-/

public section

open Set Real MeasureTheory

namespace QED.ThreeLoopD

/-- Width of the low angular interval. -/
@[expose] noncomputable def i2P2Ul_lowWidth (t : ℝ) : ℝ := i2P2Ul_lowR t-i2P2Ul_lowL t

/-- Original coordinate as a function of the normalized low angular coordinate. -/
@[expose] noncomputable def i2P2Ul_lowU (t v : ℝ) : ℝ :=
  i2P2Ul_lowL t+i2P2Ul_lowWidth t*v

/-- Reciprocal coordinate in the normalized low angular interval. -/
@[expose] noncomputable def i2P2Ul_lowP (t v : ℝ) : ℝ := i2P2Ul_lowQ t/i2P2Ul_lowU t v

/-- Residual simplex length in the normalized low angular interval. -/
@[expose] noncomputable def i2P2Ul_lowResidual (t v : ℝ) : ℝ :=
  1-i2P2Ul_lowU t v-i2P2Ul_lowP t v

theorem i2P2Ul_lowWidth_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < i2P2Ul_lowWidth t :=
  sub_pos.mpr (i2P2Ul_low_endpoints ht).2.1

theorem i2P2Ul_lowU_mem {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_lowU t v ∈ Ioo (i2P2Ul_lowL t) (i2P2Ul_lowR t) := by
  have hd := i2P2Ul_lowWidth_pos ht
  change _ ∧ _
  constructor
  · exact lt_add_of_pos_right _ (mul_pos hd hv.1)
  · change i2P2Ul_lowL t+i2P2Ul_lowWidth t*v < i2P2Ul_lowR t
    have h := mul_lt_mul_of_pos_left hv.2 hd
    unfold i2P2Ul_lowWidth at h ⊢
    linarith

theorem i2P2Ul_low_affine_positive {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    let u := i2P2Ul_lowU t v
    let p := i2P2Ul_lowP t v
    0 < u ∧ 0 < p ∧ 0 < i2P2Ul_lowResidual t v := by
  obtain ⟨hl,hlr,_,_,hq⟩ := i2P2Ul_low_endpoints ht
  have hu := i2P2Ul_lowU_mem ht hv
  have hU := hl.trans hu.1
  have hQ : 0 < i2P2Ul_lowQ t := hq ▸ mul_pos hl (hl.trans hlr)
  have he : i2P2Ul_lowU t v ∈ i2P2Ul_lowSet (i2P2Ul_lowQ t) :=
    (i2P2Ul_lowSet_eq ht).symm ▸ hu
  exact ⟨hU,div_pos hQ hU,sub_pos.mpr ((div_lt_iff₀ hU).2 (by simpa [mul_comm] using he.2))⟩

private theorem i2P2Ul_affine_poles {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let l := i2P2Ul_lowL t
    let r := i2P2Ul_lowR t
    let q := i2P2Ul_lowQ t
    let d := i2P2Ul_lowWidth t
    i2P2Ul_letter .left t = -l/d ∧ i2P2Ul_letter .mid t = (q-l)/d ∧
      i2P2Ul_letter .right t = r/d := by
  have h := sub_pos.mpr ht.2
  have h' : 0 < 1+t := by linarith [ht.1]
  have hd := i2P2Ul_lowWidth_pos ht
  have he : i2P2Ul_lowWidth t = (1-t)/(1+t) := by
    unfold i2P2Ul_lowWidth i2P2Ul_lowL i2P2Ul_lowR
    rw [sub_div]
  dsimp only
  rw [he]
  simp only [i2P2Ul_letter,i2P2Ul_lowL,i2P2Ul_lowR,i2P2Ul_lowQ]
  constructor
  · field_simp [h.ne',h'.ne']
  · constructor <;> (field_simp [h.ne',h'.ne']; try ring)

theorem i2P2Ul_lowU_factor {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    i2P2Ul_lowU t v = i2P2Ul_lowWidth t*(v-i2P2Ul_letter .left t) := by
  have h := (i2P2Ul_affine_poles ht).1
  rw [i2P2Ul_lowU,h]
  field_simp [(i2P2Ul_lowWidth_pos ht).ne']
  ring

theorem i2P2Ul_low_affine_factors {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (v : ℝ)
    (hu : i2P2Ul_lowU t v ≠ 0) :
    let l := i2P2Ul_lowL t
    let r := i2P2Ul_lowR t
    let d := i2P2Ul_lowWidth t
    let a := i2P2Ul_letter .left t
    let b := i2P2Ul_letter .mid t
    let c := i2P2Ul_letter .right t
    let u := i2P2Ul_lowU t v
    let p := i2P2Ul_lowP t v
    u = l*(1-v/a) ∧ 1-u = r*(1-v/c) ∧ 1-p = l*(1-v/b)/(1-v/a) ∧
      i2P2Ul_lowResidual t v = (d^2/l)*v*(1-v)/(1-v/a) := by
  let l := i2P2Ul_lowL t
  let r := i2P2Ul_lowR t
  let q := i2P2Ul_lowQ t
  let d := i2P2Ul_lowWidth t
  let u := i2P2Ul_lowU t v
  obtain ⟨hl,hlr,hr,hs,hq⟩ := i2P2Ul_low_endpoints ht
  obtain ⟨ha,hb,hc⟩ := i2P2Ul_affine_poles ht
  change l+r = 1 at hs
  change l*r = q at hq
  change i2P2Ul_letter .left t = -l/d at ha
  change i2P2Ul_letter .mid t = (q-l)/d at hb
  change i2P2Ul_letter .right t = r/d at hc
  change u ≠ 0 at hu
  change 0 < l at hl
  have hd : 0 < d := i2P2Ul_lowWidth_pos ht
  have hR : 0 < r := hl.trans hlr
  have eu : u = l+d*v := rfl
  have ew : d = r-l := rfl
  have hql : q-l = -l^2 := by rw [← hq]; nlinarith [congrArg (fun x : ℝ => l*x) hs]
  dsimp only
  have eU : u = l*(1-v/i2P2Ul_letter .left t) := by
    rw [ha,eu]
    field_simp [hl.ne',hd.ne']
    ring
  have eB : 1-u = r*(1-v/i2P2Ul_letter .right t) := by
    rw [hc,eu]
    field_simp [hR.ne',hd.ne']
    linarith
  have eP : 1-i2P2Ul_lowP t v = l*(1-v/i2P2Ul_letter .mid t)/(1-v/i2P2Ul_letter .left t) := by
    have eA : 1-v/i2P2Ul_letter .left t = u/l := by rw [eU]; field_simp [hl.ne']
    have em : l*(1-v/i2P2Ul_letter .mid t) = (u-q)/l := by
      rw [hb,hql,eu,← hq]
      field_simp [hl.ne',hd.ne']
      linear_combination l*hs
    rw [eA,em,i2P2Ul_lowP,div_div_div_cancel_right₀ hl.ne']
    rw [sub_div,div_self hu]
  have eR : i2P2Ul_lowResidual t v = (d^2/l)*v*(1-v)/(1-v/i2P2Ul_letter .left t) := by
    have eA : 1-v/i2P2Ul_letter .left t = u/l := by rw [eU]; field_simp [hl.ne']
    unfold i2P2Ul_lowResidual i2P2Ul_lowP
    change 1-u-q/u = _
    rw [eA,← hq]
    field_simp [hl.ne',hu]
    rw [eu,ew]
    nlinarith [congrArg (fun x : ℝ => x*(l+(r-l)*v)) hs]
  exact ⟨eU,eB,eP,eR⟩

/-- Affine substitution in the lower angular integral. -/
theorem i2P2Ul_lowF_affine {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_lowF t = ∫ v in Ioo (0:ℝ) 1, i2P2Ul_moveKer .left t v*
      i2P2Ul_lowWeightLog (i2P2Ul_lowU t v) (i2P2Ul_lowP t v) := by
  let l := i2P2Ul_lowL t
  let r := i2P2Ul_lowR t
  let d := i2P2Ul_lowWidth t
  have hd : 0 < d := i2P2Ul_lowWidth_pos ht
  have e : d = r-l := rfl
  have himg : (i2P2Ul_lowU t) '' Ioo 0 1 = Ioo l r := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact i2P2Ul_lowU_mem ht hv
    · intro hx
      have hh : (x-l)/d < 1 := (div_lt_one hd).2 (by linarith [hx.2])
      refine ⟨(x-l)/d,⟨div_pos (sub_pos.mpr hx.1) hd,hh⟩,?_⟩
      change l+d*((x-l)/d) = x
      rw [mul_div_cancel₀ _ hd.ne',add_sub_cancel]
  have hder (v : ℝ) : HasDerivWithinAt (i2P2Ul_lowU t) d (Ioo 0 1) v := by
    change HasDerivWithinAt (fun x => l+d*x) d (Ioo 0 1) v
    have h := ((hasDerivAt_id' v).const_mul d).const_add l
    simpa only [one_mul,mul_one] using h.hasDerivWithinAt (s := Ioo 0 1)
  have hinj : InjOn (i2P2Ul_lowU t) (Ioo 0 1) := by
    intro x hx y hy h
    change l+d*x = l+d*y at h
    exact mul_left_cancel₀ hd.ne' (add_left_cancel h)
  rw [i2P2Ul_lowF, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun v _ => hder v) hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have h := i2P2Ul_lowU_factor ht v
  rw [abs_of_pos hd,smul_eq_mul]
  change d*(i2P2Ul_lowWeightLog (i2P2Ul_lowU t v) (i2P2Ul_lowP t v)/i2P2Ul_lowU t v) = _
  rw [show d*(i2P2Ul_lowWeightLog (i2P2Ul_lowU t v) (i2P2Ul_lowP t v)/i2P2Ul_lowU t v) =
    (d/i2P2Ul_lowU t v)*i2P2Ul_lowWeightLog (i2P2Ul_lowU t v) (i2P2Ul_lowP t v) by ring]
  congr 1
  rw [h,i2P2Ul_moveKer,div_mul_eq_div_div,div_self hd.ne',one_div]

end QED.ThreeLoopD
