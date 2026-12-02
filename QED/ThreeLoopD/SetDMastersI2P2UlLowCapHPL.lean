/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowLogs
public import QED.ThreeLoopD.SetDMastersI2P2UlMovingAdjacent
public import QED.Polylog.Basic
import QED.Polylog.LiCalculus
import QED.Polylog.ExtraIntegrals
import QED.Polylog.ParamHPL

/-!
# Hyperlogarithm form of the residual lower dilogarithm

The logarithmic derivative of its argument is a signed sum of three
moving kernels. The argument tends to one at the left angular limit.
-/

public section

open Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopD

/-- Argument of the residual dilogarithm. -/
@[expose] noncomputable def i2P2Ul_lowCapArg (t v : ℝ) : ℝ :=
  i2P2Ul_lowQ t/(i2P2Ul_lowResidual t v+i2P2Ul_lowQ t)

/-- Difference of the residual logarithm and the two side logarithms. -/
@[expose] noncomputable def i2P2Ul_lowDiffWords (t : ℝ) : List (ℝ × List I2UlLetter) :=
  [(log (i2P2Ul_lowWidth t^2/i2P2Ul_lowL t)-log (i2P2Ul_lowQ t), []),
    (1,[.zero]), (1,[.one]), (-1,[.mid]), (-1,[.right])]

/-- Prefix operation on a linear combination of words. -/
@[expose] def i2P2Ul_movePrepend (a : I2UlLetter) (cs : List (ℝ × List I2UlLetter)) :
    List (ℝ × List I2UlLetter) := cs.map (fun c => (c.1,a::c.2))

private theorem i2P2Ul_lowQ_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < i2P2Ul_lowQ t := by
  obtain ⟨hl,hlr,_,_,hq⟩ := i2P2Ul_low_endpoints ht
  exact hq ▸ mul_pos hl (hl.trans hlr)

private theorem i2P2Ul_lowCap_mem {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_lowCapArg t v ∈ Ioo 0 1 := by
  have hq := i2P2Ul_lowQ_pos ht
  have hr := (i2P2Ul_low_affine_positive ht hv).2.2
  exact ⟨div_pos hq (add_pos hr hq), (div_lt_one (add_pos hr hq)).2 (lt_add_of_pos_left _ hr)⟩

private theorem i2P2Ul_lowCap_sum_factor {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_lowResidual t v+i2P2Ul_lowQ t = (1-i2P2Ul_lowU t v)*(1-i2P2Ul_lowP t v) := by
  have hu := (i2P2Ul_low_affine_positive ht hv).1
  have he : i2P2Ul_lowU t v*i2P2Ul_lowP t v = i2P2Ul_lowQ t :=
    mul_div_cancel₀ _ hu.ne'
  rw [← he]
  unfold i2P2Ul_lowResidual
  ring

private theorem i2P2Ul_lowCap_log_sum {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    log (i2P2Ul_lowResidual t v+i2P2Ul_lowQ t) =
      log (1-i2P2Ul_lowU t v)+log (1-i2P2Ul_lowP t v) := by
  obtain ⟨hu,hp,hR⟩ := i2P2Ul_low_affine_positive ht hv
  rw [i2P2Ul_lowCap_sum_factor ht hv,log_mul]
  · exact (sub_pos.mpr (by unfold i2P2Ul_lowResidual at hR; linarith)).ne'
  · exact (sub_pos.mpr (by unfold i2P2Ul_lowResidual at hR; linarith)).ne'

private theorem i2P2Ul_lowDiff_repr {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    log (1-i2P2Ul_lowCapArg t v) = i2P2Ul_moveComb (i2P2Ul_lowDiffWords t) t v := by
  have hq := i2P2Ul_lowQ_pos ht
  have hp := (i2P2Ul_low_affine_positive ht hv).2.2
  have hD := add_pos hp hq
  have he : 1-i2P2Ul_lowCapArg t v =
      i2P2Ul_lowResidual t v/(i2P2Ul_lowResidual t v+i2P2Ul_lowQ t) := by
    unfold i2P2Ul_lowCapArg
    field_simp [hD.ne']
    ring
  rw [he,log_div hp.ne' hD.ne',i2P2Ul_lowCap_log_sum ht hv]
  obtain ⟨_,e₁,e₂,e₃⟩ := i2P2Ul_low_affine_logs ht hv
  rw [e₁,e₂,e₃]
  have heQ : log (i2P2Ul_lowL t)+log (i2P2Ul_lowR t) = log (i2P2Ul_lowQ t) := by
    obtain ⟨hl,hlr,_,_,hq'⟩ := i2P2Ul_low_endpoints ht
    rw [← log_mul hl.ne' (hl.trans hlr).ne',hq']
  simp only [i2P2Ul_lowDiffWords,i2P2Ul_moveComb_cons,i2P2Ul_moveComb_nil,i2P2Ul_moveG_nil]
  rw [← heQ]
  ring

private theorem hasDerivAt_i2P2Ul_lowCapLog {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => log (i2P2Ul_lowCapArg t y))
      (i2P2Ul_moveKer .left t v-i2P2Ul_moveKer .mid t v-i2P2Ul_moveKer .right t v) v := by
  have hd := ((hasDerivAt_i2P2Ul_moveG_upper .left [] ht hv).sub
    (hasDerivAt_i2P2Ul_moveG_upper .mid [] ht hv)).sub
      (hasDerivAt_i2P2Ul_moveG_upper .right [] ht hv)
  simp only [i2P2Ul_moveG_nil,mul_one] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hv] with y hy
  have hq := i2P2Ul_lowQ_pos ht
  have hD := add_pos (i2P2Ul_low_affine_positive ht hy).2.2 hq
  unfold i2P2Ul_lowCapArg
  rw [log_div hq.ne' hD.ne',i2P2Ul_lowCap_log_sum ht hy]
  obtain ⟨_,e₁,e₂,_⟩ := i2P2Ul_low_affine_logs ht hy
  rw [e₁,e₂,← (i2P2Ul_low_endpoints ht).2.2.2.2,
    log_mul (i2P2Ul_low_endpoints ht).1.ne'
      ((i2P2Ul_low_endpoints ht).1.trans (i2P2Ul_low_endpoints ht).2.1).ne']
  simp only [Pi.sub_apply]
  ring

private theorem hasDerivAt_i2P2Ul_lowCapNeg {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => -Li₂ (i2P2Ul_lowCapArg t y))
      ((i2P2Ul_moveKer .left t v-i2P2Ul_moveKer .mid t v-i2P2Ul_moveKer .right t v)*
        i2P2Ul_moveComb (i2P2Ul_lowDiffWords t) t v) v := by
  let q := i2P2Ul_lowQ t
  let f := i2P2Ul_lowCapArg t
  have hq := i2P2Ul_lowQ_pos ht
  have hp := i2P2Ul_lowCap_mem ht hv
  have hR := add_pos (i2P2Ul_low_affine_positive ht hv).2.2 hq
  have hu := (i2P2Ul_low_affine_positive ht hv).1
  have du := ((hasDerivAt_id' v).const_mul (i2P2Ul_lowWidth t)).const_add (i2P2Ul_lowL t)
  have dp := (hasDerivAt_const v q).div du hu.ne'
  have dd := ((du.const_sub 1).sub dp).add_const q
  have dx := (hasDerivAt_const v q).div dd hR.ne'
  have hx : DifferentiableAt ℝ f v := dx.differentiableAt
  have hLog := hx.hasDerivAt.log hp.1.ne'
  have hder := hLog.unique (hasDerivAt_i2P2Ul_lowCapLog ht hv)
  have h := (hasDerivAt_Li_two_comp hx.hasDerivAt
    (by rw [abs_of_pos hp.1]; exact hp.2) hp.1.ne').neg
  simp only [Li_two] at h
  refine h.congr_deriv ?_
  change -(-log (1-f v)*(deriv f v/f v)) = _
  rw [hder,show log (1-f v) = _ from i2P2Ul_lowDiff_repr ht hv]
  ring

private theorem tendsto_i2P2Ul_lowCap_zero {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun v => -Li₂ (i2P2Ul_lowCapArg t v)) (𝓝[>] 0) (𝓝 (-(π^2/6))) := by
  let q := i2P2Ul_lowQ t
  let l := i2P2Ul_lowL t
  let r := i2P2Ul_lowR t
  obtain ⟨hl,_,_,hs,hq⟩ := i2P2Ul_low_endpoints ht
  have hq0 := i2P2Ul_lowQ_pos ht
  have hu : i2P2Ul_lowU t 0 = l := by simp [i2P2Ul_lowU,l]
  have hp : i2P2Ul_lowP t 0 = r := by
    rw [i2P2Ul_lowP,hu,← hq,mul_div_cancel_left₀ _ hl.ne']
  have hr : i2P2Ul_lowResidual t 0 = 0 := by
    unfold i2P2Ul_lowResidual
    rw [hu,hp]
    linarith
  have hcU : ContinuousAt (i2P2Ul_lowU t) 0 := by unfold i2P2Ul_lowU; fun_prop
  have hcP : ContinuousAt (i2P2Ul_lowP t) 0 :=
    continuousAt_const.div hcU (hu.symm ▸ hl.ne')
  have hcR : ContinuousAt (i2P2Ul_lowResidual t) 0 :=
    (continuousAt_const.sub hcU).sub hcP
  have hc : ContinuousAt (i2P2Ul_lowCapArg t) 0 :=
    continuousAt_const.div (hcR.add continuousAt_const)
      (by change i2P2Ul_lowResidual t 0+q ≠ 0; rw [hr,zero_add]; exact hq0.ne')
  have h₀ : i2P2Ul_lowCapArg t 0 = 1 := by
    rw [i2P2Ul_lowCapArg,hr,zero_add,div_self hq0.ne']
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [h₀] at h
  refine (tendsto_Li₂_one_left.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h ?_)).neg
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
  exact (i2P2Ul_lowCap_mem ht hv).2

private theorem tendsto_i2P2Ul_movePrepend_zero {a : I2UlLetter} (ha : a ≠ .zero)
    (cs : List (ℝ × List I2UlLetter)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun v => i2P2Ul_moveComb (i2P2Ul_movePrepend a cs) t v) (𝓝[>] 0) (𝓝 0) := by
  induction cs with
  | nil => exact tendsto_const_nhds
  | cons c cs ih =>
    have hZ : i2P2Ul_moveZero (a::c.2) = false := by simp [i2P2Ul_moveZero,ha]
    simpa only [i2P2Ul_movePrepend,List.map_cons,i2P2Ul_moveComb_cons,mul_zero,zero_add] using
      ((tendsto_i2P2Ul_moveG_zero hZ ht).const_mul c.1).add ih

/-- Hyperlogarithmic representation of the residual lower dilogarithm. -/
theorem i2P2Ul_lowCap_eq_words {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    let cs := i2P2Ul_lowDiffWords t
    (-Li₂ (i2P2Ul_lowCapArg t v)) =
      -(π^2/6)+i2P2Ul_moveComb (i2P2Ul_movePrepend .left cs) t v-
        i2P2Ul_moveComb (i2P2Ul_movePrepend .mid cs) t v-
          i2P2Ul_moveComb (i2P2Ul_movePrepend .right cs) t v := by
  let cs := i2P2Ul_lowDiffWords t
  let F (y : ℝ) := -(π^2/6)+i2P2Ul_moveComb (i2P2Ul_movePrepend .left cs) t y-
    i2P2Ul_moveComb (i2P2Ul_movePrepend .mid cs) t y-
      i2P2Ul_moveComb (i2P2Ul_movePrepend .right cs) t y
  have hF (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : HasDerivAt F
      ((i2P2Ul_moveKer .left t y-i2P2Ul_moveKer .mid t y-i2P2Ul_moveKer .right t y)*
        i2P2Ul_moveComb cs t y) y := by
    have d := (((hasDerivAt_i2P2Ul_moveComb_prepend .left cs ht hy).const_add (-(π^2/6))).sub
      (hasDerivAt_i2P2Ul_moveComb_prepend .mid cs ht hy)).sub
        (hasDerivAt_i2P2Ul_moveComb_prepend .right cs ht hy)
    exact d.congr_deriv (by ring)
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (-(π^2/6))) := by
    have h := ((((tendsto_i2P2Ul_movePrepend_zero (a := .left) (by decide) cs ht).const_add
      (-(π^2/6))).sub (tendsto_i2P2Ul_movePrepend_zero (a := .mid) (by decide) cs ht)).sub
        (tendsto_i2P2Ul_movePrepend_zero (a := .right) (by decide) cs ht))
    simpa only [F,Pi.sub_apply,add_zero,sub_zero] using h
  exact QED.Polylog.ParamHPL.eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one
    (fun _ hy => hasDerivAt_i2P2Ul_lowCapNeg ht hy) hF (tendsto_i2P2Ul_lowCap_zero ht) hlim hv

end QED.ThreeLoopD
