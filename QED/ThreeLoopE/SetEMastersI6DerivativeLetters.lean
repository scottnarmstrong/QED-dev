/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeWordAlgebra
public import QED.TwoLoop.UnitXCloseDilog
import QED.Polylog.ExtraIntegrals
import QED.Polylog.ParamHPL

/-!
# Logarithms and dilogarithms in the moving alphabet

The positive shifts in the scale variable give nonpositive poles after
its compactification. Two-letter words with an initial zero give the
dilogarithms needed for the evaluated moments.
-/

public section

open Set Real Filter Topology QED.Polylog QED.Polylog.HPL QED.TwoLoop.UnitXClose
  QED.Polylog.ParamHPL

namespace QED.ThreeLoopE

open I6MovingLetter (zero one negShare negInvShare)

theorem i6_movingHPL_zero_log (s t : ℝ) : i6MovingHPL s [zero] t = log t := by
  simp [i6MovingHPL, I6MovingLetter.fixed, AllZero]

theorem i6_movingHPL_negative_log {s t a : ℝ} {k : I6MovingLetter}
    (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a)
    (hk : k.fixed = Letter.negOne) (he : k.location s = -a) :
    i6MovingHPL s [k] t = log (1 + t / a) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => log (1 + x / a)) (k.kernel s x) x := by
    have H : 0 < 1 + x / a := by have := hx.1; positivity
    refine ((((hasDerivAt_id' x).div_const a).const_add 1).log H.ne').congr_deriv ?_
    unfold I6MovingLetter.kernel
    rw [he]
    have hx' := hx.1
    rw [show x - -a = a + x by ring]
    have hp : a + x ≠ 0 := (add_pos ha hx.1).ne'
    field_simp
  have hl : Tendsto (fun x : ℝ => log (1 + x / a)) (𝓝[>] 0) (𝓝 0) := by
    have H : ContinuousAt (fun x : ℝ => log (1 + x / a)) 0 :=
      (continuousAt_const.add (continuousAt_id.div_const a)).log (by simp)
    simpa only [zero_div, add_zero, log_one] using H.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one
    (fun x hx => by simpa only [i6MovingHPL, mul_one] using
      i6_movingHPL_hasDerivAt_argument hs hx k []) hd
    (i6_movingHPL_tendsto_argument_zero hs [k] (by simp [hk])) hl ht

theorem i6_movingHPL_negShare_log {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : i6MovingHPL s [negShare] t = log (1 + t / s) :=
  i6_movingHPL_negative_log hs ht hs.1 rfl rfl

theorem i6_movingHPL_negInvShare_log {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : i6MovingHPL s [negInvShare] t = log (1 + t * s) := by
  simpa only [div_inv_eq_mul] using
    i6_movingHPL_negative_log (k := negInvShare) hs ht (inv_pos.mpr hs.1) rfl rfl

/-- A negative pole preceded by zero represents a dilogarithm on the real negative axis. -/
theorem i6_movingHPL_negative_dilog {s t a : ℝ} {k : I6MovingLetter}
    (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a)
    (hk : k.fixed = Letter.negOne) (he : k.location s = -a) :
    i6MovingHPL s [zero,k] t = -dilogI (-t / a) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => -dilogI (-x / a))
        (zero.kernel s x * i6MovingHPL s [k] x) x := by
    have H : -x / a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hx.1) ha
    refine (((hasDerivAt_dilogI_of_ne (H.trans one_pos) H.ne).comp x
      (((hasDerivAt_id' x).neg).div_const a)).neg).congr_deriv ?_
    rw [i6_movingHPL_negative_log hs hx ha hk he]
    unfold I6MovingLetter.kernel I6MovingLetter.location
    rw [sub_zero, show 1 - -x / a = 1 + x / a by ring]
    have hx' := hx.1
    field_simp
  have hl : Tendsto (fun x : ℝ => -dilogI (-x / a)) (𝓝[>] 0) (𝓝 0) := by
    have H := (hasDerivAt_dilogI (show (0 : ℝ) < 1 by norm_num)).continuousAt
    have C : ContinuousAt (fun x : ℝ => -x / a) 0 := continuousAt_id.neg.div_const a
    have h : ContinuousAt (fun x : ℝ => dilogI (-x / a)) 0 :=
      H.comp_of_eq C (by simp)
    have hh : ContinuousAt (fun x : ℝ => -dilogI (-x / a)) 0 := h.neg
    simpa only [neg_zero, zero_div, dilogI_zero] using hh.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one
    (fun x hx => i6_movingHPL_hasDerivAt_argument hs hx zero [k]) hd
    (i6_movingHPL_tendsto_argument_zero hs [zero,k] (by
      simp only [List.map_cons, List.map_nil, hk]
      simp [I6MovingLetter.fixed])) hl ht

/-- A unit pole preceded by zero represents the negative of the dilogarithm. -/
theorem i6_movingHPL_unit_dilog {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : i6MovingHPL s [zero,one] t = -Li₂ t := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => -Li₂ x) (zero.kernel s x * i6MovingHPL s [one] x) x := by
    refine (hasDerivAt_Li₂' hx).neg.congr_deriv ?_
    rw [i6_movingHPL_one_log hs hx]
    simp [I6MovingLetter.kernel, I6MovingLetter.location, div_eq_mul_inv, mul_comm]
  have hl : Tendsto (fun x : ℝ => -Li₂ x) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto Li₂ (𝓝[>] (0 : ℝ)) (𝓝 (Li₂ 0)) :=
      (hasDerivAt_Li₂_zero.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    simpa using he.neg
  exact eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one
    (fun x hx => i6_movingHPL_hasDerivAt_argument hs hx zero [one]) hd
    (i6_movingHPL_tendsto_argument_zero hs [zero,one] (by simp [I6MovingLetter.fixed])) hl ht

theorem i6_movingReg_zetaTwo : i6MovingReg 1 [zero,one] = -(π ^ 2 / 6) := by
  have h : Tendsto (fun t => -Li₂ t) (𝓝[<] (1 : ℝ)) (𝓝 (-(π ^ 2 / 6))) := by
    have he := (continuousOn_Li₂ 1 (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num))
    have hm : Icc (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) Ioo_subset_Icc_self
    have hd := he.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hm))
    simpa only [Li₂_one] using hd.neg
  have hp := h.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (i6_movingHPL_unit_dilog ⟨one_pos,le_rfl⟩ ht).symm)
  simpa using (i6_moving_wordSum_limit_eq_reg ⟨one_pos,le_rfl⟩ [(1,[zero,one])]
    (by simpa [i6MovingWordSum] using hp)).symm

end QED.ThreeLoopE
