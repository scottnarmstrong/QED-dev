/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.Basic
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Dilogarithm identity for the constant period of the dotted set (e) master

The five-term identity applies on the square obtained after the two photon
integrations and the integration in the first massive parameter.
-/

public section

open Real Set QED.Polylog

namespace QED.ThreeLoopE

private noncomputable def i6AbelDifference (y x : ℝ) : ℝ :=
  Li₂ x + Li₂ y - Li₂ (x * y) - Li₂ (x * (1 - y) / (1 - x * y)) -
    Li₂ (y * (1 - x) / (1 - x * y)) -
      (log (1 - x) - log (1 - x * y)) * (log (1 - y) - log (1 - x * y))

private theorem i6_abel_hasDerivAt {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt (i6AbelDifference y) 0 x := by
  have hx0 := hx.1
  have hy0 := hy.1
  have hX : 0 < 1 - x := sub_pos.mpr hx.2
  have hY : 0 < 1 - y := sub_pos.mpr hy.2
  have hxy : x * y < 1 := (mul_lt_mul_of_pos_left hy.2 hx0).trans_le (by simpa using hx.2.le)
  have hW : 0 < 1 - x * y := sub_pos.mpr hxy
  have hV : x * (1 - y) / (1 - x * y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hW).2 (by linarith only [hx.2, mul_sub x 1 y, mul_one x])⟩
  have hT : y * (1 - x) / (1 - x * y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hW).2 (by nlinarith only [hy.2])⟩
  have hV' : 1 - x * (1 - y) / (1 - x * y) = (1 - x) / (1 - x * y) := by
    field_simp [hW.ne']
    ring
  have hT' : 1 - y * (1 - x) / (1 - x * y) = (1 - y) / (1 - x * y) := by
    calc
      _ = ((1 - x * y) - y * (1 - x)) / (1 - x * y) := by rw [sub_div, div_self hW.ne']
      _ = _ := by rw [show (1 - x * y) - y * (1 - x) = 1 - y by ring]
  have hId := hasDerivAt_id' x
  have hdX := hId.const_sub 1
  have hdXY := hId.mul_const y
  have hdW := hdXY.const_sub 1
  have hdV := (hId.mul_const (1 - y)).div hdW hW.ne'
  have hdT := (hdX.const_mul y).div hdW hW.ne'
  have h := ((((hasDerivAt_Li₂' hx).add_const (Li₂ y)).sub
    ((hasDerivAt_Li₂' (show x * y ∈ Ioo (0 : ℝ) 1 from ⟨by positivity, hxy⟩)).comp x hdXY)).sub
    ((hasDerivAt_Li₂' hV).comp x hdV)).sub ((hasDerivAt_Li₂' hT).comp x hdT)
  have hlogW := hdW.log hW.ne'
  have hprod := ((hdX.log hX.ne').sub hlogW).mul (hlogW.const_sub (log (1 - y)))
  have he := h.sub hprod
  have he' : HasDerivAt (i6AbelDifference y) _ x := he.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by unfold i6AbelDifference; simp [Function.comp_def])
  refine he'.congr_deriv ?_
  simp only [one_mul, Pi.sub_apply, hV', hT', log_div hX.ne' hW.ne',
    log_div hY.ne' hW.ne']
  field_simp
  ring

private theorem i6_abel_continuousOn {p y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : ContinuousOn (i6AbelDifference y) (Icc 0 p) := by
  have hy0 := hy.1
  have hY : 0 < 1 - y := sub_pos.mpr hy.2
  have hX (x : ℝ) (hx : x ∈ Icc (0 : ℝ) p) : 0 < 1 - x :=
    sub_pos.mpr (hx.2.trans_lt hp.2)
  have hxy (x : ℝ) (hx : x ∈ Icc (0 : ℝ) p) : x * y < 1 :=
    (mul_le_of_le_one_right hx.1 hy.2.le).trans_lt (hx.2.trans_lt hp.2)
  have hW (x : ℝ) (hx : x ∈ Icc (0 : ℝ) p) : 0 < 1 - x * y :=
    sub_pos.mpr (hxy x hx)
  have hWc : ContinuousOn (fun x : ℝ => 1 - x * y) (Icc 0 p) := by fun_prop
  have hcV : ContinuousOn (fun x : ℝ => x * (1 - y) / (1 - x * y)) (Icc 0 p) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => x * (1 - y)) (Icc 0 p)).div hWc
      (fun x hx => (hW x hx).ne')
  have hcT : ContinuousOn (fun x : ℝ => y * (1 - x) / (1 - x * y)) (Icc 0 p) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => y * (1 - x)) (Icc 0 p)).div hWc
      (fun x hx => (hW x hx).ne')
  have c1 : ContinuousOn (fun x : ℝ => Li₂ x) (Icc 0 p) :=
    continuousOn_Li₂.mono (Icc_subset_Icc (by norm_num) hp.2.le)
  have c2 : ContinuousOn (fun x : ℝ => Li₂ (x * y)) (Icc 0 p) := by
    apply continuousOn_Li₂.comp (by fun_prop)
    intro x hx
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (mul_nonneg hx.1 hy0.le), (hxy x hx).le⟩
  have c3 : ContinuousOn (fun x : ℝ => Li₂ (x * (1 - y) / (1 - x * y))) (Icc 0 p) := by
    apply continuousOn_Li₂.comp hcV
    intro x hx
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans
      (div_nonneg (mul_nonneg hx.1 hY.le) (hW x hx).le),
      (div_le_one (hW x hx)).2 (by nlinarith only [hx.2, hp.2])⟩
  have c4 : ContinuousOn (fun x : ℝ => Li₂ (y * (1 - x) / (1 - x * y))) (Icc 0 p) := by
    apply continuousOn_Li₂.comp hcT
    intro x hx
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans
      (div_nonneg (mul_nonneg hy0.le (hX x hx).le) (hW x hx).le),
      (div_le_one (hW x hx)).2 (by nlinarith only [hy.2])⟩
  have cX : ContinuousOn (fun x : ℝ => log (1 - x)) (Icc 0 p) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => 1 - x) (Icc 0 p)).log
      (fun x hx => (hX x hx).ne')
  have cW := hWc.log fun x hx => (hW x hx).ne'
  exact ((((c1.add continuousOn_const).sub c2).sub c3).sub c4).sub
    ((cX.sub cW).mul (continuousOn_const.sub cW))

/-- Abel's dilogarithm identity with real arguments in the unit interval. -/
theorem i6_dilog_abel {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    Li₂ x + Li₂ y = Li₂ (x * y) + Li₂ (x * (1 - y) / (1 - x * y)) +
      Li₂ (y * (1 - x) / (1 - x * y)) +
      (log (1 - x) - log (1 - x * y)) * (log (1 - y) - log (1 - x * y)) := by
  have h0 : i6AbelDifference y 0 = 0 := by
    simp [i6AbelDifference, Li₂_zero]
  obtain ⟨z, _, h⟩ :=
    exists_hasDerivAt_eq_slope (i6AbelDifference y) (fun _ => 0) hx.1 (i6_abel_continuousOn hx hy)
      (fun z hz => i6_abel_hasDerivAt ⟨hz.1, hz.2.trans hx.2⟩ hy)
  rw [h0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at h
  rcases h with h | h
  · unfold i6AbelDifference at h
    linarith only [h]
  · exact (hx.1.ne' h).elim

end QED.ThreeLoopE
