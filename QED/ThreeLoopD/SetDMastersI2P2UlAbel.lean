/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.LiN
import QED.Polylog.LiCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Five-term dilogarithm identity for the mixed moment

The reflected lower cap gives two dilogarithms. Abel's identity changes
their arguments to the simplex coordinates and one symmetric argument.
All arguments of the real series are in its interval of convergence.
-/

public section

open Set Real QED.Polylog

namespace QED.ThreeLoopD

private noncomputable def abelA (x y : ℝ) : ℝ := (1-x)/(1-x*y)
private noncomputable def abelB (x y : ℝ) : ℝ := (1-y)/(1-x*y)

private theorem abel_domain {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < 1-x*y ∧ 0 < abelA x y ∧ 0 < abelB x y ∧
    1-x*abelB x y = abelA x y ∧ 1-y*abelA x y = abelB x y := by
  have hd : 0 < 1-x*y := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hy.2.le), hx.2]
  have hA := div_pos (sub_pos.mpr hx.2) hd
  have hB := div_pos (sub_pos.mpr hy.2) hd
  refine ⟨hd,hA,hB,?_,?_⟩ <;> unfold abelA abelB <;>
    field_simp [hd.ne', mul_comm y x ▸ hd.ne'] <;> ring

private noncomputable def abelDiff (y x : ℝ) : ℝ :=
  Li 2 x+Li 2 y-Li 2 (x*y)-Li 2 (x*abelB x y)-Li 2 (y*abelA x y)-
    log (abelA x y)*log (abelB x y)

private theorem hasDerivAt_abelDiff {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt (abelDiff y) 0 x := by
  obtain ⟨hd,hA,hB,eA,eB⟩ := abel_domain ⟨hx.1.le,hx.2⟩ hy
  have hm := sub_pos.mpr hx.2
  have hn := sub_pos.mpr hy.2
  have dx := hasDerivAt_id' x
  have dd := (dx.mul_const y).const_sub 1
  have da : HasDerivAt (fun z => abelA z y)
      (abelA x y*(-1/(1-x)+y/(1-x*y))) x := by
    refine ((dx.const_sub 1).div dd hd.ne').congr_deriv ?_
    unfold abelA
    field_simp [hd.ne', hm.ne']
    ring
  have db : HasDerivAt (fun z => abelB z y) (abelB x y*(y/(1-x*y))) x := by
    refine ((hasDerivAt_const x (1-y)).div dd hd.ne').congr_deriv ?_
    unfold abelB
    field_simp [hd.ne']
    ring
  have hxy := mul_pos hx.1 hy.1
  have hxb := mul_pos hx.1 hB
  have hya := mul_pos hy.1 hA
  have d0 := hasDerivAt_Li_two_comp dx (abs_lt.2 ⟨by linarith [hx.1],hx.2⟩) hx.1.ne'
  have d1 := hasDerivAt_Li_two_comp (dx.mul_const y)
    (abs_lt.2 ⟨by linarith, by linarith⟩) hxy.ne'
  have d2 := hasDerivAt_Li_two_comp (dx.mul db)
    (show |x*abelB x y| < 1 from abs_lt.2 ⟨by linarith, by linarith⟩) hxb.ne'
  have d3 := hasDerivAt_Li_two_comp (da.const_mul y)
    (abs_lt.2 ⟨by linarith, by linarith⟩) hya.ne'
  have h := ((((d0.add_const (Li 2 y)).sub d1).sub d2).sub d3).sub
    ((da.log hA.ne').mul (db.log hB.ne'))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, one_mul, eA, eB]
  rw [show log (abelA x y) = log (1-x)-log (1-x*y) by
    exact log_div hm.ne' hd.ne']
  field_simp [hx.1.ne', hy.1.ne', hd.ne', hm.ne', hn.ne', hA.ne', hB.ne']
  ring

private theorem continuousOn_abelDiff {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : ContinuousOn (abelDiff y) (Icc 0 x) := by
  have dom (z : ℝ) (hz : z ∈ Icc 0 x) : z ∈ Ico (0 : ℝ) 1 :=
    ⟨hz.1,hz.2.trans_lt hx.2⟩
  have cd : ContinuousOn (fun z : ℝ => 1-z*y) (Icc 0 x) := by fun_prop
  have ca : ContinuousOn (fun z => abelA z y) (Icc 0 x) :=
    (continuousOn_const.sub continuousOn_id).div cd
      (fun z hz => (abel_domain (dom z hz) hy).1.ne')
  have cb : ContinuousOn (fun z => abelB z y) (Icc 0 x) :=
    continuousOn_const.div cd (fun z hz => (abel_domain (dom z hz) hy).1.ne')
  have c := continuousOn_Li (k := 2) le_rfl
  have c0 := c.mono (show Icc 0 x ⊆ Icc (-1 : ℝ) 1 from
    fun z hz => ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hz.1,hz.2.trans hx.2.le⟩)
  have c1 := c.comp (continuousOn_id.mul_const y) (s := Icc 0 x) (fun z hz =>
    show z*y ∈ Icc (-1 : ℝ) 1 from
      ⟨by nlinarith [mul_nonneg hz.1 hy.1.le],by linarith [(abel_domain (dom z hz) hy).1]⟩)
  have c2 := c.comp (continuousOn_id.mul cb) (fun z hz => by
    obtain ⟨_,_,hB,eA,_⟩ := abel_domain (dom z hz) hy
    change z*abelB z y ∈ Icc (-1 : ℝ) 1
    exact ⟨by nlinarith [mul_nonneg hz.1 hB.le],by linarith [(abel_domain (dom z hz) hy).2.1]⟩)
  have c3 := c.comp (ca.const_mul y) (fun z hz => by
    obtain ⟨_,hA,hB,_,eB⟩ := abel_domain (dom z hz) hy
    exact ⟨by nlinarith [mul_nonneg hy.1.le hA.le],by linarith⟩)
  exact ((((c0.add continuousOn_const).sub c1).sub c2).sub c3).sub
    ((ca.log (fun z hz => (abel_domain (dom z hz) hy).2.1.ne')).mul
      (cb.log (fun z hz => (abel_domain (dom z hz) hy).2.2.1.ne')))

/-- Abel's five-term relation in the real open unit square. -/
theorem i2P2Ul_Li_two_abel {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    let a := (1-x)/(1-x*y)
    let b := (1-y)/(1-x*y)
    Li 2 x+Li 2 y = Li 2 (x*y)+Li 2 (x*b)+Li 2 (y*a)+log a*log b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
    (continuousOn_abelDiff hx hy)
    (fun z hz => hasDerivAt_abelDiff ⟨hz.1,hz.2.trans hx.2⟩ hy)
    (intervalIntegrable_const (c := (0 : ℝ)))
  have hz : abelDiff y 0 = 0 := by
    simp [abelDiff, abelA, abelB, Li_two]
  rw [intervalIntegral.integral_zero, hz, sub_zero] at h
  unfold abelDiff abelA abelB at h
  dsimp only
  linarith

end QED.ThreeLoopD
