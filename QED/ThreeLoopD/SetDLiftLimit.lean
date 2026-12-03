/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Val
public import QED.ThreeLoopD.SetDCertFullTarget0
public import QED.ThreeLoopD.SetDMastersLaurent
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import QED.ThreeLoopD.SetDCertFullFace8Sym
import QED.ThreeLoopD.SetDMastersD8PhysicalCombination
import QED.ThreeLoopD.SetDMastersPhysical

/-!
# The dimension-four limit of the set (d) target

The reduction in `QED/ThreeLoopD/SetDCertFullFace8Sym.lean` applies on the
nonreal locus. The master identification pulls back from ε to d along
ε = (4 − d)/2, including the normalization at d = 4.
-/

public section

namespace QED.ThreeLoopD.SetDLift

open Complex Filter Set Topology
open QED.Algebra.IBPCert
open QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)
open SetDCert (lbl)
open SetDCertFull (sdTarget sdMasters sdDen)

private noncomputable def liftEps (d : ℂ) : ℂ := ((1 / 2 : ℝ) : ℂ) * (4 - d)

private theorem liftEps_im (d : ℂ) : (liftEps d).im = -(d.im / 2) := by
  simp [liftEps, Complex.mul_im, Complex.sub_im]
  ring

private theorem liftEps_tendsto :
    Tendsto liftEps (𝓝[{d : ℂ | d.im ≠ 0}] (4 : ℂ))
      (𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous liftEps := by unfold liftEps; fun_prop
    have hzero : liftEps 4 = 0 := by simp [liftEps]
    simpa only [hzero] using
      (hc.continuousAt (x := (4 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with d hd
    rw [liftEps_im]
    exact neg_ne_zero.mpr (div_ne_zero hd (by norm_num))

/-- The nonreal endpoint limit of the certificate target in the val8 normalization. -/
theorem tendsto_sdTargetSum_nonreal : Tendsto (fun d : ℂ =>
    (sdTarget.map fun t => Poly.eval d t.2 * val8 (toVec lbl.nProp t.1) d).sum)
    (𝓝[{d : ℂ | d.im ≠ 0}] 4) (𝓝 (-3072 * (a1SixSetDJN : ℂ))) := by
  let l := 𝓝[{d : ℂ | d.im ≠ 0}] (4 : ℂ)
  have he : Tendsto liftEps l (𝓝 (0 : ℂ)) :=
    liftEps_tendsto.mono_right nhdsWithin_le_nhds
  have he_ne : Tendsto liftEps l (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_mono_right ?_ liftEps_tendsto
    intro z hz h0
    have h : z = 0 := by simpa only [mem_singleton_iff] using h0
    exact hz (by simp [h])
  have hg_in : Tendsto (fun d => 1 + liftEps d) l (𝓝 (1 : ℂ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add he
  have hg : Tendsto (fun d => Gamma (1 + liftEps d) ^ 3) l (𝓝 (1 : ℂ)) := by
    simpa only [Gamma_one, one_pow, Function.comp_apply] using
      (continuousAt_Gamma_one.tendsto.comp hg_in).pow 3
  have hc : Continuous fun d : ℂ => -512 * (d - 1) * (d - 2) := by fun_prop
  have hn : Tendsto (fun d : ℂ => -512 * (d - 1) * (d - 2)) l (𝓝 (-3072 : ℂ)) := by
    convert (hc.continuousAt (x := (4 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds using 2
    norm_num
  have hh := (hg.mul hn).mul (tendsto_setDCombination_physical.comp he_ne)
  simp only [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    liftEps_tendsto.eventually d8MasterSum_eq_physicalCombination] with d hd hmaster
  have hirr : Irr d := by
    intro q hq
    exact hd (by simp [hq])
  have hback : 4 - 2 * liftEps d = d := by
    norm_num [liftEps]
    ring
  dsimp only at hmaster
  rw [hback] at hmaster
  exact hmaster.symm.trans (SetDCertFull.setD_reduction_val8 hirr).symm

end QED.ThreeLoopD.SetDLift
