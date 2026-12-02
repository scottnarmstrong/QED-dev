/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndGroups
public import QED.ChainProof.SetCRegBndAE
import QED.ChainProof.SetCRegBndSCMassBound
import QED.ChainProof.SetCRegBndSelfInner
import QED.ChainProof.SetCRegBndSelfOuter
import QED.ChainProof.SetCRegBndCornerInner
import QED.ChainProof.SetCRegBndCornerOuter
import QED.ChainProof.SetCRegBndPhotonLimit

/-!
# The combined self-energy and corner estimate

The two outer logarithms proportional to the Pauli integral cancel.
The remaining heavy logarithm is absorbed into the mass subtraction.
-/

public section

open Real Set MeasureTheory
open QED.WickModel (Params)

namespace QED.ChainProof.SetCRegDisp

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.TwoLoop.VPUnit

/-- The combined self-energy and corner group admits a centered spectral estimate. -/
theorem exists_abs_scKer_centered_ae (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) :
    ∃ C : ℝ, ∀ {mγ Λ : ℝ}, 0 < mγ → mγ < P₀.m → P₀.m < Λ →
      ∀ᵐ T ∂volume.restrict (Ici (4 : ℝ)),
        |scOutKer P₀ mγ Λ T + scInKer P₀ mγ Λ T -
            scMassCt (mγ / P₀.m) (Λ / P₀.m) * vpInsertW T ((mγ / P₀.m) ^ 2) ((Λ / P₀.m) ^ 2) -
          3 * dVm P₀.m mγ Λ / 2 * photonTail (vpPhotonT P₀.m mγ Λ T) 0| ≤ C / √T := by
  refine ⟨250 + 250 + 200 + 200 + 9 / 2, fun {p q} hp hpm hmq => ?_⟩
  have hpq := hpm.trans hmq
  have hq := hm.trans hmq
  let a := p / P₀.m
  let b := q / P₀.m
  have ha := div_pos hp hm
  have ha1 : a ≤ 1 := (div_le_one hm).2 hpm.le
  have hb1 : 1 ≤ b := (one_le_div hm).2 hmq.le
  filter_upwards [ae_restrict_mem measurableSet_Ici, ae_ne_heavy_spectral_mass P₀.m p,
    ae_ne_heavy_spectral_mass P₀.m q] with T hT hpT hqT
  have h4 : 4 ≤ T := hT
  have ht : 1 ≤ T := by linarith only [h4]
  have htp := zero_lt_one.trans_le ht
  let W := vpInsertW T (a ^ 2) (b ^ 2)
  let Fp := ∫ x in (0 : ℝ)..1, regKernel T (a ^ 2) (b ^ 2) x
  let Q := photonTail (vpPhotonT 1 a b T) 0
  let F := oneLoopF2 1 a - oneLoopF2 1 b
  let V := selfVm a - selfVm b
  let outerS := kerNorm P₀ (uBDT P₀ 6 p q T + uBDT P₀ 10 p q T)
  let outerC := kerNorm P₀ (uBDT P₀ 4 p q T + uBDT P₀ 9 p q T)
  let innerS := kerNorm P₀ (uBDT P₀ 7 p q T + uBDT P₀ 11 p q T)
  let innerC := kerNorm P₀ (uBDT P₀ 5 p q T + uBDT P₀ 8 p q T)
  let Os := outerS - (3 * log b * W + (-1) * log b * Fp)
  let Oc := outerC - log b * Fp
  let Is := innerS - (-(F / 2) + 3 * V / 2) * Q
  let Ic := innerC - F / 2 * Q
  let M := scMassCt a b * W - 3 * log b * W
  have hOs : |Os| ≤ 250 / √T :=
    abs_uBDT_self_outer_centered_le P₀ he hm hp hpq ht ha1 hb1 hpT.symm hqT.symm
  have hOc : |Oc| ≤ 250 / √T :=
    abs_uBDT_corner_outer_centered_le P₀ he hm hp hpq ht ha1 hb1 hpT.symm hqT.symm
  have hIs : |Is| ≤ 200 / √T := by
    have hh := abs_uBDT_self_inner_centered_le P₀ he hm hp hpq ht ha1 hb1 hpT.symm hqT.symm
    simpa only [Is, innerS, kerNorm, F, V, Q, neg_div] using hh
  have hIc : |Ic| ≤ 200 / √T :=
    abs_uBDT_corner_inner_centered_le P₀ he hm hp hpq ht ha1 hb1 hpT.symm hqT.symm
  have hM : |M| ≤ 9 / 2 / √T :=
    abs_scMassCt_mul_vpInsertW_sub_le ha ha1 hb1 hT
  have eo : scOutKer P₀ p q T = outerS + outerC := by
    simp only [scOutKer, outerS, outerC, kerNorm, mul_add, Complex.add_re]
    ring
  have ei : scInKer P₀ p q T = innerS + innerC := by
    simp only [scInKer, innerS, innerC, kerNorm, mul_add, Complex.add_re]
    ring
  change |scOutKer P₀ p q T + scInKer P₀ p q T - scMassCt a b * W -
    3 * dVm P₀.m p q / 2 * photonTail (vpPhotonT P₀.m p q T) 0| ≤ _
  rw [eo, ei, photonTail_vpPhotonT_scale_zero hm hp hq htp]
  change |outerS + outerC + (innerS + innerC) - scMassCt a b * W - 3 * V / 2 * Q| ≤ _
  have eq : outerS + outerC + (innerS + innerC) - scMassCt a b * W - 3 * V / 2 * Q =
      (Os + Oc) + (Is + Ic) - M := by
    unfold Os Oc Is Ic M
    ring
  rw [eq]
  calc
    _ ≤ (|Os| + |Oc|) + (|Is| + |Ic|) + |M| :=
      (abs_sub _ _).trans (add_le_add_left
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))) _)
    _ ≤ (250 / √T + 250 / √T) + (200 / √T + 200 / √T) + (9 / 2) / √T :=
      add_le_add (add_le_add (add_le_add hOs hOc) (add_le_add hIs hIc)) hM
    _ = _ := by ring

end QED.ChainProof.SetCRegDisp
