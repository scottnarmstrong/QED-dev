/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndLadderFrame
public import QED.ChainProof.SetCRegBndPhotonLimit
public import QED.ChainProof.SetCRegBndAE
public import QED.ChainProof.SetCRegLongShare

/-!
# The centered ladder estimate in physical mass coordinates

The rescaled estimate applies away from two spectral coincidence points,
which have zero measure on the spectral integration domain.
-/

public section

open QED.WickModel QED.ChainProof.SetCRegDisp QED.TwoLoop.UnitLLink
open MeasureTheory Set
open scoped Real

namespace QED.ChainProof.SetCUnitM

/-- The ladder pair and its charge counterterm obey the centered spectral bound. -/
theorem abs_uBDT_ladder_pair_charge_centered_ae (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q : ℝ} (hp : 0 < p) (hpm : p < P.m) (hmq : P.m < q) :
    ∀ᵐ T ∂volume.restrict (Ici (4 : ℝ)),
      |64 * π ^ 6 / P.e ^ 6 *
          ((1 / Complex.I) * (uBDT P 0 p q T + uBDT P 1 p q T + cbVPKer P p q T)).re -
        (oneLoopF2 P.m p - oneLoopF2 P.m q) / 4 * photonTail (vpPhotonT P.m p q T) 0| ≤
          234 / √T := by
  filter_upwards [ae_restrict_mem measurableSet_Ici, ae_ne_heavy_spectral_mass P.m p,
    ae_ne_heavy_spectral_mass P.m q] with T hT hpT hqT
  have ht : (1 : ℝ) ≤ T := (by norm_num : (1 : ℝ) ≤ 4).trans hT
  rw [oneLoopF2_eq_one_div hm, oneLoopF2_eq_one_div (μ := q) hm,
    photonTail_vpPhotonT_scale_zero hm hp (hm.trans hmq) (zero_lt_one.trans_le ht)]
  exact abs_uBDT_ladder_pair_charge_centered_le P he hm hp (hpm.trans hmq) ht
    ((div_le_one hm).2 hpm.le) ((one_le_div hm).2 hmq.le) hpT.symm hqT.symm

end QED.ChainProof.SetCUnitM
