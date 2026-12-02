/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndGroups
import QED.ChainProof.SetCRegBndSCBound
import QED.ChainProof.SetCRegBndLadderPhys
import QED.ChainProof.SetCRegXEngine

/-!
# Centered bound for the main set (c) kernel

The ladder, crossed, and combined self-energy and corner estimates yield
one almost-everywhere bound uniform in the window of physical photon masses.
-/

public section

open Real Set MeasureTheory
open QED.WickModel (Params)

namespace QED.ChainProof.SetCRegDisp

open QED.ChainProof.SetCUnitM QED.ChainProof.SetCK
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.VPUnit

/-- Uniform centered estimate for the main placements and their counterterms. -/
theorem exists_hMain (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) :
    ∃ C δ Λ₀ : ℝ, 0 < δ ∧ ∀ mγ Λ, 0 < mγ → mγ < δ → Λ₀ < Λ → mγ < Λ →
      ∀ᵐ T ∂volume.restrict (Ici (4 : ℝ)),
        |kerRe P₀ (uBDT P₀) (uCBC P₀) (fun _ _ _ _ => 0) mγ Λ T -
          ((oneLoopF2 P₀.m mγ - oneLoopF2 P₀.m Λ) / 4 +
            3 * dVm P₀.m mγ Λ / 2) * photonTail (vpPhotonT P₀.m mγ Λ T) 0| ≤ C / √T := by
  obtain ⟨CX, hX⟩ := exists_abs_xExact_le
  obtain ⟨CSC, hSC⟩ := exists_abs_scKer_centered_ae P₀ he hm
  refine ⟨234 + CX + CSC, P₀.m, P₀.m, hm, fun p q hp hpm hmq hpq => ?_⟩
  have hL := abs_uBDT_ladder_pair_charge_centered_ae P₀ he hm hp hpm hmq
  filter_upwards [hL, hSC hp hpm hmq, ae_restrict_mem measurableSet_Ici,
    ae_ne_heavy_spectral_mass P₀.m p, ae_ne_heavy_spectral_mass P₀.m q] with T hL hSC hT hpT hqT
  have hq := hp.trans hpq
  have h4 : 4 ≤ T := hT
  have ht : 0 < T := by linarith only [h4]
  let a := p / P₀.m
  let b := q / P₀.m
  let W := vpInsertW T (a ^ 2) (b ^ 2)
  let Q := photonTail (vpPhotonT P₀.m p q T) 0
  let F := oneLoopF2 P₀.m p - oneLoopF2 P₀.m q
  let L := ladKer P₀ p q T - F / 4 * Q
  let X := xKer P₀ p q T
  let SC := scOutKer P₀ p q T + scInKer P₀ p q T - scMassCt a b * W - 3 * dVm P₀.m p q / 2 * Q
  have eX : X = xExact T a b :=
    uBDT_crossed_pair_eq_xExact P₀ he hm hp hpq ht hpT.symm hqT.symm
  have hbX : |X| ≤ CX / √T := by
    rw [eX]
    exact hX (div_pos hp hm) (div_lt_div_of_pos_right hpq hm) hT hpT.symm hqT.symm
  have hbL : |L| ≤ 234 / √T := hL
  have hbSC : |SC| ≤ CSC / √T := hSC
  rw [kerRe_main_eq_groups P₀ he hm hp hq]
  have eq : ladKer P₀ p q T + xKer P₀ p q T + scOutKer P₀ p q T + scInKer P₀ p q T -
      scMassCt a b * W - (F / 4 + 3 * dVm P₀.m p q / 2) * Q = L + X + SC := by
    unfold L X SC
    ring
  change |ladKer P₀ p q T + xKer P₀ p q T + scOutKer P₀ p q T + scInKer P₀ p q T -
    scMassCt a b * W - (F / 4 + 3 * dVm P₀.m p q / 2) * Q| ≤ _
  rw [eq, add_div, add_div]
  exact (abs_add_le _ _).trans
    (add_le_add_left ((abs_add_le _ _).trans (add_le_add hbL hbX)) _ |>.trans
      (add_le_add_right hbSC _))

end QED.ChainProof.SetCRegDisp
