/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndGroups
public import QED.ChainProof.SetCKRegSum
import QED.ChainProof.SetCRegBndLadderLim
import QED.ChainProof.SetCRegBndSCOutLim
import QED.ChainProof.SetCRegBndSCInLim
import QED.ChainProof.SetCRegKKScl
import QED.ChainProof.SetCRegXEngine
import QED.ChainProof.SetCRegXFixedT

/-!
# The regulated set (c) kernel at fixed spectral mass

The Feynman identity and the placement groups give the Stage K kernel
along the joint regulator filter at every spectral mass above threshold.
-/

public section

open Real Set Filter Topology
open QED.WickModel (Params)
open QED.ChainProof.SetCK

namespace QED.ChainProof.SetCRegDisp

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit

/-- At fixed spectral mass the actual kernel converges to the Stage K sum. -/
theorem tendsto_setCKerRe_kernelPairSum (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) :
    ∀ T, 4 ≤ T → Tendsto (fun p : ℝ × ℝ => setCKerRe P₀ (uBD P₀) p.1 p.2 T)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (setCKKernelPairSum T)) := by
  intro T hT
  have hL := tendsto_ladKer_share P₀ he hm hT
  have hX : Tendsto (fun p : ℝ × ℝ => xKer P₀ p.1 p.2 T)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (crossUnit 0 T + crossUnit T 0)) := by
    simpa only [xKer, kerNorm] using tendsto_uBDT_crossed_pair P₀ he hm hT
  have hO := tendsto_scOutKer_ct P₀ he hm hT
  have hI := tendsto_scInKer_share P₀ he hm hT
  have h := ((hL.add hI).add hX).add hO
  rw [setCKKernelPairSum_eq_groups,
    show lPair T + selfIn T + cornIn T = lPair T + (selfIn T + cornIn T) by ring]
  refine h.congr' ?_
  filter_upwards [eventually_xExact_mass_separation hm hT] with p hp
  have hq := hp.1.trans hp.2.1
  rw [setCKerRe_eq_feyn_ge he hm (isKKCancelGe P₀ he hm) hp.1 hp.2.1 hT,
    kerRe_feyn_eq_main_add_share, kerRe_main_eq_groups P₀ he hm hp.1 hq,
    kerRe_uSF_eq P₀ he hm hp.1 hq]
  ring

end QED.ChainProof.SetCRegDisp
