/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3aDom
public import QED.ThreeLoopE.SetEInterior
import Mathlib.Tactic.NormNum

/-!
# The interior limits of f3a

The density `aSharp` of f3a satisfies the hypotheses of `QED.ThreeLoopE.SetEInterior`
(`aSharp_interior`), with the photon parameters `0, 1, 2`, and is real at `d = 4`. Hence, with the
remainders `aRm`, `aRd` and the finite part `aFin`, the hypotheses `hmodel` and `hDR` of
`QED.ChainProof.SetECtProj.isFormFactorPair_vertexSetE_pauli_limit_of_diagrams` hold for `f = a`
(`aSharp_hmodel`, `aSharp_hDR`), for every value of the diagrams on the two sides.

**Normalization.** The factor of f3a is `setEConst d`, which is `1 / 3072 = 1 / 64 · 1 / 48` at
`d = 4`: the Schwinger factors `1 / ∏ Γ(νᵢ)` with `ν = (1, 1, 1, 2, 2, 2, 2, 2)` (`aNu`) are `1`,
and the signs of the Minkowski denominators are in `aLiftSign`. That this is the factor of the
diagrams is `linkConst_f3a` and `familyDiagLink_f3a` in `QED.ChainProof`; the theorems of this file
do not use it.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.ThreeLoopE.SetEF3a

open SetEShp SetEPC

variable {α : Fin 8 → ℝ}

/-! ### The limits -/

/-- The positive orthant of the parameters of f3a. -/
def aOrth : Set (Fin 8 → ℝ) := {α | ∀ i, 0 < α i}

/-- The photon parameters of f3a. -/
def aPhotons : Finset (Fin 8) := {0, 1, 2}

/-- **The density of f3a satisfies the hypotheses of the interior limits.** -/
theorem aSharp_interior : SetEInterior aPhotons aOrth aSharp where
  meas_set := measurableSet_pPos
  pos _ h i _ := h i
  dom := ⟨_, Metric.closedBall_mem_nhds _ (by norm_num), aSharp_dominated⟩
  meas := measurable_aSharp
  cont _ h := (continuous_aSharp h).continuousAt

/-- **The regulated integral of f3a tends to the interior integral**, as `m_γ → 0+` and `Λ → ∞`
independently. -/
theorem aSharp_tendsto_regulated {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r => ∫ α in aOrth, (setERegulator aPhotons m r α : ℂ) * aSharp 4 α)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ α in aOrth, aSharp 4 α)) := aSharp_interior.tendsto_regulated hm

/-- **The integral of f3a in dimension `d` tends to the interior integral**, as `d → 4`. -/
theorem aSharp_tendsto_dim :
    Tendsto (fun d => ∫ α in aOrth, aSharp d α) (𝓝 4) (𝓝 (∫ α in aOrth, aSharp 4 α)) :=
  aSharp_interior.tendsto_dim

/-- The finite part of f3a. The factor `1 / 3072` is `setEConst 4`; see the module docstring for
its status. -/
noncomputable def aFin : ℝ := setEFin (1 / 3072) aOrth aSharp

/-- The remainder of f3a on the model side, for the value `a` of its diagrams. -/
noncomputable def aRm (m : ℝ) (a : ℝ → ℝ → ℝ) : ℝ → ℝ → ℂ :=
  setERm ((1 / 3072 : ℝ) : ℂ) aPhotons aOrth aSharp m a

/-- The remainder of f3a in dimensional regularization, for the value `dr` of the family. -/
noncomputable def aRd (dr : ℂ → ℂ) : ℂ → ℂ := setERd setEConst aOrth aSharp dr

/-- **`hmodel` for f3a.** -/
theorem aSharp_hmodel {m : ℝ} (hm : 0 < m) (a : ℝ → ℝ → ℝ) :
    Tendsto (fun r : ℝ × ℝ => (a r.1 r.2 : ℂ) - aRm m a r.1 r.2) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (aFin : ℂ)) := aSharp_interior.hmodel (fun _ h => aSharp_four_im h) hm _ a

/-- **`hDR` for f3a.** -/
theorem aSharp_hDR {l : Filter ℂ} (hl : l ≤ 𝓝[≠] (0 : ℂ)) (dr : ℂ → ℂ) :
    Tendsto (fun ε : ℂ => dr (4 - 2 * ε) - aRd dr (4 - 2 * ε)) l (𝓝 (aFin : ℂ)) :=
  aSharp_interior.hDR (fun _ h => aSharp_four_im h) hl continuousAt_setEConst setEConst_four dr

end QED.ThreeLoopE.SetEF3a
