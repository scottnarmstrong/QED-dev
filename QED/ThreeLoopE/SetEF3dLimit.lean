/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3dDom
public import QED.ThreeLoopE.SetEInterior
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The interior limits of f3d

The density `dSharp` of f3d satisfies the hypotheses of `QED.ThreeLoopE.SetEInterior`
(`dSharp_interior`), with the photon parameters `0, 1, 2`, and is real at `d = 4`. Hence, with the
remainders `dRm`, `dRd` and the finite part `dFin`, the hypotheses `hmodel` and `hDR` of
`QED.ChainProof.SetECtProj.isFormFactorPair_vertexSetE_pauli_limit_of_diagrams` hold for `f = d`
(`dSharp_hmodel`, `dSharp_hDR`), for every value of the diagrams on the two sides.

**Normalization.** The factor of f3d is `setEConst d`, which is `1 / 3072 = 1 / 64 · 1 / 48` at
`d = 4`: the Schwinger factors `1 / ∏ Γ(νᵢ)` with `ν = (1, 1, 1, 2, 2, 2, 2, 2)` (`dNu`) are `1`,
and the signs of the Minkowski denominators are in `dLiftSign`. At `d = 4` the link
`QED.ChainProof.SetEThree.familyDiagLink_f3d_of_contour` confirms the factor for the term
`dTerm .one 4`, **conditional on the contour part** `ContourForm P₀ 3`, which is not proved. For
`d ≠ 4` the factor is derived by hand and not verified in Lean. A wrong factor would not be detected
by the theorems of this file.
-/

@[expose] public section

open MeasureTheory MvPolynomial Filter Topology

namespace QED.ThreeLoopE.SetEF3d

open SetEShp SetEGauss

variable {α : Fin 8 → ℝ}

/-! ### The density is real in dimension four -/

/-- The real numbers in `ℂ`. -/
private abbrev Re : Subring ℂ := Complex.ofRealHom.range

private theorem ofReal_mem (x : ℝ) : (x : ℂ) ∈ Re := ⟨x, rfl⟩

private theorem gPt_mem (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (β : Fin 9 → ℝ) (i : Fin 10) :
    gPt L e 4 β i ∈ Re := by
  fin_cases i <;> exact ofReal_mem _

private theorem dTerm_mem (X : DForest) (h : ∀ i, 0 < α i) : dTerm X 4 α ∈ Re := by
  have hU : (dUX X α : ℂ) ^ (-(4 : ℂ) / 2) ∈ Re := ⟨dUX X α ^ (-4 / 2 : ℝ), by
    change ((dUX X α ^ (-4 / 2 : ℝ) : ℝ) : ℂ) = _
    rw [Complex.ofReal_cpow (dUX_pos X h).le]; norm_num⟩
  refine mul_mem (mul_mem (mul_mem (prod_mem fun _ _ => pow_mem (ofReal_mem _) _) hU)
    (ofReal_mem _)) ?_
  rw [SetEPC.aeval_sum]
  exact sum_mem fun m _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ =>
    pow_mem (gPt_mem _ _ _ i) _)

/-- **The sharp density is real in dimension four.** -/
theorem dSharp_four_im (h : ∀ i, 0 < α i) : (dSharp 4 α).im = 0 := by
  have t := fun X => dTerm_mem X h
  have : dSharp 4 α ∈ Re := add_mem (add_mem (sub_mem (sub_mem (sub_mem (t .one) (t .a)) (t .p))
    (t .q)) (t .pa)) (t .qa)
  obtain ⟨x, hx⟩ := this
  rw [← hx]; exact Complex.ofReal_im x

/-! ### The limits -/

/-- The positive orthant of the parameters of f3d. -/
def dOrth : Set (Fin 8 → ℝ) := {α | ∀ i, 0 < α i}

/-- The photon parameters of f3d. -/
def dPhotons : Finset (Fin 8) := {0, 1, 2}

/-- **The density of f3d satisfies the hypotheses of the interior limits.** -/
theorem dSharp_interior : SetEInterior dPhotons dOrth dSharp where
  meas_set := measurableSet_dPos
  pos _ h i _ := h i
  dom := ⟨_, Metric.closedBall_mem_nhds _ (by norm_num), dSharp_dominated⟩
  meas := measurable_dSharp
  cont _ h := (continuous_dSharp h).continuousAt

/-- **The regulated integral of f3d tends to the interior integral**, as `m_γ → 0+` and `Λ → ∞`
independently. -/
theorem dSharp_tendsto_regulated {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r => ∫ α in dOrth, (setERegulator dPhotons m r α : ℂ) * dSharp 4 α)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ α in dOrth, dSharp 4 α)) := dSharp_interior.tendsto_regulated hm

/-- **The integral of f3d in dimension `d` tends to the interior integral**, as `d → 4`. -/
theorem dSharp_tendsto_dim :
    Tendsto (fun d => ∫ α in dOrth, dSharp d α) (𝓝 4) (𝓝 (∫ α in dOrth, dSharp 4 α)) :=
  dSharp_interior.tendsto_dim

/-- The finite part of f3d. The factor `1 / 3072` is `setEConst 4`; see the module docstring for
its status. -/
noncomputable def dFin : ℝ := setEFin (1 / 3072) dOrth dSharp

/-- The remainder of f3d on the model side, for the value `a` of its diagrams. -/
noncomputable def dRm (m : ℝ) (a : ℝ → ℝ → ℝ) : ℝ → ℝ → ℂ :=
  setERm ((1 / 3072 : ℝ) : ℂ) dPhotons dOrth dSharp m a

/-- The remainder of f3d in dimensional regularization, for the value `dr` of the family. -/
noncomputable def dRd (dr : ℂ → ℂ) : ℂ → ℂ := setERd setEConst dOrth dSharp dr

/-- **`hmodel` for f3d.** -/
theorem dSharp_hmodel {m : ℝ} (hm : 0 < m) (a : ℝ → ℝ → ℝ) :
    Tendsto (fun r : ℝ × ℝ => (a r.1 r.2 : ℂ) - dRm m a r.1 r.2) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (dFin : ℂ)) := dSharp_interior.hmodel (fun _ h => dSharp_four_im h) hm _ a

/-- **`hDR` for f3d.** -/
theorem dSharp_hDR {l : Filter ℂ} (hl : l ≤ 𝓝[≠] (0 : ℂ)) (dr : ℂ → ℂ) :
    Tendsto (fun ε : ℂ => dr (4 - 2 * ε) - dRd dr (4 - 2 * ε)) l (𝓝 (dFin : ℂ)) :=
  dSharp_interior.hDR (fun _ h => dSharp_four_im h) hl continuousAt_setEConst setEConst_four dr

end QED.ThreeLoopE.SetEF3d
