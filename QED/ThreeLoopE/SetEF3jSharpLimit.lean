/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jSharpDom
public import QED.ThreeLoopE.SetEInterior
import Mathlib.Tactic.NormNum

/-!
# The interior limits of f3j

The density `jSharp` of f3j satisfies the hypotheses of `QED.ThreeLoopE.SetEInterior`
(`jSharp_interior`), with the photon parameters `0, 1, 2`, and is real at `d = 4`. Hence, with the
remainders `jRm`, `jRd` and the finite part `jFin`, the hypotheses `hmodel` and `hDR` of
`QED.ChainProof.SetECtProj.isFormFactorPair_vertexSetE_pauli_limit_of_diagrams` hold for `f = j`
(`jSharp_hmodel`, `jSharp_hDR`), for every value of the diagrams on the two sides.

**Normalization.** The factor of f3j is `jConst d = setEConst d / 4`, which is
`1 / 12288 = 1 / 64 · 1 / 48 · 1 / 4` at `d = 4`. The certificate combination of f3j, in the
convention `d^d k / (i π ^ (d / 2))` per loop, is a quarter of the integral of `jBare d`:

* `1 / 4`: the Schwinger factors `1 / ∏ Γ(νᵢ)` with `ν = (1, 1, 1, 3, 3, 2)` (`jNu`), where
  `Γ(3) Γ(3) Γ(2) = 4`. They are not part of `jBare`. For f3c the product is `1`.
* sign `+`: the Minkowski denominators are `-Dᵢ`, and `(-1) ^ Σ tᵢ` is in `jLiftSign`, hence in
  `jBare`. The trace identity `f3j_trace_eq_jNumD` has the factor `+1 / 48`.
* `i` and `π ^ (d / 2)` per loop cancel between the measure, the Wick rotation and the Gaussian
  integral.

The factor `setEConst` does not depend on the family: `1 / (8 (d - 1) (d - 2))` is the projector,
`1 / 48` at `d = 4`, and `1 / 64` comes from the three loops, in units of `(α/π)³`. At `d = 4` the
whole factor is in Lean: `QED.ChainProof.SetEThree.familyDiagLink_f3j` gives the value of the
diagrams of f3j with the factor `1 / 12288` and the density `jBare 4`. For other `d` it is derived
by hand, and no theorem assumes that derivation. A wrong factor would not be detected by the
theorems here.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.ThreeLoopE.SetEF3j

open SetEShp QED.Algebra.IBPCert

variable {α : Fin 6 → ℝ}

/-! ### The density is real in dimension four -/

/-- The real numbers in `ℂ`. -/
private abbrev Re : Subring ℂ := Complex.ofRealHom.range

private theorem ofReal_mem (x : ℝ) : (x : ℂ) ∈ Re := ⟨x, rfl⟩

private theorem polyEval_mem : ∀ p : Poly, Poly.eval (4 : ℂ) p ∈ Re
  | [] => by rw [Poly.eval_nil]; exact zero_mem _
  | a :: p => by
    rw [Poly.eval_cons]
    exact add_mem (intCast_mem _ a) (mul_mem (ofNat_mem _ 4) (polyEval_mem p))

private theorem jsEv_mem (s t : ℝ) (α : Fin 6 → ℝ) (l : LinComb) : jpEv 4 s t α l ∈ Re := by
  have hJ (x : List ℤ) : jpJ s t α x ∈ Re := by
    unfold jpJ
    split
    · exact ofReal_mem _
    · exact zero_mem _
  unfold jpEv
  induction l with
  | nil => rw [LinComb.eval_nil]; exact zero_mem _
  | cons x l ih => rw [LinComb.eval_cons]; exact add_mem (mul_mem (polyEval_mem _) (hJ _)) ih

private theorem jsNum_mem (S : JForest) (α : Fin 6 → ℝ) : jsNum S 4 α ∈ Re := by
  have h4 : (1 / 4 : ℂ) ∈ Re := ⟨1 / 4, by simp⟩
  have h2 : (1 / 2 : ℂ) ∈ Re := ⟨1 / 2, by simp⟩
  unfold jsNum
  refine mul_mem (by cases S.hasC; exacts [one_mem _, h4]) ?_
  cases S.hasA
  · exact mul_mem (ofReal_mem _) (jsEv_mem _ _ _ _)
  · exact mul_mem h2 (add_mem (mul_mem (ofReal_mem _) (jsEv_mem _ _ _ _))
      (mul_mem (ofReal_mem _) (jsEv_mem _ _ _ _)))

private theorem jsTerm_mem (S : JForest) (h : ∀ i, 0 < α i) : jsTerm S 4 α ∈ Re := by
  have hU : ((jForU S α : ℝ) : ℂ) ^ (-(4 : ℂ) / 2) ∈ Re := ⟨jForU S α ^ (-4 / 2 : ℝ), by
    change ((jForU S α ^ (-4 / 2 : ℝ) : ℝ) : ℂ) = _
    rw [Complex.ofReal_cpow (jForU_pos S h).le]; norm_num⟩
  exact mul_mem (mul_mem (prod_mem fun _ _ => pow_mem (ofReal_mem _) _) hU)
    (mul_mem (mul_mem (neg_mem (sub_mem (ofNat_mem _ 4) (one_mem _)))
      (sub_mem (ofNat_mem _ 4) (ofNat_mem _ 2))) (jsNum_mem S α))

/-- **The sharp density is real in dimension four.** -/
theorem jSharp_four_im (h : ∀ i, 0 < α i) : (jSharp 4 α).im = 0 := by
  have : jSharp 4 α ∈ Re := by
    refine list_sum_mem fun x hx => ?_
    obtain ⟨S, -, rfl⟩ := List.mem_map.1 hx
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (jsTerm_mem S h)
  obtain ⟨x, hx⟩ := this
  rw [← hx]; exact Complex.ofReal_im x

/-! ### The limits -/

/-- The photon parameters of f3j. -/
def jPhotons : Finset (Fin 6) := {0, 1, 2}

/-- **The density of f3j satisfies the hypotheses of the interior limits.** -/
theorem jSharp_interior : SetEInterior jPhotons jdOrth jSharp where
  meas_set := measurableSet_jdOrth
  pos _ h i _ := mem_jdOrth.1 h i
  dom := by
    obtain ⟨δ, hδ, g, hg, b⟩ := jSharp_dominated
    have eO : jdOrth = {α : Fin 6 → ℝ | ∀ i, 0 < α i} := by ext; exact mem_jdOrth
    exact ⟨_, Metric.ball_mem_nhds _ hδ, g, eO ▸ hg, fun d hd α hα =>
      b d (mem_ball_iff_norm.1 hd) α (mem_jdOrth.1 hα)⟩
  meas := measurable_jSharp
  cont _ h := (continuous_jSharp (mem_jdOrth.1 h)).continuousAt

/-- **The regulated integral of f3j tends to the interior integral**, as `m_γ → 0+` and `Λ → ∞`
independently. -/
theorem jSharp_tendsto_regulated {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r => ∫ α in jdOrth, (setERegulator jPhotons m r α : ℂ) * jSharp 4 α)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ α in jdOrth, jSharp 4 α)) := jSharp_interior.tendsto_regulated hm

/-- **The integral of f3j in dimension `d` tends to the interior integral**, as `d → 4`. -/
theorem jSharp_tendsto_dim :
    Tendsto (fun d => ∫ α in jdOrth, jSharp d α) (𝓝 4) (𝓝 (∫ α in jdOrth, jSharp 4 α)) :=
  jSharp_interior.tendsto_dim

/-- The factor of f3j: `setEConst d` times the Schwinger factor `1 / (Γ(3) Γ(3) Γ(2)) = 1 / 4`. At
`d = 4` it is in Lean, for other `d` it is derived by hand; see the module docstring. -/
noncomputable def jConst (d : ℂ) : ℂ := setEConst d / 4

theorem jConst_four : jConst 4 = ((1 / 12288 : ℝ) : ℂ) := by
  rw [jConst, setEConst_four]; norm_num

/-- The finite part of f3j. The factor `1 / 12288` is `jConst 4`; see the module docstring for its
status. -/
noncomputable def jFin : ℝ := setEFin (1 / 12288) jdOrth jSharp

/-- The remainder of f3j on the model side, for the value `a` of its diagrams. -/
noncomputable def jRm (m : ℝ) (a : ℝ → ℝ → ℝ) : ℝ → ℝ → ℂ :=
  setERm ((1 / 12288 : ℝ) : ℂ) jPhotons jdOrth jSharp m a

/-- The remainder of f3j in dimensional regularization, for the value `dr` of the family. -/
noncomputable def jRd (dr : ℂ → ℂ) : ℂ → ℂ := setERd jConst jdOrth jSharp dr

/-- **`hmodel` for f3j.** -/
theorem jSharp_hmodel {m : ℝ} (hm : 0 < m) (a : ℝ → ℝ → ℝ) :
    Tendsto (fun r : ℝ × ℝ => (a r.1 r.2 : ℂ) - jRm m a r.1 r.2) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (jFin : ℂ)) :=
  jSharp_interior.hmodel (fun _ h => jSharp_four_im (mem_jdOrth.1 h)) hm _ a

/-- **`hDR` for f3j.** -/
theorem jSharp_hDR {l : Filter ℂ} (hl : l ≤ 𝓝[≠] (0 : ℂ)) (dr : ℂ → ℂ) :
    Tendsto (fun ε : ℂ => dr (4 - 2 * ε) - jRd dr (4 - 2 * ε)) l (𝓝 (jFin : ℂ)) :=
  jSharp_interior.hDR (fun _ h => jSharp_four_im (mem_jdOrth.1 h)) hl
    (continuousAt_setEConst.div_const 4) jConst_four dr

end QED.ThreeLoopE.SetEF3j
