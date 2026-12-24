/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cSharp
public import QED.ThreeLoopE.SetEInterior
import QED.ThreeLoopE.SetEF3cDomFinal
import Mathlib.Tactic.NormNum

/-!
# The interior limits of f3c

The density `cSharp` of f3c satisfies the hypotheses of `QED.ThreeLoopE.SetEInterior`
(`cSharp_interior`), with the photon parameters `0, 1, 2`, and is real at `d = 4`. Hence, with the
remainders `cRm`, `cRd` and the finite part `cFin`, the hypotheses `hmodel` and `hDR` of
`QED.ChainProof.SetECtProj.isFormFactorPair_vertexSetE_pauli_limit_of_diagrams` hold for `f = c`
(`cSharp_hmodel`, `cSharp_hDR`), for every value of the diagrams on the two sides.

**Normalization.** The integral of `cBare d` is the certificate combination of f3c in the
convention `d^d k / (i π ^ (d / 2))` per loop: the Wick rotation cancels `i`, the signs
of the Minkowski denominators are in `cLiftSign`, the Gaussian integral cancels `π ^ (3 d / 2)`, and
the Schwinger factors are `1 / (Γ(1)³ Γ(2)⁵) = 1`. The factor `setEConst` turns it into the
coefficient of `(α/π)³`; it is `1 / 3072 = 1 / 64 · 1 / 48` at `d = 4`. This value is in Lean:
`QED.ChainProof.SetEThree.familyDiagLink_f3c` gives the value of the diagrams of f3c with this
factor and the density `cBare 4`. For other `d` the factor is an offline derivation
(`docs/campaign/SETE-NORMALIZATION.md`), which no theorem assumes. A wrong factor would not be
detected by the theorems here.
-/

@[expose] public section

open MeasureTheory MvPolynomial Filter Topology

namespace QED.ThreeLoopE.SetEF3c

open SetEShp QED.Algebra.IBPCert

variable {α : Fin 8 → ℝ}

/-! ### The density is real in dimension four -/

/-- The real numbers in `ℂ`. -/
private abbrev Re : Subring ℂ := Complex.ofRealHom.range

private theorem ofReal_mem (x : ℝ) : (x : ℂ) ∈ Re := ⟨x, rfl⟩

private theorem four_mem : (4 : ℂ) ∈ Re := ⟨4, by simp⟩

private theorem cpow_mem {x : ℝ} (hx : 0 < x) : (x : ℂ) ^ (-(4 : ℂ) / 2) ∈ Re :=
  ⟨x ^ (-4 / 2 : ℝ), by
    change ((x ^ (-4 / 2 : ℝ) : ℝ) : ℂ) = _
    rw [Complex.ofReal_cpow hx.le]; norm_num⟩

private theorem polyEval_mem {d : ℂ} (hd : d ∈ Re) : ∀ p : Poly, Poly.eval d p ∈ Re
  | [] => by rw [Poly.eval_nil]; exact zero_mem _
  | a :: p => by
    rw [Poly.eval_cons]; exact add_mem (intCast_mem _ a) (mul_mem hd (polyEval_mem hd p))

private theorem cG_mem {d x y z : ℂ} (hd : d ∈ Re) (hx : x ∈ Re) (hy : y ∈ Re) (hz : z ∈ Re) :
    cG d x y z ∈ Re := by
  refine list_sum_mem fun t ht => ?_
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 ht
  exact mul_mem (polyEval_mem hd _) (mul_mem (mul_mem (pow_mem hx _) (pow_mem hy _)) (pow_mem hz _))

private theorem cMean_mem (α : Fin 8 → ℝ) : cMean 4 α ∈ Re := by
  have h : ∀ i, cPt 4 α i ∈ Re := by
    intro i
    fin_cases i
    · exact ofReal_mem _
    · exact ofReal_mem _
    · exact ofReal_mem _
    · exact ofReal_mem _
    · exact ofReal_mem _
    · exact ofReal_mem _
    · exact ofReal_mem _
    · exact ofReal_mem _
    · exact ofReal_mem _
    · exact four_mem
  rw [cMean_eq_sum]
  exact sum_mem fun m _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (h i) _)

private theorem prod_mem' (α : Fin 8 → ℝ) : ∏ i, (α i : ℂ) ^ (cNu i - 1) ∈ Re :=
  prod_mem fun _ _ => pow_mem (ofReal_mem _) _

private theorem termSharpP_mem (h : ∀ i, 0 < α i) : cTermSharpP 4 α ∈ Re := by
  have hn : ∀ n : ℕ, (n : ℂ) ∈ Re := fun n => natCast_mem _ n
  have h16 : (16 : ℂ) ∈ Re := by exact_mod_cast hn 16
  have h2 : (2 : ℂ) ∈ Re := by exact_mod_cast hn 2
  have hz := ofReal_mem (cSP α)
  refine mul_mem (mul_mem (mul_mem (prod_mem' α)
    (cpow_mem (mul_pos (cUP_pos h) (add_pos (h 0) (h 3))))) (ofReal_mem _)) (mul_mem ?_
      (cG_mem four_mem (ofReal_mem _) (ofReal_mem _) (ofReal_mem _)))
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem h16 (sub_mem four_mem (one_mem _)))
    (pow_mem (sub_mem four_mem h2) 2)) (add_mem four_mem h2)) (add_mem four_mem four_mem))
    (mul_mem hz (sub_mem (mul_mem (sub_mem four_mem h2) hz) h2))

/-- **The sharp density is real in dimension four.** -/
theorem cSharp_four_im (h : ∀ i, 0 < α i) : (cSharp 4 α).im = 0 := by
  have : cSharp 4 α ∈ Re := sub_mem (sub_mem (mul_mem (mul_mem (mul_mem (prod_mem' α)
    (cpow_mem (cU_pos h))) (ofReal_mem _)) (cMean_mem α)) (termSharpP_mem h))
    (termSharpP_mem (cSwap_pos h))
  obtain ⟨x, hx⟩ := this
  rw [← hx]; exact Complex.ofReal_im x

/-! ### The limits -/

/-- The positive orthant of the parameters of f3c. -/
def cOrth : Set (Fin 8 → ℝ) := {α | ∀ i, 0 < α i}

/-- The photon parameters of f3c. -/
def cPhotons : Finset (Fin 8) := {0, 1, 2}

/-- **The density of f3c satisfies the hypotheses of the interior limits.** -/
theorem cSharp_interior : SetEInterior cPhotons cOrth cSharp where
  meas_set := SetEOv.measurableSet_ovOrth
  pos _ h i _ := h i
  dom := ⟨_, Metric.closedBall_mem_nhds _ (by norm_num), cSharp_dominated⟩
  meas := measurable_cSharp
  cont _ h := (continuous_cSharp h).continuousAt

/-- **The regulated integral of f3c tends to the interior integral**, as `m_γ → 0+` and `Λ → ∞`
independently. -/
theorem cSharp_tendsto_regulated {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r => ∫ α in cOrth, (setERegulator cPhotons m r α : ℂ) * cSharp 4 α)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ α in cOrth, cSharp 4 α)) := cSharp_interior.tendsto_regulated hm

/-- **The integral of f3c in dimension `d` tends to the interior integral**, as `d → 4`. -/
theorem cSharp_tendsto_dim :
    Tendsto (fun d => ∫ α in cOrth, cSharp d α) (𝓝 4) (𝓝 (∫ α in cOrth, cSharp 4 α)) :=
  cSharp_interior.tendsto_dim

/-- The finite part of f3c. The factor `1 / 3072` is `setEConst 4`; see the module docstring for
its status. -/
noncomputable def cFin : ℝ := setEFin (1 / 3072) cOrth cSharp

/-- The remainder of f3c on the model side, for the value `a` of its diagrams. -/
noncomputable def cRm (m : ℝ) (a : ℝ → ℝ → ℝ) : ℝ → ℝ → ℂ :=
  setERm ((1 / 3072 : ℝ) : ℂ) cPhotons cOrth cSharp m a

/-- The remainder of f3c in dimensional regularization, for the value `dr` of the family. -/
noncomputable def cRd (dr : ℂ → ℂ) : ℂ → ℂ := setERd setEConst cOrth cSharp dr

/-- **`hmodel` for f3c.** -/
theorem cSharp_hmodel {m : ℝ} (hm : 0 < m) (a : ℝ → ℝ → ℝ) :
    Tendsto (fun r : ℝ × ℝ => (a r.1 r.2 : ℂ) - cRm m a r.1 r.2) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (cFin : ℂ)) := cSharp_interior.hmodel (fun _ h => cSharp_four_im h) hm _ a

/-- **`hDR` for f3c.** -/
theorem cSharp_hDR {l : Filter ℂ} (hl : l ≤ 𝓝[≠] (0 : ℂ)) (dr : ℂ → ℂ) :
    Tendsto (fun ε : ℂ => dr (4 - 2 * ε) - cRd dr (4 - 2 * ε)) l (𝓝 (cFin : ℂ)) :=
  cSharp_interior.hDR (fun _ h => cSharp_four_im h) hl continuousAt_setEConst setEConst_four dr

end QED.ThreeLoopE.SetEF3c
