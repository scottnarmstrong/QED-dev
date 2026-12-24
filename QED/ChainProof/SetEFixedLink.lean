/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEFixedFamily
public import QED.ChainProof.SetERegLink
import QED.ChainProof.SetEFixedSplit
import QED.ChainProof.SetEMirror

/-!
# The fixed link of set (e) from ten family statements

* `FamilyFixedLink P₀ f a` is the statement that a family packet has to prove for the family `f`.
* `SplitLink P₀` is the existence of the split of the level-`1` counterterms by inner topology.
* **`fixedLinkE_of_families`** is **conditional** on both: they give
  `SetERegLink.FixedLinkE P₀ (fun mγ Λ => ∑ f, a f mγ Λ)`.

Mirror symmetry is used once, for the whole set (e) vertex (`SetEMirror.isMirrorRel_setE`). It is
not asked of a family: the mirror image exchanges the families b and e, and d and f.
-/

@[expose] public section

open Complex Filter Topology
open QED.WickModel (Params IsOnePI)

namespace QED.ChainProof.SetEFixed

open QED.ChainProof.RegLink (regParams regFlavors)
open QED.ChainProof.SetESplit (InnerSplit IsInnerSplit)
open QED.ChainProof.SetERegLink (FixedLinkE)

/-- The `ε → 0⁺` limits of the vertex of family `f`, entry by entry, at the parameters `P` (the `ε`
stored in `P` is replaced), the counterterms `D` and the split `x`; `V` is the limit at
`(p', p)`. -/
def FamLimit (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (x : InnerSplit) (f : Fin 10) (p' p : Fin 4 → ℝ)
    (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  EntryLim (fun ε => famVertex { P with ε := ε } Φ D x f) p' p V

/-- **The statement of one family**, at fixed photon regulators. This is what the packet of family
`f` proves; `a` is the contribution of the family to the coefficient of `(α/π)³`.

* `a : ℝ → ℝ → ℝ` is a function of `(m_γ, Λ)`, chosen (with `P₀` and `f`) before every other
  variable. It cannot depend on `M₁`, `M₂`, `c₁`, `c₂`, `D` or `x`.
* `M₁ M₂ c₁ c₂` are the Pauli–Villars regulators of closed loops, with the hypotheses of
  `SetERegLink.FixedLinkE`. No graph of the family has a closed loop; they enter only through
  `regParams`, `regFlavors` and `D`.
* `m_γ`, `Λ` are the photon mass and cutoff, `0 < m_γ < Λ` and `m_γ < 2 m`.
* `D` is any counterterm family renormalized through order `e⁴`. The family reads only its level-`0`
  entries at the open line.
* `x` is the split of the level-`1` counterterms by inner topology (`SetESplit.IsInnerSplit`). The
  family reads its share `x.share f k` in each of the five level-`1` graphs `k`. The
  vacuum-polarization share `s` of `FixedLinkE` is not needed, since `IsInnerSplit` does not read
  it.
* The first conclusion: on the on-shell positive-energy pairs with `q² > 0` the family vertex
  `famVertex` has an `ε → 0⁺` limit, unique and covariant under the Lorentz maps with a spinor
  lift.
* The second conclusion: as `q² → 0⁺`, the Pauli projection of the limit at the canonical pair
  (`p` at rest) tends to `e⁶ a(m_γ, Λ) / (64 π⁶)`, that is `(α/π)³ a`.

Mirror symmetry of the family is not part of the statement. -/
def FamilyFixedLink (P₀ : Params) (f : Fin 10) (a : ℝ → ℝ → ℝ) : Prop :=
  ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 → 0 < mγ → 0 < Λ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
      Graded.IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2 →
    ∀ x : InnerSplit, IsInnerSplit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D x →
      let Lim := FamLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D x f
      CovFamily P₀.m Lim ∧
        Tendsto (CovFamily.pauliAtCanonical Lim P₀.e P₀.m) (𝓝[>] 0)
          (𝓝 (((P₀.e : ℂ) ^ 6 * (a mγ Λ : ℂ)) / (64 * (Real.pi : ℂ) ^ 6)))

/-- **(B0), the split link**: at the data of `SetERegLink.FixedLinkE`, the level-`1` counterterms
have a split by inner topology whose total is the level-`1` remainder of the open line. This is the
input from packet P8. -/
def SplitLink (P₀ : Params) : Prop :=
  ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 → 0 < mγ → 0 < Λ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
      Graded.IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2 →
    ∀ s : ℝ × ℝ × ℝ, ThreeLoop.IsVPShareOnShell (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D s →
      ∃ x : InnerSplit, IsInnerSplit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
          (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D x ∧
        x.total = (D.d₁ (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ).openLine 1 - s.1,
          D.d₂ (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ).openLine 1 - s.2.1,
          D.dm (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ).openLine 1 - s.2.2)

section Limit

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F) (s : ℝ × ℝ × ℝ) (x : InnerSplit)

/-- The ten family vertices (`some f`) and the tree (`none`). -/
noncomputable def famOrTree (ε : ℝ) : Option (Fin 10) → VertexFun
  | some f => famVertex { P with ε := ε } Φ D x f
  | none => treeVertex { P with ε := ε } Φ D

/-- The limits of the set (e) vertex are those of the sum of the families and the tree. -/
theorem isFamilyVertexLimit_eq_entryLim
    (hx : x.total = (D.d₁ Φ.openLine 1 - s.1, D.d₂ Φ.openLine 1 - s.2.1,
      D.dm Φ.openLine 1 - s.2.2)) :
    Graded.IsFamilyVertexLimit P Φ (ThreeLoop.noLoopRemainder D s)
        (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 7 =
      EntryLim fun ε p' p μ => ∑ r, famOrTree P Φ D x ε r p' p μ := by
  refine entryLim_congr (X := fun ε => Graded.familyVertex { P with ε := ε } Φ
    (ThreeLoop.noLoopRemainder D s) (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 7)
    fun p' p μ => ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [familyVertex_setE_eq_families { P with ε := ε } Φ D s hε x hx, Fintype.sum_option, add_comm]
  rfl

end Limit

/-- **(B2) The fixed link of set (e) from the ten families (conditional).** Hypotheses: `hsplit` is
the split of the level-`1` counterterms, proved in `splitLink` (`SetEFixedMain.lean`), and `h f` is
the statement of family `f`. The statements `h f` are not proved one by one:
`QED.ChainProof.SetEHeadline.isFormFactorPair_vertexSetE_pauli_limit` uses `fixedLinkE_of_diagLinks`
(`SetECtTotalLink.lean`), which takes the counterterms of all families together. -/
theorem fixedLinkE_of_families (P₀ : Params) (he : P₀.e ≠ 0) (hsplit : SplitLink P₀)
    {a : Fin 10 → ℝ → ℝ → ℝ} (h : ∀ f, FamilyFixedLink P₀ f (a f)) :
    FixedLinkE P₀ fun mγ Λ => ∑ f, a f mγ Λ := by
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD s hs η hη
  obtain ⟨x, hx, hxt⟩ := hsplit M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD s hs
  have hf := fun f => h f M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD x hx
  have hm : 0 < P₀.m := by linarith
  set P := regParams P₀ M₁ M₂ c₁ c₂ mγ Λ with hP
  set Φ := regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ with hΦ
  have hLim := isFamilyVertexLimit_eq_entryLim P Φ D s x hxt
  have hcov : ∀ r, CovFamily P₀.m (EntryLim fun ε => famOrTree P Φ D x ε r)
    | some f => (hf f).1
    | none => covFamily_treeVertex hm P Φ D
  let b : Option (Fin 10) → ℂ
    | some f => ((P₀.e : ℂ) ^ 6 * (a f mγ Λ : ℂ)) / (64 * (Real.pi : ℂ) ^ 6)
    | none => 0
  have hb : ∀ r, Tendsto (CovFamily.pauliAtCanonical
      (EntryLim fun ε => famOrTree P Φ D x ε r) P₀.e P₀.m) (𝓝[>] 0) (𝓝 (b r))
    | some f => (hf f).2
    | none => tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with Q hQ
        exact (pauliAtCanonical_treeVertex hm P Φ D P₀.e hQ).symm)
  have H := covFamily_sum hm hcov
  have hB := tendsto_pauliAtCanonical_sum hm hcov hb
  rw [← hLim] at H hB
  have hM := SetEMirror.isMirrorRel_setE P Φ D s P₀.m
  obtain ⟨q₀, hq₀, hq⟩ := H.formFactor_pauli_of_tendsto
    (fun _ _ hpq _ hV => H.isMirrorSymmetric_of_mirrorRel hM hpq hV) he hB η hη
  have heC : (P₀.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnorm : 64 * (Real.pi : ℂ) ^ 6 * (∑ r, b r) / (P₀.e : ℂ) ^ 6 =
      ((∑ f, a f mγ Λ : ℝ) : ℂ) := by
    simp only [Fintype.sum_option, b, zero_add, ← Finset.sum_div, ← Finset.mul_sum, ofReal_sum]
    field_simp
  refine ⟨q₀, hq₀, fun p' p hp' hp hp'₀ hp₀ hpos hsmall => ?_⟩
  have hpq : IsPairQ P₀.m p' p := ⟨hp', hp, hp'₀, hp₀, hpos⟩
  refine ⟨H.exists' p' p hpq, fun V hV => ?_⟩
  simpa only [hnorm] using hq p' p hpq hsmall V hV

end QED.ChainProof.SetEFixed

end
