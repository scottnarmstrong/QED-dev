/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEFixedPhysical
import QED.ChainProof.SetEFixedSplit
import QED.ChainProof.SetEMirror

/-!
# The fixed link of set (e) from the diagrams and one counterterm total

`SetEFixed.FamilyFixedLink P₀ f (a f)` contains the counterterm graphs of the family `f`. Only the
sum over `f` is used, so the counterterm graphs can be taken together:

* `FamilyDiagLink P₀ f a`: the statement of `FamilyFixedLink`, with the same hypotheses, for the
  five diagrams of the family `f` alone;
* `CtTotalLink P₀ a`: the same statement for the sum of all counterterm graphs of the ten families;
* `fixedLinkE_of_diagLinks`: `FixedLinkE` from ten `FamilyDiagLink` and one `CtTotalLink`;
* `isFormFactorPair_vertexSetE_pauli_limit_of_diagLinks`: the conclusion of (HE₆), **conditional**
  on these statements and on the inputs of
  `isFormFactorPair_vertexSetE_pauli_limit_of_physicalMasters`.
-/

@[expose] public section

open Complex Filter Topology
open QED.Polylog QED.ThreeLoop
open QED.WickModel (Params IsOnePI)

namespace QED.ChainProof.SetEFixed

open QED.ChainProof.RegLink (regParams regFlavors)
open QED.ChainProof.SetESplit (InnerSplit IsInnerSplit)
open QED.ChainProof.SetERegLink (FixedLinkE)
open QED.ThreeLoopE (setEPhysicalMasters)

section Vertex

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F)

/-- `1/i` times the five diagrams of the family `f`, as a function of `ε`. -/
noncomputable def diagVertex (f : Fin 10) (ε : ℝ) : VertexFun := fun p' p μ =>
  (1 / I) • famDiag { P with ε := ε } Φ D f p' p μ

/-- `1/i` times the sum over the ten families of the graphs with level-`0` counterterms and of the
level-`1` graphs at the shares of the split `x`, as a function of `ε`. -/
noncomputable def ctVertex (x : InnerSplit) (ε : ℝ) : VertexFun := fun p' p μ =>
  (1 / I) • ∑ f, (famCt { P with ε := ε } Φ D f p' p μ +
    famLevelOne { P with ε := ε } Φ D x f p' p μ)

/-- The diagrams, the counterterm total and the tree add up to the families and the tree. -/
theorem sum_diagVertex (x : InnerSplit) (ε : ℝ) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    ∑ f, diagVertex P Φ D f ε p' p μ + ctVertex P Φ D x ε p' p μ =
      ∑ f, famVertex { P with ε := ε } Φ D x f p' p μ := by
  simp only [diagVertex, ctVertex, famVertex, ← Finset.smul_sum, ← smul_add,
    ← Finset.sum_add_distrib, add_assoc]

end Vertex

/-- **The statement of the diagrams of one family**, at fixed photon regulators: `FamilyFixedLink`,
with the same hypotheses and conclusions, for the five diagrams of the family `f` without their
counterterm graphs. The coefficient `a` is a function of `(m_γ, Λ)` only. The diagrams read neither
`D` nor `x`; the hypotheses on them are kept so that the statement is not stronger than needed. -/
def FamilyDiagLink (P₀ : Params) (f : Fin 10) (a : ℝ → ℝ → ℝ) : Prop :=
  ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 → 0 < mγ → 0 < Λ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
      Graded.IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2 →
    ∀ x : InnerSplit, IsInnerSplit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D x →
      let Lim := EntryLim (diagVertex (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D f)
      CovFamily P₀.m Lim ∧
        Tendsto (CovFamily.pauliAtCanonical Lim P₀.e P₀.m) (𝓝[>] 0)
          (𝓝 (((P₀.e : ℂ) ^ 6 * (a mγ Λ : ℂ)) / (64 * (Real.pi : ℂ) ^ 6)))

/-- **The statement of the counterterm total**, at fixed photon regulators: the same as
`FamilyDiagLink`, for the sum of all counterterm graphs (`ctVertex`). -/
def CtTotalLink (P₀ : Params) (a : ℝ → ℝ → ℝ) : Prop :=
  ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 → 0 < mγ → 0 < Λ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
      Graded.IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2 →
    ∀ x : InnerSplit, IsInnerSplit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D x →
      let Lim := EntryLim (ctVertex (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D x)
      CovFamily P₀.m Lim ∧
        Tendsto (CovFamily.pauliAtCanonical Lim P₀.e P₀.m) (𝓝[>] 0)
          (𝓝 (((P₀.e : ℂ) ^ 6 * (a mγ Λ : ℂ)) / (64 * (Real.pi : ℂ) ^ 6)))

/-- **The fixed link of set (e), conditional** on the diagrams of the ten families (`h`) and the
counterterm total (`hct`). -/
theorem fixedLinkE_of_diagLinks (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    {a : Fin 10 → ℝ → ℝ → ℝ} {aCt : ℝ → ℝ → ℝ} (h : ∀ f, FamilyDiagLink P₀ f (a f))
    (hct : CtTotalLink P₀ aCt) :
    FixedLinkE P₀ fun mγ Λ => ∑ f, a f mγ Λ + aCt mγ Λ := by
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD s hs η hη
  obtain ⟨x, hx, hxt⟩ :=
    splitLink P₀ he hm M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD s hs
  have hf := fun f => h f M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD x hx
  have hc := hct M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD x hx
  set P := regParams P₀ M₁ M₂ c₁ c₂ mγ Λ with hP
  set Φ := regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ with hΦ
  let X : Option (Option (Fin 10)) → ℝ → VertexFun
    | some (some f) => diagVertex P Φ D f
    | some none => ctVertex P Φ D x
    | none => fun ε => treeVertex { P with ε := ε } Φ D
  have hLim := (isFamilyVertexLimit_eq_entryLim P Φ D s x hxt).trans
    (entryLim_congr (Y := fun ε p' p μ => ∑ r, X r ε p' p μ) fun p' p μ => .of_forall fun ε => by
      simp only [Fintype.sum_option, X, famOrTree]
      rw [add_comm (ctVertex P Φ D x ε p' p μ), sum_diagVertex])
  have hcov : ∀ r, CovFamily P₀.m (EntryLim (X r))
    | some (some f) => (hf f).1
    | some none => hc.1
    | none => covFamily_treeVertex hm P Φ D
  let b : Option (Option (Fin 10)) → ℂ
    | some (some f) => ((P₀.e : ℂ) ^ 6 * (a f mγ Λ : ℂ)) / (64 * (Real.pi : ℂ) ^ 6)
    | some none => ((P₀.e : ℂ) ^ 6 * (aCt mγ Λ : ℂ)) / (64 * (Real.pi : ℂ) ^ 6)
    | none => 0
  have hb : ∀ r, Tendsto (CovFamily.pauliAtCanonical (EntryLim (X r)) P₀.e P₀.m) (𝓝[>] 0) (𝓝 (b r))
    | some (some f) => (hf f).2
    | some none => hc.2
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
      ((∑ f, a f mγ Λ + aCt mγ Λ : ℝ) : ℂ) := by
    simp only [Fintype.sum_option, b, zero_add, ← Finset.sum_div, ← Finset.mul_sum, ofReal_sum,
      ofReal_add]
    field_simp
    ring
  refine ⟨q₀, hq₀, fun p' p hp' hp hp'₀ hp₀ hpos hsmall => ?_⟩
  have hpq : IsPairQ P₀.m p' p := ⟨hp', hp, hp'₀, hp₀, hpos⟩
  refine ⟨H.exists' p' p hpq, fun V hV => ?_⟩
  simpa only [hnorm] using hq p' p hpq hsmall V hV

variable {l : Filter ℂ} {a : Fin 10 → ℝ → ℝ → ℝ} {aCt : ℝ → ℝ → ℝ} {fin : Fin 10 → ℝ}
  {rm : Fin 10 → ℝ → ℝ → ℂ} {rd dr : Fin 10 → ℂ → ℂ} {c : ℂ} {N : ℂ → ℂ}

/-- **(HE₆) from the diagrams of the ten families and the counterterm total, at the physical masters
(conditional).** Hypotheses:
* `hdiag`: the fixed link of the five diagrams of each family, whose coefficient is `a f`;
* `hct`: the fixed link of the counterterm total, whose coefficient is `aCt`;
* `hmodel`, `hDR`: the model-side limit of the diagrams of each family, and its dimensional limit;
* `hresM`, `hresD`: the sum of the remainders `rm f` **plus the counterterm total**, and the sum of
  the remainders `rd f`, tend to one common finite value `c`, not zero in general;
* `hasm`: the assembly identity, with the physical masters;
* `h1`: the value at `0` of the finite master `I₁`.

They are proved in other files for the data of
`QED.ChainProof.SetEHeadline.isFormFactorPair_vertexSetE_pauli_limit`: `hdiag` in
`QED.ChainProof.SetEThree.familyDiagLink_aSetE`, `hct` in `QED.ChainProof.SetECtProj.ctTotalLink`,
`h1` in `QED.ThreeLoopE.i1PInt_zero`; for the others see
`SetEFam.tendsto_sum_a1SixSetE_of_families`. -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_diagLinks [l.NeBot]
    (hl : l ≤ 𝓝[≠] (0 : ℂ)) (P₀ : Params) (hdiag : ∀ f, FamilyDiagLink P₀ f (a f))
    (hct : CtTotalLink P₀ aCt)
    (hmodel : ∀ f, Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - rm f r.1 r.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - rd f (4 - 2 * ε)) l (𝓝 (fin f : ℂ)))
    (hresM : Tendsto (fun r : ℝ × ℝ => ∑ f, rm f r.1 r.2 + aCt r.1 r.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 c))
    (hresD : Tendsto (fun ε : ℂ => ∑ f, rd f (4 - 2 * ε)) l (𝓝 c))
    (hasm : ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) =
      N ε * QED.ThreeLoopE.setECombination setEPhysicalMasters ε)
    (h1 : QED.ThreeLoopE.i1PInt 0 = QED.ThreeLoopE.setELaurentI1 0)
    (hN : ContinuousAt N 0) (hN0 : N 0 = 1)
    (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (η : ℝ) (hη : 0 < η) :
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D Graded.leptonRep 2) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D Graded.leptonRep 2 →
          (∃ s : ℝ × ℝ × ℝ, IsVPShareOnShell
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D s) ∧
          ∀ s : ℝ × ℝ × ℝ, IsVPShareOnShell
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D s →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) (noLoopRemainder D s)
              (fun C _ => IsOnePI C ∧ IsOpenLineOnly C) 7 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) (noLoopRemainder D s)
              (fun C _ => IsOnePI C ∧ IsOpenLineOnly C) 7 p' p V →
              (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 -
                  (QED.ThreeLoop.a1SixSetE : ℂ)‖ < η :=
  SetEFam.isFormFactorPair_vertexSetE_pauli_limit_of_families hl P₀
    (a := fun f mγ Λ => a f mγ Λ + if f = 0 then aCt mγ Λ else 0)
    (rm := fun f mγ Λ => rm f mγ Λ + if f = 0 then (aCt mγ Λ : ℂ) else 0)
    (by simpa [Finset.sum_add_distrib] using fixedLinkE_of_diagLinks P₀ he hm hdiag hct)
    (fun f => (hmodel f).congr fun r => by split_ifs <;> push_cast <;> ring) hDR
    (by simpa [Finset.sum_add_distrib] using hresM) hresD hasm
    (QED.ThreeLoopE.setEPhysicalMasters_expansions_of_I1 h1) hN hN0 he hm η hη

end QED.ChainProof.SetEFixed

end
