/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossFinal
public import QED.ChainProof.SetEThreeF3a
public import QED.ChainProof.SetEThreeF3b
public import QED.ChainProof.SetEThreeF3d
public import QED.ChainProof.SetEThreeF3g
public import QED.ChainProof.SetEThreeF3h
public import QED.ChainProof.SetEThreeF3i
public import QED.ChainProof.SetEThreeF3j
import QED.ChainProof.SetEMirrorDiag
import QED.ChainProof.SetEThreeBridge
import QED.ChainProof.SetEThreeContour
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The links of the ten families, with explicit values

* `aF3a`, …, `aF3j`: the values of the diagrams, real regulated integrals (`setEVal`) of the
  unsubtracted densities, which are the first terms of the subtracted ones (`aSharp_eq_first`, …).
* `familyDiagLink_f3x`, `familyDiagLink_aSetE`: the links with these values, for `P₀.e ≠ 0` and
  `0 < P₀.m`. The contour part is `contourForm`; f3e and f3f are the mirror images of f3b and f3d.
* `isFormFactorPair_vertexSetE_pauli_limit_of_remainders`: the conditional final theorem with
  these values; the statements about the diagrams are no longer hypotheses.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.ThreeLoopE (setEPhysicalMasters)
open QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEShp (setERegulator setEConst setEConst_four)
open QED.ThreeLoopE.SetEF3a QED.ThreeLoopE.SetEF3b QED.ThreeLoopE.SetEF3c QED.ThreeLoopE.SetEF3d
open QED.ThreeLoopE.SetEF3g QED.ThreeLoopE.SetEF3h QED.ThreeLoopE.SetEF3i QED.ThreeLoopE.SetEF3j
open QED.ThreeLoop QED.ChainProof.SetEFixed QED.ChainProof.SetECtProj

namespace QED.ChainProof.SetEThree

/-! ### The densities are real -/

/-- The real numbers in `ℂ`. -/
abbrev reC : Subring ℂ := Complex.ofRealHom.range

theorem ofReal_mem_reC (x : ℝ) : (x : ℂ) ∈ reC := ⟨x, rfl⟩

theorem gInsPow_mem {f : (Fin 9 → ℝ) → ℂ} (hf : ∀ β, f β ∈ reC) (k : Fin 9 → ℕ) (β) :
    gInsPow k f β ∈ reC := by
  have h1 : ∀ i, ∀ g : (Fin 9 → ℝ) → ℂ, (∀ β, g β ∈ reC) → ∀ β, gIns i g β ∈ reC := by
    intro i g hg β
    refine neg_mem ((conj_eq_iff_real.1 ?_).imp fun _ => Eq.symm)
    refine (deriv.star (f := fun t => g (Function.update β i t))).symm.trans
      (congrArg (deriv · _) (funext fun t => ?_))
    obtain ⟨x, hx⟩ := hg (Function.update β i t)
    exact hx ▸ conj_ofReal x
  unfold gInsPow
  induction List.finRange 9 generalizing β with
  | nil => exact hf β
  | cons i l ih => exact Function.Iterate.rec (fun g : _ → ℂ => ∀ β, g β ∈ reC) ih (h1 i) _ β

/-- The density of a link is real, for a real weight and real signs. -/
theorem densThree_mem {n : ℕ} (f : Fin 10) {ext : (Fin n → ℝ) → Fin 9 → ℝ} {w : (Fin n → ℝ) → ℂ}
    {sg : List ℤ → ℂ} {kk : List ℤ → Fin 9 → ℕ} {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}
    {α : Fin n → ℝ} (hw : w α ∈ reC) (hs : ∀ t, sg t ∈ reC) :
    densThree f ext w sg kk (gGauss L e 4) α ∈ reC := by
  have hG : ∀ β, gGauss L e 4 β ∈ reC := fun β => mul_mem ⟨gU L β ^ (-2 : ℤ), by
    rw [show -(4 : ℂ) / 2 = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    exact Complex.ofReal_zpow _ _⟩ ⟨_, rfl⟩
  have hP : ∀ p : Poly, Poly.eval (4 : ℂ) p ∈ reC := fun p => by
    induction p with
    | nil => exact zero_mem _
    | cons a p ih => exact add_mem (intCast_mem _ _) (mul_mem (ofNat_mem _ 4) ih)
  refine mul_mem hw (list_sum_mem fun x hx => ?_)
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
  exact mul_mem (mul_mem (hP _) (hs _)) (gInsPow_mem hG _ _)

/-- The density of the link of the family `f` is `r` times the bare density `B`. -/
abbrev IsBare {n : ℕ} (f : Fin 10) (ν : Fin n → ℕ) (r : ℝ) (B : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ α ∈ posT n, densThree f extT (wT ν) (fun t => (sgT t : ℂ)) (kkT ν)
    (gGauss (lineCo f) (extCo f) 4) α = (r : ℂ) * B α

theorem IsBare.im {n : ℕ} {f : Fin 10} {ν : Fin n → ℕ} {B : (Fin n → ℝ) → ℂ} {r : ℝ}
    (h : IsBare f ν r B) (hr : r ≠ 0) : ∀ α ∈ posT n, (B α).im = 0 := fun α hα => by
  have hw : wT ν α ∈ reC := mul_mem ⟨(∏ i, ((ν i - 1).factorial : ℝ))⁻¹, by simp [facT]⟩
    (prod_mem fun i _ => pow_mem (ofReal_mem_reC _) _)
  obtain ⟨x, hx⟩ := h α hα ▸ densThree_mem f (ext := extT) (kk := kkT ν) (L := lineCo f)
    (e := extCo f) hw fun t => intCast_mem _ (sgT t)
  simpa [hr] using (congrArg Complex.im hx).symm

/-! ### The values of the diagrams of the families -/

/-- The regulated integral `z ∫ B` over `S`, as a real number, for a density `B` real on `S`. -/
noncomputable def setEVal {n : ℕ} (z : ℝ) (ph : Finset (Fin n)) (S : Set (Fin n → ℝ))
    (B : (Fin n → ℝ) → ℂ) (m mγ Λ : ℝ) : ℝ :=
  z * ∫ α in S, setERegulator ph m (mγ, Λ) α * (B α).re

theorem setEVal_eq {n : ℕ} {z : ℝ} {c : ℂ} (hc : c = z) {ph : Finset (Fin n)}
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) {B : (Fin n → ℝ) → ℂ}
    (hB : ∀ α ∈ S, (B α).im = 0) (m mγ Λ : ℝ) : (setEVal z ph S B m mγ Λ : ℂ) =
      c * ∫ α in S, (setERegulator ph m (mγ, Λ) α : ℂ) * B α := by
  rw [setEVal, ofReal_mul, ← integral_complex_ofReal, hc]
  exact congrArg _ (setIntegral_congr_fun hS fun α hα => by
    simp only [ofReal_mul]
    exact congrArg _ (Complex.ext rfl (hB α hα).symm))

theorem setEVal_bare {n : ℕ} {f : Fin 10} {ν : Fin n → ℕ} {B : (Fin n → ℝ) → ℂ} {z : ℝ} {c : ℂ}
    (hc : c = z) (r : ℝ) (h : IsBare f ν r B) {m mγ Λ : ℝ} (hr : r ≠ 0 := by norm_num) :
    (setEVal z (phT n) (posT n) B m mγ Λ : ℂ) =
      c * ∫ α in posT n, (setERegulator (phT n) m (mγ, Λ) α : ℂ) * B α :=
  setEVal_eq hc (measurableSet_posT n) (h.im hr) m mγ Λ

variable (P₀ : Params)

/-- The value of the diagrams of f3a. -/
noncomputable def aF3a := setEVal (1 / 3072) (phT 8) (posT 8) (aTerm .one 4) P₀.m
/-- The value of the diagrams of f3b. -/
noncomputable def aF3b := setEVal (1 / 6144) (phT 7) (posT 7) (bTerm .one false 4) P₀.m
/-- The value of the diagrams of f3c. -/
noncomputable def aF3c := setEVal (1 / 3072) cPhotons cOrth (cBare 4) P₀.m
/-- The value of the diagrams of f3d. -/
noncomputable def aF3d := setEVal (1 / 3072) (phT 8) (posT 8) (dTerm .one 4) P₀.m
/-- The value of the diagrams of f3g. -/
noncomputable def aF3g := setEVal (1 / 6144) (phT 7) (posT 7) (fgTerm .one 4) P₀.m
/-- The value of the diagrams of f3h. -/
noncomputable def aF3h := setEVal (1 / 18432) (phT 6) (posT 6) (fhBare 4) P₀.m
/-- The value of the diagrams of f3i. -/
noncomputable def aF3i := setEVal (1 / 6144) (phT 7) (posT 7) (iTerm .one false 4) P₀.m
/-- The value of the diagrams of f3j. -/
noncomputable def aF3j := setEVal (1 / 12288) jPhotons jdOrth (jBare 4) P₀.m

/-- The values of the ten families: f3e is f3b, and f3f is f3d. -/
noncomputable def aSetE : Fin 10 → ℝ → ℝ → ℝ :=
  ![aF3a P₀, aF3b P₀, aF3c P₀, aF3d P₀, aF3b P₀, aF3d P₀, aF3g P₀, aF3h P₀, aF3i P₀, aF3j P₀]

section Links

variable {P₀} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
include he hm

theorem familyDiagLink_f3a : FamilyDiagLink P₀ 0 (aF3a P₀) :=
  familyDiagLink_f3a_of_contour he hm (contourForm P₀ 0) fun mγ Λ _ _ _ =>
    setEVal_bare rfl (1) fun α hα => by simpa using densThree_f3a hα

theorem familyDiagLink_f3b : FamilyDiagLink P₀ 1 (aF3b P₀) :=
  familyDiagLink_f3b_of_contour he hm (contourForm P₀ 1) fun mγ Λ _ _ _ =>
    setEVal_bare rfl (1 / 2) fun α hα => by push_cast; exact densThree_f3b hα

theorem familyDiagLink_f3c : FamilyDiagLink P₀ 2 (aF3c P₀) :=
  familyDiagLink_f3c_of_contour he hm (contourForm P₀ 2) fun mγ Λ _ _ _ =>
    setEVal_eq setEConst_four cSharp_interior.meas_set (fun α hα => by
      have hw : cW α ∈ reC := prod_mem fun i _ => pow_mem (ofReal_mem_reC _) _
      obtain ⟨x, hx⟩ := densThree_f3c hα ▸ densThree_mem 2 hw fun t => intCast_mem _ (cLiftSign t)
      exact hx ▸ ofReal_im x) _ _ _

theorem familyDiagLink_f3d : FamilyDiagLink P₀ 3 (aF3d P₀) :=
  familyDiagLink_f3d_of_contour he hm (contourForm P₀ 3) fun mγ Λ _ _ _ =>
    setEVal_bare setEConst_four (1) fun α hα => by simpa using densThree_f3d hα

theorem familyDiagLink_f3g : FamilyDiagLink P₀ 6 (aF3g P₀) :=
  familyDiagLink_f3g_of_contour he hm (contourForm P₀ 6) fun mγ Λ _ _ _ =>
    setEVal_bare rfl (1 / 2) fun α hα => by push_cast; exact densThree_f3g hα

theorem familyDiagLink_f3h : FamilyDiagLink P₀ 7 (aF3h P₀) :=
  familyDiagLink_f3h_of_contour he hm (contourForm P₀ 7) fun mγ Λ _ _ _ =>
    setEVal_bare linkConst_f3h.2 (1 / 6) fun α hα => by push_cast; exact densThree_f3h hα

theorem familyDiagLink_f3i : FamilyDiagLink P₀ 8 (aF3i P₀) :=
  familyDiagLink_f3i_of_contour he hm (contourForm P₀ 8) fun mγ Λ _ _ _ =>
    setEVal_bare linkConst_f3i.2 (1 / 2) fun α hα => by push_cast; exact densThree_f3i hα

theorem familyDiagLink_f3j : FamilyDiagLink P₀ 9 (aF3j P₀) :=
  familyDiagLink_f3j_of_contour he hm (contourForm P₀ 9) fun mγ Λ _ _ _ =>
    setEVal_eq linkConst_f3j.2 jSharp_interior.meas_set (fun α hα => IsBare.im (r := 1 / 4)
      (fun α hα => by push_cast; exact densThree_f3j hα) (by norm_num) α (mem_jdOrth.1 hα)) _ _ _

/-- **The links of the ten families**, with explicit values and without hypotheses on the diagrams.
For f3e and f3f they come from f3b and f3d by the mirror symmetry. -/
theorem familyDiagLink_aSetE : ∀ f, FamilyDiagLink P₀ f (aSetE P₀ f) :=
  SetEMirror.familyDiagLink_of_eight P₀ (fun f h4 h5 => by
    fin_cases f
    exacts [familyDiagLink_f3a he hm, familyDiagLink_f3b he hm, familyDiagLink_f3c he hm,
      familyDiagLink_f3d he hm, absurd rfl h4, absurd rfl h5, familyDiagLink_f3g he hm,
      familyDiagLink_f3h he hm, familyDiagLink_f3i he hm, familyDiagLink_f3j he hm]) rfl rfl

end Links

/-! ### The unsubtracted density is the first term of the subtracted density -/

theorem aSharp_eq_first (d α) : aSharp d α = aTerm .one d α - (aTerm .a d α + aTerm .b d α +
    aTerm .p d α + aTerm .q d α - aTerm .ab d α - aTerm .pa d α - aTerm .qb d α) := by
  unfold aSharp; ring

theorem bSharp_eq_first (d α) : bSharp d α = bTerm .one false d α - (bTerm .one true d α +
    bPair .p d α + bPair .b d α + bPair .d d α + bPair .e d α - bPair .be d α - bPair .de d α) := by
  simp only [bSharp, bPair]; ring

theorem cSharp_eq_first (d α) : cSharp d α = cBare d α - (cTermSharpP d α + cTermSharpQ d α) := by
  unfold cSharp; ring

theorem dSharp_eq_first (d α) : dSharp d α = dTerm .one d α - (dTerm .a d α + dTerm .p d α +
    dTerm .q d α - dTerm .pa d α - dTerm .qa d α) := by unfold dSharp; ring

theorem fgSharp_eq_first (d α) : fgSharp d α = fgTerm .one d α - (fgTerm .a d α + fgTerm .p d α +
    fgTerm .q d α - fgTerm .pa d α - fgTerm .qa d α + fgTerm .d d α - fgTerm .ad d α) := by
  unfold fgSharp; ring

theorem iSharp_eq_first (d α) : iSharp d α = iTerm .one false d α - (iTerm .a false d α +
    iTerm .b false d α + iTerm .p false d α - iTerm .pa false d α - iTerm .pb false d α +
    iUV true d α) := by simp only [iSharp, iUV]; ring

theorem fhSharp_eq_first (d α) : fhSharp d α = fhBare d α - (fhTermUv .a d α + fhTermUv .b d α -
    fhTermUv .ab d α + (fhTermC .one d α - fhTermC .a d α - fhTermC .b d α + fhTermC .ab d α) -
    fhSoft d α - fhSoft d (fhSwap α)) := by unfold fhSharp; ring

theorem jSharp_eq_first (d) {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) : jSharp d α = jBare d α +
    (JForest.all.tail.map fun S => (-1) ^ S.card * jsTerm S d α).sum := by
  rw [← jsTerm_one d h]
  simp [jSharp, JForest.all, JForest.card, JForest.hasP, JForest.hasA, JForest.hasC, JForest.hasD]

/-! ### The conditional final theorem -/

/-- **(HE₆), conditional, without hypotheses on the diagrams.** This is
`SetECross.isFormFactorPair_vertexSetE_pauli_limit_of_cross` with `a` the values `aSetE P₀`, so that
`ha` and `hdiag` are proved. The other hypotheses are unchanged: `hmodel`, `hDR`, `hcross`, `hasm`,
`h1`, and the conditions `hfin`, `hrm`, `hrd`, `hdr`, `hN`, `hN0`, `hl` on the data `fin`, `rm`,
`rd`, `dr`, `N`, `l`. As there, `hcross` is as strong as the conclusion, given the other hypotheses.
The data are chosen in
`QED.ChainProof.SetECrossDom.isFormFactorPair_vertexSetE_pauli_limit_of_dominated`; its docstring
says where the hypotheses that remain there are proved. -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_remainders {l : Filter ℂ}
    {fin : Fin 10 → ℝ} {rm : Fin 10 → ℝ → ℝ → ℂ} {rd dr : Fin 10 → ℂ → ℂ} {N : ℂ → ℂ} [l.NeBot]
    (hl : l ≤ 𝓝[≠] (0 : ℂ)) (P₀ : Params) (hfin : fin 4 = fin 1 ∧ fin 5 = fin 3)
    (hrm : rm 4 = rm 1 ∧ rm 5 = rm 3) (hrd : rd 4 = rd 1 ∧ rd 5 = rd 3)
    (hdr : dr 4 = dr 1 ∧ dr 5 = dr 3)
    (hmodel : ∀ f, f ≠ 4 → f ≠ 5 → Tendsto
      (fun r : ℝ × ℝ => (aSetE P₀ f r.1 r.2 : ℂ) - rm f r.1 r.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, f ≠ 4 → f ≠ 5 → Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - rd f (4 - 2 * ε)) l
      (𝓝 (fin f : ℂ)))
    (hcross : Tendsto
      (fun z : (ℝ × ℝ) × ℂ =>
        (∑ f, rm f z.1.1 z.1.2 + ctCoeff P₀ z.1.1 z.1.2) - ∑ f, rd f (4 - 2 * z.2))
      ((𝓝[>] 0 ×ˢ atTop) ×ˢ l) (𝓝 0))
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
                  (QED.ThreeLoop.a1SixSetE : ℂ)‖ < η := by
  exact SetECross.isFormFactorPair_vertexSetE_pauli_limit_of_cross hl P₀ ⟨rfl, rfl⟩ hfin hrm hrd
    hdr (fun f _ _ => familyDiagLink_aSetE he hm f) hmodel hDR hcross hasm h1 hN hN0 he hm η hη

end QED.ChainProof.SetEThree

end
