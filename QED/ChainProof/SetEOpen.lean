/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossBG
public import QED.ChainProof.SetECrossDeduce
public import QED.ChainProof.SetECtDensModel
public import QED.ChainProof.SetEFamBG
public import QED.ChainProof.SetELetFamAD
public import QED.ChainProof.SetELetFamC
public import QED.ChainProof.SetELetFamH
public import QED.ChainProof.SetELetFamI
public import QED.ChainProof.SetELetFamJ
public import QED.ChainProof.SetELetterOk
public import QED.ChainProof.SetELowA2
public import QED.ChainProof.SetELowJ2
public import QED.ChainProof.SetELowOne
public import QED.ChainProof.SetELowY2
public import QED.ThreeLoopE.SetECtDensInt
public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1TabCorr
public import QED.ThreeLoopE.SetEI1TabWB2
import QED.ChainProof.SetEFinal
import QED.ThreeLoopE.SetECtDensCont
import QED.ThreeLoopE.SetECtDensOneInt
import QED.ThreeLoopE.SetECtDensVal
import QED.ThreeLoopE.SetEI1Pieces

/-!
# Everything that is still open for (HE₆)

`isFormFactorPair_vertexSetE_pauli_limit_of_open` is (HE₆) for the counterterm density `ctDens`.
Besides `e ≠ 0` and `0 < m`, its hypotheses are the statements that are not proved yet:

* nine relations between functions of two photon parameters: `RelSharpB`, `RelSharpG`,
  `RelMassA`, `RelMassB`, `RelSoftA`, `RelSoftB` (`SetELetterOk.lean`), and `RelHardB`,
  `RelHardIA`, `RelHardIB` (`SetELetterRel.lean`);
* `I1H7` to `I1H11`: the open pieces of the master `I₁`.

The values of the letters and of the six lower functions are `closedVals.W`; all of them are proved.
-/

public section

open MeasureTheory Set Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.DimReg.DilVal QED.ThreeLoop QED.ThreeLoopE
open QED.ChainProof.SetEThree QED.ChainProof.SetEFixed QED.ChainProof.SetECrossDom
open QED.ChainProof.SetECtProj QED.ThreeLoopE.SetEShp

namespace QED.ChainProof.SetECrossMaj

/-- **The hypotheses of the deduction**, from the nine open relations. -/
theorem letterIds_of_rel (hB : RelSharpB) (hG : RelSharpG) (mA : RelMassA) (mB : RelMassB)
    (sA : RelSoftA) (sB : RelSoftB) (kB : RelHardB) (kIA : RelHardIA) (kIB : RelHardIB) :
    LetterIds ctDens termB termG closedVals.W where
  famA := famA rfl
  famB := famB rfl
  famC := famC rfl
  famD := famD rfl
  famG := famG rfl
  famH := famH rfl
  famI := famI rfl
  famJ := famJ_of_open F3j.letter_P F3j.letter_A rfl
  lowJ₁ := lowJ₁_eq rfl
  lowF := lowF_eq rfl
  lowF' := lowF'_eq rfl
  lowJ₂ := lowJ₂_eq rfl
  lowY₂ := lowY₂_eq rfl
  lowA₂ := lowA₂_eq rfl
  alg := letterAlg_closed hB hG mA mB sA sB kB kIA kIB

/-- **(HE₆), conditional on the statements that are still open.** -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_open
    {WB1 : ℝ → ℝ → ℝ → ℝ} {WB3gt WB3lt : ℝ → ℝ} {bGt bLt : ℝ} (P₀ : Params)
    (hB : RelSharpB) (hG : RelSharpG) (mA : RelMassA) (mB : RelMassB)
    (sA : RelSoftA) (sB : RelSoftB) (kB : RelHardB) (kIA : RelHardIA) (kIB : RelHardIB)
    (i7 : I1H7 WB1) (i8 : I1H8 WB1 i1TabWB2) (i9 : I1H9 i1TabWB2 WB3gt WB3lt)
    (i10 : I1H10 i1TabWB2 i1TabCorr) (i11 : I1H11 WB3gt WB3lt bGt bLt i1TabCorr)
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
  exact isFormFactorPair_vertexSetE_pauli_limit_of_ct P₀ (isCtDensity_ctDens P₀ he)
    tendsto_ctDens_irrNearNeg (crossB_dom_of_sum crossSum_bg_dom
      (crossEq_of_letters (letterIds_of_rel hB hG mA mB sA sB kB kIA kIB)))
    (i1PInt_zero_of_open_pieces i7 i8 i9 i10 i11) he hm η hη

end QED.ChainProof.SetECrossMaj
