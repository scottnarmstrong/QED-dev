/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDeduce
public import QED.ChainProof.SetECrossBG
public import QED.ThreeLoopE.SetECtDensInt
public import QED.ThreeLoopE.SetEI1Final
import QED.ChainProof.SetEFinal
import QED.ThreeLoopE.SetECtDensCont
import QED.ThreeLoopE.SetECtDensOneInt
import QED.ThreeLoopE.SetECtDensVal
import QED.ThreeLoopE.SetEI1Pieces

/-!
# Everything that is still open for (HE₆)

`isFormFactorPair_vertexSetE_pauli_limit_of_open` is (HE₆) for the counterterm density `ctDens`. Its
hypotheses are the statements that are not proved yet, and nothing else:

* `CtTwoOpen P₀`: the four two-loop factors of `ctDens` at `d = 4` are integrable against the
  regulator;
* `CtModelOpen P₀`: the regulated integral of `ctDens` at `d = 4` is the counterterm total of the
  model;
* `LetterIds ctDens termB termG W`: the values of the letters and the algebraic statement;
* `I1H2`, `I1H4` to `I1H11`: the open pieces of the master `I₁`.
-/

public section

open MeasureTheory Set Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.DimReg.DilVal QED.ThreeLoop QED.ThreeLoopE
open QED.ChainProof.SetEThree QED.ChainProof.SetEFixed QED.ChainProof.SetECrossDom
open QED.ChainProof.SetECtProj QED.ThreeLoopE.SetEShp

namespace QED.ChainProof.SetECrossMaj

/-- **Open.** The two-loop factors of `ctDens` at `d = 4` are integrable against the regulator. -/
@[expose] def CtTwoOpen (P₀ : Params) : Prop :=
  ∀ mγ Λ : ℝ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ g ∈ [ctF₂ 4, ctS₂ 4, ctV0Two 4, ctV1Two 4], CtTwoInt (mγ / P₀.m) (Λ / P₀.m) g

/-- **Open.** The regulated integral of `ctDens` at `d = 4` is the counterterm total of the model;
the field `model` of `IsCtDensity`. -/
@[expose] def CtModelOpen (P₀ : Params) : Prop :=
  ∀ mγ Λ : ℝ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (ctCoeff P₀ mγ Λ : ℂ) = setEConst 4 *
    ∫ a in orth (Fin 3), (setERegulator Finset.univ P₀.m (mγ, Λ) a : ℂ) * ctDens 4 a

/-- `ctDens` is a counterterm density, from the two open statements about it. -/
theorem isCtDensity_ctDens {P₀ : Params} (hm : 0 < P₀.m) (h2 : CtTwoOpen P₀)
    (hM : CtModelOpen P₀) : IsCtDensity P₀ ctDens where
  meas d := measurable_ctDens d
  integrable mγ Λ h0 h1 h3 := integrableOn_ctDens
    (ctOneInt_factors (div_pos h0 hm) (div_lt_div_of_pos_right h1 hm)) (h2 mγ Λ h0 h1 h3)
  model := hM
  value _ hd h4 := CtVal.hasVal_ctDens hd h4

/-- **(HE₆), conditional on the statements that are still open.** -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_open {W : LetterVals}
    {WA2 : ℝ → ℝ → ℝ} {WA3 : ℝ → ℝ} {WB1 : ℝ → ℝ → ℝ → ℝ} {WB2 : ℝ → ℝ → ℝ}
    {WB3gt WB3lt : ℝ → ℝ} {bGt bLt corr : ℝ} (P₀ : Params)
    (hTwo : CtTwoOpen P₀) (hModel : CtModelOpen P₀) (hLetters : LetterIds ctDens termB termG W)
    (i2 : I1H2) (i4 : I1H4 WA2) (i5 : I1H5 WA2 WA3) (i6 : I1H6) (i7 : I1H7 WB1)
    (i8 : I1H8 WB1 WB2) (i9 : I1H9 WB2 WB3gt WB3lt) (i10 : I1H10 WB2 corr)
    (i11 : I1H11 WB3gt WB3lt bGt bLt corr)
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
  exact isFormFactorPair_vertexSetE_pauli_limit_of_ct P₀ (isCtDensity_ctDens hm hTwo hModel)
    tendsto_ctDens_irrNearNeg (crossB_dom_of_sum crossSum_bg_dom (crossEq_of_letters hLetters))
    (i1PInt_zero_of_open_pieces i2 i4 i5 i6 i7 i8 i9 i10 i11) he hm η hη

end QED.ChainProof.SetECrossMaj
