/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
import QED.ChainProof.SetEDensityFinal
import QED.ChainProof.SetERegContBare
import QED.ChainProof.SetERegIntBare
import QED.ThreeLoopE.SetEF3cBareVal

/-!
# (HE₆) from the counterterm density and the value of `I₁` (conditional)

* `hasValC_f3cJ`: the value of the unsubtracted density of f3c.
* `isFormFactorPair_vertexSetE_pauli_limit_of_ct`: the final theorem. Its hypotheses are about the
  counterterm density `ct` and the value of `I₁` only. The joint integrability of the regulated bare
  densities, their continuity at `d = 4`, their values for `d > 4` and the assembly of the ten
  families are proved.
-/

public section

open Complex MeasureTheory Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.DimReg QED.DimReg.DilVal QED.Algebra.IBPCert QED.ThreeLoopE QED.ThreeLoopE.SetECert
open QED.ThreeLoop QED.ChainProof.SetEThree QED.ChainProof.SetEFixed
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ChainProof.SetECrossDom

/-- The unsubtracted density of f3c has its target value for irrational `d > 4`. -/
theorem hasValC_f3cJ : HasValC (setETargetValue f3c f3cTarget f3cJ) :=
  fun _ hd h4 => hasVal_cBare hd h4

/-- **(HE₆), conditional on the counterterm density `ct` and on the value of `I₁`.**

**Hypotheses of this theorem.** They are proved in other files for the density `ctDens` and used in
`QED.ChainProof.SetEHeadline.isFormFactorPair_vertexSetE_pauli_limit`:
* `hct`: `ct` is a counterterm density (measurable; at `d = 4` integrable against the regulator,
  with integral the counterterm total of the model; for irrational `d > 4` of value `setECtDR d`);
  proved in `isCtDensity_ctDens`;
* `hcont`: `ct d` tends to `ct 4` at each point, for `d = 4 - 2 ε` along `irrNearNeg`;
  proved in `QED.ThreeLoopE.tendsto_ctDens_irrNearNeg`;
* `hdom`: at almost every point one integrable majorant bounds `crossB ct d`, the mean over the
  photon names of the ten bare densities plus `ct d`, for all irrational `d ∈ (4, 4 + r)`;
  proved by `crossB_dom_of_sum` with `crossSum_bg_dom` and `letterIds_closed`;
* `h1`: the value of `I₁` at `ε = 0`; proved in `QED.ThreeLoopE.i1PInt_zero`. -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_ct {ct : ℂ → (Fin 3 → ℝ) → ℂ}
    (P₀ : Params) (hct : IsCtDensity P₀ ct)
    (hcont : ∀ a ∈ orth (Fin 3),
      Tendsto (fun ε : ℂ => ct (4 - 2 * ε) a) irrNearNeg (𝓝 (ct 4 a)))
    (hdom : ∃ r > 0, ∃ Q : (Fin 3 → ℝ) → ℝ, IntegrableOn Q (orth (Fin 3)) ∧
      ∀ᵐ a ∂volume.restrict (orth (Fin 3)), ∀ d : ℝ, Irr (d : ℂ) → 4 < d → d < 4 + r →
        ‖crossB ct d a‖ ≤ Q a)
    (h1 : QED.ThreeLoopE.i1PInt 0 = QED.ThreeLoopE.setELaurentI1 0)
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
  exact isFormFactorPair_vertexSetE_pauli_limit_of_density P₀
    ⟨hdom, ae_restrict_of_forall_mem measurableSet_orth (tendsto_crossB hcont)⟩ (bareRegInt P₀) hct
    hasValC_f3cJ h1 he hm η hη

end QED.ChainProof.SetECrossDom
