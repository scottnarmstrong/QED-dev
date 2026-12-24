/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtTotalReal
public import QED.ChainProof.SetECtTotalWard
import QED.ChainProof.SetECtTotalIndep
import QED.GradedProof.RPi4Setup

/-!
# The counterterm total of set (e) at fixed photon regulators

* `ctSplitTotal P₀ m_γ Λ`: the total `(δ₁, δ₂, δ_m)` of the level-`1` counterterms of the open line
  without closed fermion loop, in units of `e⁴`. It is defined by a choice of the closed-loop
  regulators and of `D`; `ctSplitTotal_eq` says that every choice gives the same value.
* `ctTotalValue P₀ m_γ Λ`: the explicit value of the counterterm total,
  `e⁻¹ (m⁸ ∑ₛ twoPv s ![δ, δ_m - δ] + m⁴ onePv ![0, 0, (δ_m - δ)²] + m⁴ onePv ![δ', δ_m' - δ', 0])`
  with the on-shell values `δ`, `δ_m` of order `e²` and the level-`1` values `δ'`, `δ_m'`.
* `ctCoeff P₀ m_γ Λ`: the coefficient of `(α/π)³`, a real number.
* **`ctTotalLink`**: `CtTotalLink P₀ (ctCoeff P₀)`, without open hypotheses.
* `isFormFactorPair_vertexSetE_pauli_limit_of_diagrams`: the conclusion of (HE₆), **conditional** on
  the diagrams of the ten families and the limit, assembly and master inputs.

Nothing is said about the limits `m_γ → 0`, `Λ → ∞`.
-/

public section

open Complex Filter Topology
open QED.WickModel (Params onShellδ₂ onShellδm)

namespace QED.ChainProof.SetECtProj

open QED.ChainProof.RegLink (regParams regFlavors)
open QED.ChainProof.SetESplit (InnerSplit IsInnerSplit)
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.ChainProof.SetEFixed

/-- `x` is the split of the level-`1` counterterms for some admissible closed-loop regulators and
some counterterms renormalized through order `e⁴`. -/
def IsCtSplit (P₀ : Params) (mγ Λ : ℝ) (x : InnerSplit) : Prop :=
  ∃ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ ∧ P₀.m < M₂ ∧ 1 + c₁ + c₂ = 0 ∧
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 ∧
    ∃ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
      Graded.IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2 ∧
      IsInnerSplit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D x

/-- **The split does not depend on the closed-loop regulators or on `D`.** -/
theorem IsCtSplit.unique {P₀ : Params} (he : P₀.e ≠ 0) {mγ Λ : ℝ} (hmγ : 0 < mγ) (hΛ : 0 < Λ)
    (hm2 : mγ < 2 * P₀.m) {x x' : InnerSplit} (hx : IsCtSplit P₀ mγ Λ x)
    (hx' : IsCtSplit P₀ mγ Λ x') : x = x' := by
  obtain ⟨M₁, M₂, c₁, c₂, hM₁, hM₂, -, -, D, hD, hx⟩ := hx
  obtain ⟨M₁', M₂', c₁', c₂', hM₁', hM₂', hPV₁', hPV₂', D', hD', hx'⟩ := hx'
  have hm : 0 < P₀.m := by linarith
  have h2 : P₀.e ^ 2 ≠ 0 := pow_ne_zero _ he
  obtain ⟨a1, a2, a3⟩ := level_zero he hM₁ hM₂ hmγ hΛ hm2 hD
  obtain ⟨b1, b2, b3⟩ := level_zero he hM₁' hM₂' hmγ hΛ hm2 hD'
  have hr := QED.GradedProof.RPi4.leptonRep_idem (n := 0)
  refine innerSplit_unique (P := regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (P' := regParams P₀ M₁' M₂' c₁' c₂' mγ Λ) (Φ := regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (Φ' := regFlavors P₀ M₁' M₂' c₁' c₂' mγ Λ) (D := D) (D' := D')
    ⟨rfl, rfl, rfl, rfl, rfl, mul_left_cancel₀ h2 (b1.trans a1.symm),
    mul_left_cancel₀ h2 (b2.trans a2.symm), mul_left_cancel₀ h2 (b3.trans a3.symm)⟩ hm
    (QED.GradedProof.RPi4.le_leptonFlavors_mass (regParams P₀ M₁' M₂' c₁' c₂' mγ Λ)
      (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hM₁' hM₂' (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
      (fun ℓ => ℓ.elim0)) hmγ hΛ
    (QED.GradedProof.GEx2.sum_eq_zero_of_blocks Graded.leptonRep hr _
      (QED.GradedProof.RPi4.leptonFlavors_blockPV₁ (regParams P₀ M₁' M₂' c₁' c₂' mγ Λ)
        (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hPV₁' (fun ℓ => ℓ.elim0)))
    (QED.GradedProof.GEx2.sum_eq_zero_of_blocks Graded.leptonRep hr _
      (QED.GradedProof.RPi4.leptonFlavors_blockPV₂ (regParams P₀ M₁' M₂' c₁' c₂' mγ Λ)
        (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hPV₂' (fun ℓ => ℓ.elim0))) he hx hx'

open Classical in
/-- The total `(δ₁, δ₂, δ_m)` of the split of the level-`1` counterterms, in units of `e⁴`; `0` if
there is no admissible datum. -/
noncomputable def ctSplitTotal (P₀ : Params) (mγ Λ : ℝ) : ℝ × ℝ × ℝ :=
  if h : ∃ x, IsCtSplit P₀ mγ Λ x then h.choose.total else 0

/-- **Every admissible datum gives the value `ctSplitTotal`.** -/
theorem ctSplitTotal_eq {P₀ : Params} (he : P₀.e ≠ 0) {mγ Λ : ℝ} (hmγ : 0 < mγ) (hΛ : 0 < Λ)
    (hm2 : mγ < 2 * P₀.m) {x : InnerSplit} (hx : IsCtSplit P₀ mγ Λ x) :
    ctSplitTotal P₀ mγ Λ = x.total := by
  have h : ∃ x, IsCtSplit P₀ mγ Λ x := ⟨x, hx⟩
  rw [ctSplitTotal, dite_eq_left h, IsCtSplit.unique he hmγ hΛ hm2 h.choose_spec hx]

/-- **The value of the counterterm total**: the limit of the Pauli projection of the sum of all
counterterm graphs, before the factor `1/i`. -/
noncomputable def ctTotalValue (P₀ : Params) (mγ Λ : ℝ) : ℂ :=
  let Q := photonParams P₀ mγ Λ
  let δ := onShellδ₂ Q
  let δm := onShellδm Q
  let δ' := P₀.e ^ 4 * (ctSplitTotal P₀ mγ Λ).2.1
  let δm' := P₀.e ^ 4 * (ctSplitTotal P₀ mγ Λ).2.2
  (P₀.e : ℂ)⁻¹ * ((P₀.m : ℂ) ^ 8 * ∑ s, twoPv Q s ![(δ : ℂ), δm - δ] +
    (P₀.m : ℂ) ^ 4 * onePv Q ![0, 0, (δm - δ : ℂ) ^ 2] +
    (P₀.m : ℂ) ^ 4 * onePv Q ![(δ' : ℂ), δm' - δ', 0])

/-- **The coefficient of `(α/π)³` of the counterterm total** at the photon regulators `m_γ`, `Λ`.
The value `ctTotalValue` is `i` times a real number, so no information is lost in the imaginary
part. -/
noncomputable def ctCoeff (P₀ : Params) (mγ Λ : ℝ) : ℝ :=
  64 * Real.pi ^ 6 / P₀.e ^ 6 * (ctTotalValue P₀ mγ Λ).im

/-- **The counterterm total of set (e)**, at fixed photon regulators. -/
theorem ctTotalLink (P₀ : Params) (he : P₀.e ≠ 0) : CtTotalLink P₀ (ctCoeff P₀) := by
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD x hx
  have hm : 0 < P₀.m := by linarith
  set P := regParams P₀ M₁ M₂ c₁ c₂ mγ Λ with hP
  set Φ := regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ with hΦ
  obtain ⟨a1, a2, a3⟩ := level_zero he hM₁ hM₂ hmγ hΛ hm2 hD
  have hw := total_ward he hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hm2 hD hx
  have ht := ctSplitTotal_eq he hmγ hΛ hm2 ⟨M₁, M₂, c₁, c₂, hM₁, hM₂, hPV₁, hPV₂, D, hD, hx⟩
  obtain ⟨hc, hl⟩ := tendsto_ctVertex P Φ D (hM := hm) hmγ hΛ P₀.e x
  refine ⟨hc, ?_⟩
  set Q₀ := ctParamsLevel P Φ D 0 with hQ₀
  set Q₁ := ctParamsLevel P Φ (atLevelOne D x.total) 1 with hQ₁
  have d1 : Q₀.δ₁ = onShellδ₂ (photonParams P₀ mγ Λ) := a1
  have d2 : Q₀.δ₂ = onShellδ₂ (photonParams P₀ mγ Λ) := a2
  have d3 : Q₀.δm = onShellδm (photonParams P₀ mγ Λ) := a3
  have f1 : Q₁.δ₁ = P₀.e ^ 4 * x.total.1 := by
    simp [hQ₁, ctParamsLevel, atLevelOne, Graded.Counterterms.withLevel, hP, regParams]
  have f2 : Q₁.δ₂ = P₀.e ^ 4 * x.total.2.1 := by
    simp [hQ₁, ctParamsLevel, atLevelOne, Graded.Counterterms.withLevel, hP, regParams]
  have f3 : Q₁.δm = P₀.e ^ 4 * x.total.2.2 := by
    simp [hQ₁, ctParamsLevel, atLevelOne, Graded.Counterterms.withLevel, hP, regParams]
  have hW : (P₀.e : ℂ)⁻¹ * ctW Q₀ Q₁ = ctTotalValue P₀ mγ Λ := by
    rw [ctW_of_ward (d1.trans d2.symm) (by rw [f1, f2, hw]), d2, d3, f2, f3, ← ht]
    rfl
  have hI : ctTotalValue P₀ mγ Λ = I * ((ctTotalValue P₀ mγ Λ).im : ℂ) := by
    refine eq_I_mul_im ?_
    rw [← hW, map_mul, map_inv₀, conj_ofReal, conj_ctW]
    ring
  have heC : (P₀.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hv : 1 / I * ((P₀.e : ℂ)⁻¹ * ctW Q₀ Q₁) =
      ((P₀.e : ℂ) ^ 6 * (ctCoeff P₀ mγ Λ : ℂ)) / (64 * (Real.pi : ℂ) ^ 6) := by
    rw [hW, hI, ctCoeff]
    push_cast
    field_simp
  exact hv ▸ hl

/-- The fixed link of set (e), **conditional** on the diagrams of the ten families alone. -/
theorem fixedLinkE_of_diagrams (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    {a : Fin 10 → ℝ → ℝ → ℝ} (h : ∀ f, FamilyDiagLink P₀ f (a f)) :
    SetERegLink.FixedLinkE P₀ fun mγ Λ => ∑ f, a f mγ Λ + ctCoeff P₀ mγ Λ :=
  fixedLinkE_of_diagLinks P₀ he hm h (ctTotalLink P₀ he)

section Final

open QED.Polylog QED.ThreeLoop
open QED.WickModel (IsOnePI)
open QED.ThreeLoopE (setEPhysicalMasters)

variable {l : Filter ℂ} {a : Fin 10 → ℝ → ℝ → ℝ} {fin : Fin 10 → ℝ}
  {rm : Fin 10 → ℝ → ℝ → ℂ} {rd dr : Fin 10 → ℂ → ℂ} {c : ℂ} {N : ℂ → ℂ}

/-- **(HE₆) from the diagrams of the ten families, at the physical masters (conditional).** This is
`isFormFactorPair_vertexSetE_pauli_limit_of_diagLinks` with the counterterm total proved
(`ctTotalLink`) and its coefficient explicit. The other hypotheses are those of that theorem:
`hdiag`, `hmodel`, `hDR`, `hresM` (which contains `ctCoeff`), `hresD`, `hasm` and `h1`. Its
docstring describes them and says where they are proved. -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_diagrams [l.NeBot]
    (hl : l ≤ 𝓝[≠] (0 : ℂ)) (P₀ : Params) (hdiag : ∀ f, FamilyDiagLink P₀ f (a f))
    (hmodel : ∀ f, Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - rm f r.1 r.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - rd f (4 - 2 * ε)) l (𝓝 (fin f : ℂ)))
    (hresM : Tendsto (fun r : ℝ × ℝ => ∑ f, rm f r.1 r.2 + ctCoeff P₀ r.1 r.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 c))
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
  isFormFactorPair_vertexSetE_pauli_limit_of_diagLinks hl P₀ hdiag (ctTotalLink P₀ he) hmodel hDR
    hresM hresD hasm h1 hN hN0 he hm η hη

end Final

end QED.ChainProof.SetECtProj

end
