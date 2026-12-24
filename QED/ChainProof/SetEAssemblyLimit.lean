/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetERegLink
public import QED.ThreeLoopE.SetEMasters
import QED.ChainProof.SetEFamilyLimits

/-!
# The set (e) regulator limit from ten family limits (route K, conditional glue)

* `a1SixSetE_eq`: the closed form `QED.ThreeLoopE.a1SixSetE` of the master assembly is the frozen
  constant `QED.ThreeLoop.a1SixSetE`.
* `tendsto_sum_a1SixSetE_of_families`: the joint photon-regulator limit of the sum of ten family
  coefficients, from the model-side and dimensional-regularization limits of each family, the common
  limit of the summed remainders in the two schemes, the assembly identity and the seventeen master
  expansions.
* `tendsto_sum_remainder_zero_of_sum_res_eq_zero`: remainders that are one function of shared units
  in both schemes and sum to zero identically satisfy the two remainder hypotheses with common
  value `0`.
* `isFormFactorPair_vertexSetE_pauli_limit_of_families`: the inputs of
  `tendsto_sum_a1SixSetE_of_families` together with the fixed link
  `QED.ChainProof.SetERegLink.FixedLinkE` give the conclusion of (HE₆).

Both family theorems are **conditional**. The families and their remainders are variables here, and
nothing about them is proved in this file. The data for which the hypotheses are proved, and the
names of the proofs, are in the docstring of `tendsto_sum_a1SixSetE_of_families`.

The model-side remainder `rm f` and the dimensional remainder `rd f` are unrelated functions. Only
the limits of their sums are compared, and the common value is not zero in general: with the
counterterms the ten-family total is finite (`docs/campaign/SETE-FAMILY-LIMITS.md`, D-68.4).
-/

public section

open Complex Filter Topology
open QED.Polylog QED.ThreeLoop
open QED.WickModel (Params IsOnePI)

namespace QED.ChainProof.SetEFam

open SetERegLink (FixedLinkE)

/-- The closed form of the master assembly is the frozen set (e) constant (Se₃). -/
theorem a1SixSetE_eq : QED.ThreeLoopE.a1SixSetE = QED.ThreeLoop.a1SixSetE := by
  unfold QED.ThreeLoopE.a1SixSetE QED.ThreeLoop.a1SixSetE Li zeta3 zeta5
  rfl

variable {l : Filter ℂ} {a : Fin 10 → ℝ → ℝ → ℝ} {fin : Fin 10 → ℝ}
  {rm : Fin 10 → ℝ → ℝ → ℂ} {rd dr : Fin 10 → ℂ → ℂ} {c : ℂ}
  {M : QED.ThreeLoopE.SetEMasters} {N : ℂ → ℂ}

/-- **The set (e) regulator limit from the ten families (conditional).** `a f` is the coefficient
of family `f` at photon regulators `(m_γ, Λ)` and `rm f` its remainder at the same regulators
(face terms and the family's share of the counterterm graphs). `dr f` is the dimensionally
regularized value of the family and `rd f` its remainder, both functions of the dimension `d`; `l`
is a nontrivial filter of punctured `ε → 0`, with `d = 4 - 2ε`. `rm f` and `rd f` are unrelated
functions.

Hypotheses:
* `hmodel`: the ten model-side limits `a f - rm f → fin f`;
* `hDR`: the ten limits `dr f - rd f → fin f` along `l`, with the same `fin f`;
* `hresM`: the sum of the `rm f` tends to a finite value `c` (scheme comparison, D-68.5);
* `hresD`: the sum of the `rd f` tends along `l` to the same `c` (scheme comparison);
* `hasm`: the dimensionally regularized families assemble to the master combination, up to a
  normalization `N` continuous at `0` with `N 0 = 1`;
* `hM`: the seventeen master expansions.

The common value `c` is not zero in general.

**Where they are proved.** `QED.ChainProof.SetEHeadline.isFormFactorPair_vertexSetE_pauli_limit`
uses `fin = 0`, `rm f = a f` (the values `QED.ChainProof.SetEThree.aSetE` of the diagrams, the
counterterm total added to the family `0`), `rd = dr` (the data
`QED.ChainProof.SetECrossDom.crossDr`) and the physical masters. Then `hmodel` and `hDR` are
trivial, and `hresM` and `hresD` follow from `QED.ChainProof.SetECross.tendsto_remainders_of_cross`
with `QED.ChainProof.SetECrossDom.tendsto_cross`. `hasm` is
`QED.ChainProof.SetECrossDom.crossDr_assembly`, and `hM` is
`QED.ThreeLoopE.setEPhysicalMasters_expansions_of_I1` with `QED.ThreeLoopE.i1PInt_zero`.
That the densities behind `crossDr` are the dimensionally regularized diagrams for `d ≠ 4` is not
proved in Lean, and (HE₆) does not assume it.

All the objects are variables, so the hypotheses carry content only for fixed definitions of them.
For instance `M := SetEMasters.ofLaurent` satisfies `hM`, and then `hasm`, with `N` free, carries
the whole assembly obligation. -/
theorem tendsto_sum_a1SixSetE_of_families [l.NeBot] (hl : l ≤ 𝓝[≠] (0 : ℂ))
    (hmodel : ∀ f, Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - rm f r.1 r.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - rd f (4 - 2 * ε)) l (𝓝 (fin f : ℂ)))
    (hresM : Tendsto (fun r : ℝ × ℝ => ∑ f, rm f r.1 r.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 c))
    (hresD : Tendsto (fun ε : ℂ => ∑ f, rd f (4 - 2 * ε)) l (𝓝 c))
    (hasm : ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) = N ε * QED.ThreeLoopE.setECombination M ε)
    (hM : M.Expansions) (hN : ContinuousAt N 0) (hN0 : N 0 = 1) :
    Tendsto (fun r : ℝ × ℝ => ∑ f, a f r.1 r.2) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 QED.ThreeLoop.a1SixSetE) := by
  have hv : Tendsto (fun ε : ℂ => ∑ f, dr f (4 - 2 * ε)) l
      (𝓝 (QED.ThreeLoopE.a1SixSetE : ℂ)) :=
    ((hM.tendsto_mul hN hN0).mono_left hl).congr' (hasm.mono fun _ h => h.symm)
  have hsum := tendsto_sum_of_family_limits hmodel hDR hresM hresD hv
  simp only [a1SixSetE_eq, ← ofReal_sum] at hsum
  exact tendsto_ofReal_iff.1 hsum

/-- **Identically cancelling remainders are a special case.** If the remainder of each family is one
function `res f` of shared units in both schemes, with `∑ f, res f u = 0` for all `u`, then the
hypotheses `hresM` and `hresD` of `tendsto_sum_a1SixSetE_of_families` hold with `c = 0`, for
`rm f mγ Λ := res f (unit mγ Λ)` and `rd f d := res f (unitDR d)`. -/
theorem tendsto_sum_remainder_zero_of_sum_res_eq_zero {U : Type*} {res : Fin 10 → U → ℂ}
    {unit : ℝ → ℝ → U} {unitDR : ℂ → U} (hres : ∀ u, ∑ f, res f u = 0) (l : Filter ℂ) :
    Tendsto (fun r : ℝ × ℝ => ∑ f, res f (unit r.1 r.2)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) ∧
      Tendsto (fun ε : ℂ => ∑ f, res f (unitDR (4 - 2 * ε))) l (𝓝 0) := by
  simp only [hres, tendsto_const_nhds, and_self]

/-- **(HE₆) from the ten families and the fixed link (conditional).** Hypotheses:
* `hfix`: the fixed link at the sum of the family coefficients, which follows by
  `QED.ChainProof.SetEFixed.fixedLinkE_of_diagLinks` from the links of the diagrams
  (`QED.ChainProof.SetEThree.familyDiagLink_aSetE`) and of the counterterm total
  (`QED.ChainProof.SetECtProj.ctTotalLink`);
* `hmodel`, `hDR`, `hresM`, `hresD`, `hasm`, `hM`: the inputs of
  `tendsto_sum_a1SixSetE_of_families`, whose docstring describes them and the data, and says where
  they are proved. The common value `c` of `hresM` and `hresD` is not zero in general.

The conclusion is that of `SetERegLink.isFormFactorPair_vertexSetE_pauli_limit_of_links`, hence of
the frozen (HE₆). -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_families [l.NeBot] (hl : l ≤ 𝓝[≠] (0 : ℂ))
    (P₀ : Params) (hfix : FixedLinkE P₀ (fun mγ Λ => ∑ f, a f mγ Λ))
    (hmodel : ∀ f, Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - rm f r.1 r.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - rd f (4 - 2 * ε)) l (𝓝 (fin f : ℂ)))
    (hresM : Tendsto (fun r : ℝ × ℝ => ∑ f, rm f r.1 r.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 c))
    (hresD : Tendsto (fun ε : ℂ => ∑ f, rd f (4 - 2 * ε)) l (𝓝 c))
    (hasm : ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) = N ε * QED.ThreeLoopE.setECombination M ε)
    (hM : M.Expansions) (hN : ContinuousAt N 0) (hN0 : N 0 = 1)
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
  SetERegLink.isFormFactorPair_vertexSetE_pauli_limit_of_links P₀ hfix
    (tendsto_sum_a1SixSetE_of_families hl hmodel hDR hresM hresD hasm hM hN hN0) he hm η hη

end QED.ChainProof.SetEFam

end
