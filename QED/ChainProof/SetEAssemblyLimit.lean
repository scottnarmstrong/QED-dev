/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetERegLink
public import QED.ThreeLoopE.SetEMasters

/-!
# The set (e) regulator limit from ten family limits (route K, conditional glue)

* `a1SixSetE_eq`: the closed form `QED.ThreeLoopE.a1SixSetE` of the master assembly is the frozen
  constant `QED.ThreeLoop.a1SixSetE`.
* `tendsto_sum_a1SixSetE_of_families`: the joint photon-regulator limit of the sum of ten family
  coefficients, from the model-side and dimensional-regularization limits of each family, the ring
  identity of the divergent residuals, the assembly identity and the seventeen master expansions.
* `isFormFactorPair_vertexSetE_pauli_limit_of_families`: the same inputs together with the fixed
  link `QED.ChainProof.SetERegLink.FixedLinkE` give the conclusion of (HE₆).

Both family theorems are **conditional**. The families, residuals and units are variables here:
none of them is defined yet, and none of the hypotheses about them is proved.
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

variable {n : ℕ} {l : Filter ℂ} {a : Fin 10 → ℝ → ℝ → ℝ} {fin : Fin 10 → ℝ}
  {res : Fin 10 → (Fin n → ℂ) → ℂ} {unit : ℝ → ℝ → Fin n → ℂ} {unitDR : ℂ → Fin n → ℂ}
  {dr : Fin 10 → ℂ → ℂ} {M : QED.ThreeLoopE.SetEMasters} {N : ℂ → ℂ}

/-- **The set (e) regulator limit from the ten families (conditional).** `a f` is the coefficient
of family `f` at photon regulators `(m_γ, Λ)`, `res f` its divergent residual as a function of `n`
shared units, `unit` and `unitDR` the values of the units with photon regulators and in dimension
`d`, `dr f` the dimensionally regularized value of the family, and `l` a nontrivial filter of
punctured `ε → 0`, with `d = 4 - 2ε`.

Each of the following hypotheses is an **open obligation**; none is proved for the intended
objects:
* `hmodel`: the ten model-side limits `a f - res f(unit) → fin f`;
* `hDR`: the ten limits `dr f - res f(unitDR) → fin f` along `l`, with the same `fin f`;
* `hres`: the residuals sum to zero identically in the units;
* `hasm`: the dimensionally regularized families assemble to the master combination, up to a
  normalization `N` continuous at `0` with `N 0 = 1`;
* `hM`: the seventeen master expansions.

All the objects are variables, so the hypotheses carry content only for fixed definitions of them.
For instance `M := SetEMasters.ofLaurent` satisfies `hM`, and then `hasm`, with `N` free, carries
the whole assembly obligation. -/
theorem tendsto_sum_a1SixSetE_of_families [l.NeBot] (hl : l ≤ 𝓝[≠] (0 : ℂ))
    (hmodel : ∀ f, Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - res f (unit r.1 r.2))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - res f (unitDR (4 - 2 * ε))) l
      (𝓝 (fin f : ℂ)))
    (hres : ∀ u : Fin n → ℂ, ∑ f, res f u = 0)
    (hasm : ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) = N ε * QED.ThreeLoopE.setECombination M ε)
    (hM : M.Expansions) (hN : ContinuousAt N 0) (hN0 : N 0 = 1) :
    Tendsto (fun r : ℝ × ℝ => ∑ f, a f r.1 r.2) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 QED.ThreeLoop.a1SixSetE) := by
  have hdr := tendsto_finsetSum Finset.univ fun f _ => hDR f
  simp only [Finset.sum_sub_distrib, hres, sub_zero] at hdr
  have hfin : ∑ f, (fin f : ℂ) = (QED.ThreeLoopE.a1SixSetE : ℂ) :=
    tendsto_nhds_unique hdr
      (((hM.tendsto_mul hN hN0).mono_left hl).congr' (hasm.mono fun _ h => h.symm))
  have hsum := tendsto_finsetSum Finset.univ fun f _ => hmodel f
  simp only [Finset.sum_sub_distrib, hres, sub_zero, hfin, a1SixSetE_eq, ← ofReal_sum] at hsum
  exact tendsto_ofReal_iff.1 hsum

/-- **(HE₆) from the ten families and the fixed link (conditional).** This lists the inputs still
missing from (HE₆) on route K. Each of the following hypotheses is an **open obligation**:
* `hfix`: the fixed link at the sum of the family coefficients;
* `hmodel`, `hDR`, `hres`, `hasm`, `hM`: the inputs of `tendsto_sum_a1SixSetE_of_families`, whose
  docstring describes them and the data.

The conclusion is that of `SetERegLink.isFormFactorPair_vertexSetE_pauli_limit_of_links`, hence of
the frozen (HE₆). -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_families [l.NeBot] (hl : l ≤ 𝓝[≠] (0 : ℂ))
    (P₀ : Params) (hfix : FixedLinkE P₀ (fun mγ Λ => ∑ f, a f mγ Λ))
    (hmodel : ∀ f, Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - res f (unit r.1 r.2))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - res f (unitDR (4 - 2 * ε))) l
      (𝓝 (fin f : ℂ)))
    (hres : ∀ u : Fin n → ℂ, ∑ f, res f u = 0)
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
    (tendsto_sum_a1SixSetE_of_families hl hmodel hDR hres hasm hM hN hN0) he hm η hη

end QED.ChainProof.SetEFam

end
