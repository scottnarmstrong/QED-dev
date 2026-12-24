-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.ThreeLoop.NoLoopRemainder
public import QED.Frozen.ThreeLoop.IsVPShareOnShell
public import QED.Frozen.ThreeLoop.A1SixSetE
public import QED.Frozen.Graded.IsFamilyVertexLimit
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.LeptonRep
public import QED.Frozen.Lepton.LeptonFlavors
public import QED.Frozen.OneLoop.IsFormFactorPair
public import QED.Provider.ThreeLoop.VertexSetEPauliLimit

@[expose] public section

open QED.WickModel (Params IsOnePI)

namespace QED.ThreeLoop

/-- (HE₆) **The sixth-order set (e) coefficient of the electron's anomalous magnetic moment, from
the graded model (Stage 3e headline goal; decisions D-37, D-49, D-54, D-57, D-63).** The binders,
quantifier order and conditions of (HS₆), unchanged: for every choice of renormalized
counterterms `D`, a VP share (Sc₂) exists, and for every VP share `s` there is `q₀ > 0` such that
at every on-shell positive-energy pair `(p', p)` with `0 < q² < q₀`:
* the set (e) vertex — (Gf₁) with the selection `IsOnePI ∧` (Se₁) at order `7`, evaluated at the
  level-`1` remainder (Se₂′), the counterterms `D` with `s` subtracted from their level-`1`
  fermion entries — has an `ε → 0⁺` limit (Gf₂);
* every such limit has a form-factor pair (G₀), and every such pair has
  `|64 π⁶ F₂ / e⁶ - A₁⁽⁶⁾(e)| < η`, with `A₁⁽⁶⁾(e)` the constant (Se₃).

The remainder is the route of the author's ruling D-63.2 (question Q-e1): the graphs with one
level-`1` counterterm on the open line are selected by both (Sc₃) and (Se₁) (theorem (ME₂));
(HS₆) evaluates them at `s` and (HE₆) at the remainder, so their level-`1` data add up to those of
`D`. The set (e) vertex also reads the level-`0` counterterms of the open line and, in its tree
graph, the level-`2` `gaugeCt`, which contributes to `F₁` only. Flavours as in (HA₆): the electron
block, no heavy lepton. The headline concerns one gauge-invariant set of the 72 sixth-order
diagrams (D-54 P3; reported as a subset, D-49 Q8), on the 1PI vertex (D-37.6). -/
theorem isFormFactorPair_vertexSetE_pauli_limit (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (η : ℝ) (hη : 0 < η) :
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
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (a1SixSetE : ℂ)‖ < η :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.ThreeLoop.isFormFactorPair_vertexSetE_pauli_limit
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.ThreeLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
