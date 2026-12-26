/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.FourLoop.Groups.LevelTwo
public import QED.FourLoop.Shares.Definitions
public import QED.Frozen.VPChain.IsVPChain
public import QED.Frozen.Graded.IsFamilyVertexLimit
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.LeptonRep
public import QED.Frozen.Graded.CountertermsWithLevel
public import QED.Frozen.Lepton.LeptonFlavors
public import QED.Frozen.OneLoop.IsFormFactorPair

/-!
# The statement that a group of four-loop graphs has a given coefficient

The two definitions of this file have the binders, the quantifier order and the conditions of the
three-loop theorem `QED.ThreeLoop.isFormFactorPair_vertexSetC_pauli_limit`, one order higher:

* `IsOrderNineLimit Sel A`: the 1PI graphs of order `e⁹` with the property `Sel`, at the
  counterterms of the theory, contribute `A` to the coefficient of `(α/π)⁴` in the anomalous
  magnetic moment `F₂(0)`. This is the form for the groups I(a) and I(b), which read no
  electron counterterm of level `2`: I(a) reads none, and I(b) reads those of level `0`, inside its
  fourth-order vacuum polarization.
* `IsOrderNineShareLimit Sel Share A`: the same, with the level-`2` electron counterterms replaced
  by the part of them, `Share`, that belongs to the group. This is the form for the groups II(a) and
  II(c).

For set (c) at three loops the replacement is made at level `1`, with the share
`QED.ThreeLoop.IsVPShareOnShell`.
-/

@[expose] public section

open QED.WickModel (Params Contraction IsOnePI)

namespace QED.FourLoop

/-- The fermion flavours of the pure electron theory: the electron and its two Pauli–Villars
regulator fermions, and no heavy lepton. -/
noncomputable abbrev electronFlavors (P : Params) : Lepton.Flavors (Fin 3 ⊕ Fin 0 × Fin 3) :=
  Lepton.leptonFlavors P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)

/-- **The graphs `Sel` contribute `A` to the coefficient of `(α/π)⁴`.** For every charge `e ≠ 0`,
mass `m > 0` and error `η > 0`, for all regulator masses `M₁, M₂` large enough (with weights
`c₁, c₂` that satisfy the two Pauli–Villars conditions), then for all photon masses `mγ` small
enough and all photon cutoffs `Λ` large enough:
* there are counterterms `D` renormalized on shell through order `e⁴`; and
* for all such `D` there is `q₀ > 0` such that at every on-shell positive-energy pair `(p', p)` with
  `0 < (p' - p)² < q₀`:
  * the sum of the one-particle-irreducible graphs of total graded order exactly `9` with the
    property `Sel`, at the counterterms `D`, has a limit `V` as `ε → 0⁺`;
  * every such limit `V` has a pair of form factors `(F₁, F₂)`, and every such pair satisfies
    `|256 π⁸ F₂ / e⁸ - A| < η`.

Since `α = e² / (4π)`, `F₂ = A (α/π)⁴` is the same as `256 π⁸ F₂ / e⁸ = A`. The graphs `Sel` are
meant to read `D` at the levels `0` and `1` only; the renormalization conditions through order `e⁴`
fix these levels. The existence of counterterms through order `e⁶`, which the full coefficient
needs, is not part of this statement. -/
def IsOrderNineLimit
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → Prop)
    (A : ℝ) : Prop :=
  ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        ∀ P : Params, P = { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ } →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2 →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit P (electronFlavors P) D
              (fun C g => IsOnePI C ∧ Sel C g) 9 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit P (electronFlavors P) D
              (fun C g => IsOnePI C ∧ Sel C g) 9 p' p V →
              (∃ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖256 * (Real.pi : ℂ) ^ 8 * F.2 / (P₀.e : ℂ) ^ 8 - (A : ℂ)‖ < η

/-- **The graphs `Sel` contribute `A` to the coefficient of `(α/π)⁴`, where the level-`2` electron
counterterms are the share `Share`.** The binders and conditions are those of `IsOrderNineLimit`,
with one more clause, as in the three-loop theorem for set (c): for all counterterms `D`
renormalized on shell through order `e⁴`,
* there is a triple `s = (d₁, d₂, d_m)` with `Share P D s`; and
* for every such triple the statement holds for the graphs `Sel` evaluated at `D` with the level-`2`
  electron counterterms (of every flavour) replaced by `s`; the photon counterterm `d₃` of level `2`
  is kept.

The replacement is needed because the full level-`2` counterterms also renormalize the three-loop
subgraphs of the other groups. Nothing is assumed about the level-`2` values of `D`, and the
existence of counterterms through order `e⁶` is not claimed. The result is the contribution of a
group of diagrams only if `Sel` is such a group and `Share` its own share. -/
def IsOrderNineShareLimit
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → Prop)
    (Share : Params → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3) → ℝ × ℝ × ℝ → Prop)
    (A : ℝ) : Prop :=
  ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        ∀ P : Params, P = { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ } →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2 →
          (∃ s : ℝ × ℝ × ℝ, Share P D s) ∧
          ∀ s : ℝ × ℝ × ℝ, Share P D s →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit P (electronFlavors P)
              (D.withLevel 2 (fun _ => s) (D.d₃ 2)) (fun C g => IsOnePI C ∧ Sel C g) 9 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit P (electronFlavors P)
              (D.withLevel 2 (fun _ => s) (D.d₃ 2)) (fun C g => IsOnePI C ∧ Sel C g) 9 p' p V →
              (∃ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖256 * (Real.pi : ℂ) ^ 8 * F.2 / (P₀.e : ℂ) ^ 8 - (A : ℂ)‖ < η

end QED.FourLoop

end
