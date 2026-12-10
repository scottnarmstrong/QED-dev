/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.ShapeStmt
public import QED.TotalProof.SplitSeven
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.ThreeLoop.NoLoopRemainder
public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.Frozen.ThreeLoop.A1SixSetE

import QED.Frozen.ThreeLoop.A1SixSetSumEqA1SixLR
import QED.GradedProof.RPi4Setup
import QED.TotalProof.Cover
import QED.TotalProof.FurryRevValue
import QED.TotalProof.LevelsDisjoint
import QED.TotalProof.LevelsOpen
import QED.TotalProof.LevelsParity
import QED.TotalProof.SetBPauliLimit
import QED.TotalProof.ShapeCombine

/-!
# Three-loop vertex assembly

The order-seven family vertex splits into the five sets at each fixed regulator.
Combining their Pauli limits gives the Laporta–Remiddi coefficient, conditional on
the set (d) and set (e) limits.
-/

public section

open QED.WickModel (Params IsOnePI)

namespace QED.TotalProof

open QED.ThreeLoop

/-- At fixed positive regulator, the order-seven 1PI vertex is the sum of the five set vertices,
with the level-one share and remainder in sets (c) and (e), respectively. -/
theorem familyVertex_onePI_seven_split (P : Params) (hε : 0 < P.ε) {F : Type} [Fintype F]
    [DecidableEq F] (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (rep : F → F)
    (hrep : ∀ f, rep (rep f) = rep f)
    (hPV₁ : ∀ b, rep b = b → ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f = 0)
    (hPV₂ : ∀ b, rep b = b →
      ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f * Φ.mass f ^ 2 = 0)
    (hD : ∀ f, D.d₁ f 0 = D.d₁ (rep f) 0 ∧ D.d₂ f 0 = D.d₂ (rep f) 0 ∧
      D.dm f 0 = D.dm (rep f) 0)
    (s : ℝ × ℝ × ℝ) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C) 7 p' p μ =
      Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetA C) 7 p' p μ +
        Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) 7 p' p μ +
        Graded.familyVertex P Φ (D.withLevel 1 (fun _ => s) (D.d₃ 1))
          (fun C g => IsOnePI C ∧ ThreeLoop.IsSetC C g) 7 p' p μ +
        Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7 p' p μ +
        Graded.familyVertex P Φ (ThreeLoop.noLoopRemainder D s)
          (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 7 p' p μ :=
  familyVertex_onePI_seven_split_of P hε Φ D rep hrep hPV₁ hPV₂ hD
    familyVertex_isFurry_eq_zero isOnePI_seven_cover not_isFurry_of_sets
    isOpenLineOnly_disjoint_aux level_ne_one_of_isSetC level_ne_one_of_isOpenLineOnly s p' p μ

/-- The order-seven split for the electron and its Pauli–Villars regulator flavours. -/
theorem splitAt_total (P₀ : Params) :
    SplitAt P₀ (fun C _ => IsOnePI C)
      (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetA C)
      (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C)
      (fun C g => IsOnePI C ∧ ThreeLoop.IsSetC C g)
      (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C)
      (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C)
      (fun D s => D.withLevel 1 (fun _ => s) (D.d₃ 1))
      (fun D s => ThreeLoop.noLoopRemainder D s) := by
  intro M₁ M₂ c₁ c₂ mγ Λ _ _ hpv₁ hpv₂ _ _ D hren s ε hε p' p μ
  let P := ChainProof.SetAPauli.regParams P₀ M₁ M₂ c₁ c₂ mγ Λ
  let H : Fin 0 → Lepton.HeavyLepton := Fin.elim0
  exact familyVertex_onePI_seven_split { P with ε := ε } hε (Lepton.leptonFlavors P H) D
    Graded.leptonRep GradedProof.RPi4.leptonRep_idem
    (GradedProof.RPi4.leptonFlavors_blockPV₁ P H hpv₁ (fun ℓ => Fin.elim0 ℓ))
    (GradedProof.RPi4.leptonFlavors_blockPV₂ P H hpv₂ (fun ℓ => Fin.elim0 ℓ))
    (fun f => hren.1 f 0 (by decide)) s p' p μ

/-- The total Pauli limit follows from the set (d) and set (e) headline propositions and
the proved limits of sets (a), (b), and (c). -/
theorem isFormFactorPair_vertexOrderSeven_pauli_limit_of_sets
    (hD : ∀ (P₀ : Params) (_he : P₀.e ≠ 0) (_hm : 0 < P₀.m) (η : ℝ) (_hη : 0 < η),
      PauliLimitStmt P₀ η (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) ThreeLoop.a1SixSetD)
    (hE : ∀ (P₀ : Params) (_he : P₀.e ≠ 0) (_hm : 0 < P₀.m) (η : ℝ) (_hη : 0 < η),
      PauliShareLimitStmt P₀ η (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C)
        (fun D s => ThreeLoop.noLoopRemainder D s) ThreeLoop.a1SixSetE)
    (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (η : ℝ) (hη : 0 < η) :
    PauliLimitStmt P₀ η (fun C _ => IsOnePI C) ThreeLoop.a1SixLR :=
  pauliLimitStmt_of_parts P₀ he hm _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ThreeLoop.a1SixSet_sum_eq_a1SixLR (pauliLimitStmt_setA P₀ he hm)
    (fun η hη => isFormFactorPair_vertexSetB_graded_pauli_limit P₀ he hm η hη)
    (pauliShareLimitStmt_setC P₀ he hm) (hD P₀ he hm) (hE P₀ he hm) (splitAt_total P₀) η hη

-- Definitional equality with the frozen headline body at fixed P₀ and η.
example (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (η : ℝ) (hη : 0 < η)
    (h : ∀ (P₀ : Params), P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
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
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D
              (fun C _ => IsOnePI C ∧ IsSetD C) 7 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D
              (fun C _ => IsOnePI C ∧ IsSetD C) 7 p' p V →
              (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (a1SixSetD : ℂ)‖ < η) :
    PauliLimitStmt P₀ η (fun C _ => IsOnePI C ∧ IsSetD C) a1SixSetD := by
  exact h P₀ he hm η hη

-- Definitional equality with the frozen headline body at fixed P₀ and η.
example (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (η : ℝ) (hη : 0 < η)
    (h : ∀ (P₀ : Params), P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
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
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (a1SixSetE : ℂ)‖ < η) :
    PauliShareLimitStmt P₀ η (fun C _ => IsOnePI C ∧ IsOpenLineOnly C)
      (fun D s => noLoopRemainder D s) a1SixSetE := by
  exact h P₀ he hm η hη

end QED.TotalProof

end
