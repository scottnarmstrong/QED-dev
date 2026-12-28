/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.BendWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterterms localized at the vertices

The power-counting engine asks that every flavour carries the counterterms of the open line. With
several leptons this fails: a loop of muons carries the muon's counterterms. For one flavouring
`φ` of a graded contraction we store the coefficient that each vertex really uses under the
*number of the vertex* instead of its level (`carry`, `spot`). The new counterterms do not depend
on the flavour, and the amplitude of the flavouring is unchanged (`raw_local`). Hence every
statement of the engine about uniform counterterms applies to each flavouring, with no hypothesis
on the original counterterms.
-/

@[expose] public section

open QED.WickModel QED.Graded QED.GradedProof.X0 QED.TwoLoop.Routing QED.TwoLoop.Bridge
open QED.PowerCounting
open Complex (I)
open scoped Classical

namespace QED.LeptonFamilies

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)

/-- The grading that gives every counterterm vertex its own number as level. -/
def spot (κ : Fin N → Wick.VertexKind) : Grading κ := fun t => t.1.val

/-- The factor that turns the power of the charge at level `j` into the one at level `l`. -/
def rescale (l j : ℕ) : ℝ := P.e ^ (2 * (l + 1)) / P.e ^ (2 * (j + 1))

theorem rescale_mul (l j : ℕ) (d : ℝ) :
    P.e ^ (2 * (j + 1)) * (rescale P l j * d) = P.e ^ (2 * (l + 1)) * d := by
  unfold rescale
  by_cases h : P.e = 0
  · simp [h]
  · field_simp

/-- The coefficient `d` that the flavouring `φ` uses at the vertex of number `j`. -/
def usedAt (d : F → ℕ → ℝ) (φ : Flavoring F κ) (j : ℕ) : ℝ :=
  if h : j < N then
    if κ ⟨j, h⟩ = .gauge then 0
    else rescale P (level g ⟨j, h⟩) j * d (flOf Φ φ ⟨j, h⟩) (level g ⟨j, h⟩)
  else 0

/-- The counterterms that the flavouring `φ` uses at the vertices, stored under the number of the
vertex. They are the same for every flavour. -/
def carry (φ : Flavoring F κ) : Counterterms F where
  d₁ _ := usedAt P Φ g D.d₁ φ
  d₂ _ := usedAt P Φ g D.d₂ φ
  dm _ := usedAt P Φ g D.dm φ
  d₃ := usedAt P Φ g (fun _ => D.d₃) φ

/-- The localized counterterms satisfy the uniformity condition of the engine. -/
theorem carry_shared (φ : Flavoring F κ) : Shared Φ (carry P Φ D g φ) (spot κ) C :=
  fun _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem level_spot {t : Fin N} (h : κ t ≠ .gauge) : level (spot κ) t = t.val := by
  rw [level, dite_eq_right h]
  rfl

variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (pIn : Fin nf → Vec) (kIn : Fin na → Vec) (k : Line C → Vec)
variable (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4)

/-- Localizing the counterterms does not change the factor of any vertex. -/
theorem allAt_local (φ : Flavoring F κ) (t : Fin N) :
    allAt P Φ (carry P Φ D g φ) (spot κ) α β lor pIn kIn k φ t =
      allAt P Φ D g α β lor pIn kIn k φ t := by
  unfold allAt vertex
  by_cases h : κ t = .gauge
  · unfold Wick.vertexFactor
    dsimp only
    split
    · rfl
    all_goals rename_i h'; simp [h] at h'
  · simp only [level_spot h, carry, usedAt, t.isLt, ↓reduceDIte, Fin.eta, h, ↓reduceIte,
      rescale_mul]

/-- The amplitude of a flavouring reads only its localized counterterms. -/
theorem raw_local (φ : Flavoring F κ) :
    raw P Φ (carry P Φ D g φ) (spot κ) α β lor pIn kIn k αOut βIn μ φ =
      raw P Φ D g α β lor pIn kIn k αOut βIn μ φ := by
  unfold raw
  simp only [allAt_local]

end

end QED.LeptonFamilies

end
