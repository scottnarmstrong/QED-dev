/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixFlow

/-!
# Checking the integer change of routing against its inverse
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open OrderNine

theorem Piece.map_electron {U V : Type} [AddCommGroup U] [AddCommGroup V] (f : U →+ V)
    (A : Piece) (k : U) (q : Fin A.d → U) (i : Fin A.r) :
    f (A.electron k q i) = A.electron (f k) (f ∘ q) i := by
  cases A <;> simp only [r] at i <;> fin_cases i <;>
    simp [electron,map_sub,map_add]

theorem map_pF {U V : Type} [AddCommGroup U] [AddCommGroup V] (f : U →+ V)
    (p' p : U) (ℓ : Fin (L A B) → U) (i : ELine A B) :
    f (pF p' p ℓ i) = pF (f p') (f p) (f ∘ ℓ) i := by
  rcases i with i | i | i
  · rw [pF,pF,map_add,apply_ite f]
    rfl
  · exact Piece.map_electron f A _ _ _
  · exact Piece.map_electron f B _ _ _

abbrev Col (l : ℕ) := Fin l ⊕ Bool
abbrev Linear (l : ℕ) := Col l → ℤ

variable {l : ℕ}

def basis (i : Col l) : Linear l := fun j => if i = j then 1 else 0

def coeff (i : ELine A B) : Linear (L A B) :=
  pF (basis (.inr true)) (basis (.inr false)) (fun j => basis (.inl j)) i

noncomputable def realize (p' p : Momentum) (ℓ : Fin l → Momentum) : Linear l →+ Momentum where
  toFun c := (∑ j,c (.inl j) • ℓ j) + (c (.inr false) • p + c (.inr true) • p')
  map_zero' := by simp
  map_add' := by intro x y; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib];abel

theorem realize_pF (p' p : Momentum) (ℓ : Fin (L A B) → Momentum) (i : ELine A B) :
    realize p' p ℓ (coeff i) = pF p' p ℓ i := by
  rw [coeff,map_pF]
  have he (k) : realize p' p ℓ (basis (.inl k)) = ℓ k := by simp [realize,basis]
  have h₁ : realize p' p ℓ (basis (.inr false)) = p := by simp [realize,basis]
  have h₂ : realize p' p ℓ (basis (.inr true)) = p' := by simp [realize,basis]
  rw [h₁,h₂,show realize p' p ℓ ∘ (fun i => basis (.inl i)) = ℓ from funext he]

def matrix (X : Data C A B) : Matrix (Fin (L A B)) (Fin (L A B)) ℤ :=
  Matrix.of fun i j => coeff (X.labels i) (.inl j)

noncomputable def offset (X : Data C A B) (p' p : Momentum) (i : Fin (L A B)) :=
  coeff (X.labels i) (.inr false) • p + coeff (X.labels i) (.inr true) • p'

def Invertible (X : Data C A B) :=
  ∃ M : Matrix (Fin (L A B)) (Fin (L A B)) ℤ, ∀ i j, (matrix X * M) i j = (1 : Matrix _ _ ℤ) i j

theorem Invertible.unit (hi : Invertible X) : IsUnit (matrix X).det := by
  obtain ⟨M,hM⟩ := hi
  have h : (matrix X).det * M.det = 1 := by
    rw [← Matrix.det_mul,Matrix.ext hM,Matrix.det_one]
  exact ⟨⟨_,M.det,h,(mul_comm ..).trans h⟩,rfl⟩

namespace Valid
variable (h : Valid X gr)
include h

theorem map (p' p : Momentum) (ℓ : Fin (L A B) → Momentum) (f : Line C) (hf : IsChord f) :
    h.mom p' p ℓ f = chordMomentum ((fun i => ∑ j, matrix X i j • ℓ j) + offset X p' p) f := by
  obtain ⟨i,rfl⟩ := (h.cycle f).mp hf
  rw [h.chord_momentum,Data.chord,h.mom_e,← realize_pF]
  rfl

end Valid

def Routed (R : RepC N) (A B : Piece) : Prop :=
  ∃ X : Data R.rep A B, Valid X R.grad ∧ Aligned X ∧ Invertible X

def RoutedEntry (E : Entry N) := Routed E.row (left E.tag) (right E.tag)

end QED.ChainPilot.Mixed
end
