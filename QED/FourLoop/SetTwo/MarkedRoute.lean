/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedEquiv

/-!
# Integer momentum matrices, all line orientations and external offsets
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Mixed (Linear Col basis realize atV)
open QED.TwoLoop.Routing

def part (H : Host) (i : Fin H.r) (j : Fin (H.A i).d) : Linear H.l :=
  basis (.inl (H.localLoop i j))

def pF : ELine H → Linear H.l
  | .inl j => H.electron j
  | .inr ⟨i,j⟩ => (H.A i).electron (H.feed i) (part H i) j

def pG : PLine H → Linear H.l
  | .inl j => H.light j
  | .inr ⟨i,j⟩ => (H.A i).photon (H.feed i) (part H i) j

def atSite (v u : Fin N) (k : Linear H.l) : Linear H.l := if u = v then k else 0

def balance (X : Data C H) (v : Fin N) : Linear H.l :=
  (∑ j : ELine H, (atSite (H:=H) v (X.v (head j)).1 (pF j) -
    atSite (H:=H) v (X.v (tail j)).1 (pF j))) +
  (∑ j : PLine H, (atSite (H:=H) v (X.a (stop j)).1 (pG j) -
    atSite (H:=H) v (X.a (start j)).1 (pG j))) +
  (atSite (H:=H) v (X.v (.inl 0)).1 (basis (.inr false)) +
    atSite (H:=H) v (X.v (.inl H.probe)).1 (basis (.inr true)-basis (.inr false)) -
    atSite (H:=H) v (X.v (.inl (Fin.last _))).1 (basis (.inr true)))

def Conserved (X : Data C H) := ∀ v j, balance X v j = 0

def matrix (X : Data C H) : Matrix (Fin H.l) (Fin H.l) ℤ :=
  Matrix.of fun i j => pF (X.labels i) (.inl j)

noncomputable def offset (X : Data C H) (p' p : Momentum) (i : Fin H.l) :=
  pF (X.labels i) (.inr false) • p + pF (X.labels i) (.inr true) • p'

def Invertible (X : Data C H) :=
  ∃ M : Matrix (Fin H.l) (Fin H.l) ℤ, ∀ i j, (matrix X * M) i j = (1 : Matrix _ _ ℤ) i j

theorem Invertible.unit (hi : Invertible X) : IsUnit (matrix X).det := by
  obtain ⟨M,hM⟩ := hi
  have h : (matrix X).det * M.det = 1 := by
    rw [← Matrix.det_mul,Matrix.ext hM,Matrix.det_one]
  exact ⟨⟨_,M.det,h,(mul_comm ..).trans h⟩,rfl⟩

variable (p' p : Momentum) (ℓ : Fin H.l → Momentum)

noncomputable def feed (H : Host) (p' p : Momentum) (ℓ : Fin H.l → Momentum) (i : Fin H.r) :=
  realize p' p ℓ (H.feed i)

abbrev pickLoop {M : Type} (H : Host) (ℓ : Fin H.l → M) (i : Fin H.r) := ℓ ∘ H.localLoop i

theorem realize_part (i : Fin H.r) :
    realize p' p ℓ ∘ part H i = pickLoop H ℓ i := by
  funext j
  simp [realize,basis,part,pickLoop]

theorem side_e (i : Fin H.r) (j : Fin (H.A i).r) :
    realize p' p ℓ (pF (H:=H) (.inr ⟨i,j⟩)) =
      (H.A i).electron (feed H p' p ℓ i) (pickLoop H ℓ i) j := by
  rw [pF,Mixed.Piece.map_electron,realize_part]
  rfl

theorem map_photon {U V : Type} [AddCommGroup U] [AddCommGroup V] (f : U →+ V)
    (A : Piece) (k : U) (q : Fin A.d → U) (i : Fin A.h) :
    f (A.photon k q i) = A.photon (f k) (f ∘ q) i := by
  cases A <;> simp only [Mixed.Piece.h] at i <;> fin_cases i <;>
    simp [Mixed.Piece.photon,map_sub]

theorem side_g (i : Fin H.r) (j : Fin (H.A i).h) :
    realize p' p ℓ (pG (H:=H) (.inr ⟨i,j⟩)) =
      (H.A i).photon (feed H p' p ℓ i) (pickLoop H ℓ i) j := by
  rw [pG,map_photon,realize_part]
  rfl

theorem realize_atSite (v u : Fin N) (k : Linear H.l) :
    realize p' p ℓ (atSite (H:=H) v u k) = atV v u (realize p' p ℓ k) := by
  unfold atSite atV
  split <;> simp

end QED.ChainPilot.Marked
end
