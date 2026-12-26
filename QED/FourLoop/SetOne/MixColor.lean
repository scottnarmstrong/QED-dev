/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixRoute

/-!
# Separate flavor sums for the two polarizations
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

abbrev Loops (A B : Piece) := Fin A.n ⊕ Fin B.n
abbrev Colors (A : Piece) := Fin A.n → Fields
abbrev Paint (A B : Piece) := Loops A B → Fields

def Piece.origin (A : Piece) (j : Fin A.n) : Fin A.r := by
  refine ⟨0,?_⟩
  cases A <;> first | exact j.elim0 | decide

theorem Piece.root (A : Piece) (j : Fin A.n) : A.cycle (A.origin j) = j := by
  cases A <;> first | exact j.elim0 | exact Subsingleton.elim _ _

theorem Piece.one (A : Piece) (i : Fin A.r) : A.cycle (A.next i) = A.cycle i := by
  cases A <;> first | exact i.elim0 | exact Subsingleton.elim _ _

theorem Piece.along {T : Type} (A : Piece) (f : Fin A.r → T) (h : ∀ i, f (A.next i) = f i)
    (i : Fin A.r) : f (A.origin (A.cycle i)) = f i := by
  have he (k : ℕ) (hk : k < A.r) : f ⟨0,by omega⟩ = f ⟨k,hk⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine (ih (by omega)).trans ?_
      have ht : A.next ⟨k,by omega⟩ = (⟨k+1,hk⟩ : Fin A.r) := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hk
      rw [← ht,h]
  exact he i.val i.isLt

def startSite : Loops A B → Site A B
  | .inl i => .inr (.inl (A.origin i))
  | .inr i => .inr (.inr (B.origin i))

def tint (x : Paint A B) : Site A B → Fields
  | .inl _ => .inl 0
  | .inr (.inl i) => x (.inl (A.cycle i))
  | .inr (.inr i) => x (.inr (B.cycle i))

theorem tint_at (x : Paint A B) (j : Loops A B) : tint x (startSite j) = x j := by
  cases j <;> simp only [startSite,tint,Piece.root]

namespace Valid
variable (h : Valid X gr)
include h

noncomputable def flav (x : Paint A B) : Graded.Flavoring Fields κ := tint x ∘ h.sites.symm

theorem flav_at (x : Paint A B) (s : Site A B) : h.flav x (X.v s) = tint x s := by
  simp only [flav,h.pre_v,Function.comp_apply]

theorem preserves (P : Params) (x : Paint A B) :
    Graded.Preserves (flavors P) C (h.flav x) := by
  rintro (i|t)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h.output,Graded.fermionFlavor,Graded.fermionFlavor,h.flav_at,tint]
    rfl
  obtain ⟨s,rfl⟩ := h.fermions.2 t
  have he (j : ELine A B) :
      Graded.fermionFlavor (flavors P) (h.flav x) (C.1.1 (.inr (X.v (head j)))) =
      Graded.fermionFlavor (flavors P) (h.flav x) (Sum.inr (X.v (head j)) :
        Fin 1 ⊕ Wick.FermionVertex κ) := by
    rw [h.internal,Graded.fermionFlavor,Graded.fermionFlavor,h.flav_at,h.flav_at]
    rcases j with j|j|j <;> simp only [head,tail,tint,Piece.one]
  rcases s with i | j
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [h.input,Graded.fermionFlavor,Graded.fermionFlavor,h.flav_at,tint]
      rfl
    · exact he (.inl 0)
    exact he (.inl 1)
  exact he (.inr j)

theorem unique_flav {P : Params} {φ : Graded.Flavoring Fields κ}
    (hh : Graded.Preserves (flavors P) C φ) :
    h.flav (fun i => φ (X.v (startSite i))) = φ := by
  have h0 := hh (.inr (X.v (.inl 0)))
  have h1 := hh (.inr (X.v (head (.inl 0))))
  have h2 := hh (.inl 0)
  rw [h.input,Graded.fermionFlavor,Graded.fermionFlavor] at h0
  rw [h.internal,Graded.fermionFlavor,Graded.fermionFlavor] at h1
  rw [h.output,Graded.fermionFlavor,Graded.fermionFlavor] at h2
  funext t
  obtain ⟨s,rfl⟩ := h.fermions.2 t
  rw [h.flav_at]
  have he (j : ELine A B) : φ (X.v (tail j)) = φ (X.v (head j)) := by
    have hc := hh (.inr (X.v (head j)))
    rw [h.internal,Graded.fermionFlavor,Graded.fermionFlavor] at hc
    exact hc
  rcases s with i | i | i
  · fin_cases i
    · exact h0
    · exact h0.trans h1
    · exact h2.symm
  · exact A.along (fun i => φ (X.v (.inr (.inl i)))) (fun j => he (.inr (.inl j))) i
  exact B.along (fun i => φ (X.v (.inr (.inr i)))) (fun j => he (.inr (.inr j))) i

theorem sum_flav (P : Params) [Fintype (Graded.Flavoring Fields κ)]
    [DecidablePred (Graded.Preserves (flavors P) C)] (F : Graded.Flavoring Fields κ → ℂ) :
    ∑ φ ∈ (Finset.univ : Finset (Graded.Flavoring Fields κ)).filter
      (Graded.Preserves (flavors P) C), F φ = ∑ x : Paint A B, F (h.flav x) := by
  refine Finset.sum_nbij' (fun φ i => φ (X.v (startSite i))) h.flav
    (fun _ _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.preserves P x⟩)
    (fun φ hh => h.unique_flav (Finset.mem_filter.mp hh).2) ?_ ?_
  · intro x _
    funext i
    rw [h.flav_at,tint_at]
  · intro φ hh
    rw [h.unique_flav (Finset.mem_filter.mp hh).2]

end Valid

end QED.ChainPilot.Mixed
end
