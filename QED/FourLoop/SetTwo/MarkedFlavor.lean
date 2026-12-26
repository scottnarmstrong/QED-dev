/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFlow

/-!
# Exactly one free flavor per closed fermion cycle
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

abbrev Paint (H : Host) := Loops H → Fields

def startSite (j : Loops H) : Site H := .inr ⟨j.1,(H.A j.1).origin j.2⟩

def tint (x : Paint H) : Site H → Fields
  | .inl _ => .inl 0
  | .inr ⟨i,j⟩ => x ⟨i,(H.A i).cycle j⟩

theorem tint_at (x : Paint H) (j : Loops H) : tint x (startSite j) = x j := by
  rcases j with ⟨i,j⟩
  simp only [startSite,tint,Mixed.Piece.root]

namespace Valid
variable (h : Valid X gr)
include h

noncomputable def flav (x : Paint H) : Graded.Flavoring Fields κ := tint x ∘ h.sites.symm

theorem flav_at (x : Paint H) (s : Site H) : h.flav x (X.v s) = tint x s := by
  simp only [flav,h.pre_v,Function.comp_apply]

theorem preserves (P : Params) (x : Paint H) :
    Graded.Preserves (flavors P) C (h.flav x) := by
  rintro (i|t)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h.output,Graded.fermionFlavor,Graded.fermionFlavor,h.flav_at,tint]
    rfl
  obtain ⟨s,rfl⟩ := h.fermions.2 t
  have he (j : ELine H) :
      Graded.fermionFlavor (flavors P) (h.flav x) (C.1.1 (.inr (X.v (head j)))) =
      Graded.fermionFlavor (flavors P) (h.flav x) (Sum.inr (X.v (head j)) :
        Fin 1 ⊕ Wick.FermionVertex κ) := by
    rw [h.internal,Graded.fermionFlavor,Graded.fermionFlavor,h.flav_at,h.flav_at]
    rcases j with j | ⟨i,j⟩ <;> simp only [head,tail,tint,Mixed.Piece.one]
  rcases s with i | j
  · refine Fin.cases ?_ (fun j => he (.inl j)) i
    rw [h.input,Graded.fermionFlavor,Graded.fermionFlavor,h.flav_at,tint]
    rfl
  exact he (.inr j)

theorem unique_flav {P : Params} {φ : Graded.Flavoring Fields κ}
    (hh : Graded.Preserves (flavors P) C φ) :
    h.flav (fun i => φ (X.v (startSite i))) = φ := by
  have h0 := hh (.inr (X.v (.inl 0)))
  rw [h.input,Graded.fermionFlavor,Graded.fermionFlavor] at h0
  funext t
  obtain ⟨s,rfl⟩ := h.fermions.2 t
  rw [h.flav_at]
  have he (j : ELine H) : φ (X.v (tail j)) = φ (X.v (head j)) := by
    have hc := hh (.inr (X.v (head j)))
    rw [h.internal,Graded.fermionFlavor,Graded.fermionFlavor] at hc
    exact hc
  rcases s with i | ⟨j,i⟩
  · have all (j : Fin (H.m+1)) : (Sum.inl 0 : Fields) = φ (X.v (.inl j)) := by
      induction j using Fin.induction with
      | zero => exact h0
      | succ k hk => exact hk.trans (he (.inl k))
    exact all i
  exact (H.A j).along (fun i => φ (X.v (.inr ⟨j,i⟩))) (fun k => he (.inr ⟨j,k⟩)) i

theorem sum_flav (P : Params) [Fintype (Graded.Flavoring Fields κ)]
    [DecidablePred (Graded.Preserves (flavors P) C)] (F : Graded.Flavoring Fields κ → ℂ) :
    ∑ φ ∈ (Finset.univ : Finset (Graded.Flavoring Fields κ)).filter
      (Graded.Preserves (flavors P) C), F φ = ∑ x : Paint H, F (h.flav x) := by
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

end QED.ChainPilot.Marked
end
