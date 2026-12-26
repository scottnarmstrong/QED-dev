/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixLocal

/-!
# Graded couplings, masses, and the momentum at a fermion counterterm
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

theorem at_node (P : Params) (D : Ct) (φ : Graded.Flavoring Fields κ)
    (p' p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ)
    (v : Wick.FermionVertex κ) (a : A.Photon → Wick.PhotonSlot κ) (u : A.Rule)
    (hr : Match v a u) (hg : on gr v.1 = 0) :
    localVertex P D C gr φ p' p k s v.1 =
    node P D (φ v) (s.2.2 ∘ a) (psiMomentum₂ C (fun _ => p) k v)
      (s.1 v) (s.2.1 v) u := by
  simp only [localVertex,hg,v.2,↓reduceDIte]
  cases u with
  | gauge b =>
    obtain ⟨hk,hv⟩ := hr
    have he : a b = pg κ v.1 (by rw [hk];decide) :=
      ps_eq_of_gauge hv (by rw [hv,hk])
    rw [vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk,node,Function.comp_apply,he]
    rfl
  | current b =>
    obtain ⟨hk,hv⟩ := hr
    have hu : (a b).2.val < 1 := by
      exact (a b).2.isLt.trans_eq (by rw [hv,hk];rfl)
    have he : a b = pg κ v.1 (by rw [hk];decide) := ps_ext hv (by
      change _ = 0
      omega)
    rw [vertexFactor_eq_of_gaugeCt _ _ _ _ _ _ _ _ _ _ _ hk,node,Function.comp_apply,he]
    rfl
  | kinetic =>
    rw [vertexFactor_eq_of_fermionCt _ _ _ _ _ _ _ _ _ _ _ hr,node]
    rfl

namespace Valid
variable (h : Valid X gr)
include h

theorem kinetic (p' p : Momentum) (ℓ : Fin (L A B) → Momentum) (j : ELine A B) :
    psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (head j)) = pF p' p ℓ j := by
  rw [← h.heads,psiMomentum₂_of_isRight (X.e j).2]
  exact h.mom_e p' p ℓ j

theorem open_factor (P : Params) (D : Ct) (x : Paint A B) (p' p : Momentum)
    (ℓ : Fin (L A B) → Momentum) (t : Ends) (d : Keys) (w : Bind A B) (i : Fin 3) :
    localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w)
      (X.v (.inl i)).1 =
      I*P.e * gamma (lor t.2.2 d w (.inl i)) (alpha t.1 w (.inl i)) (beta t.2.1 w (.inl i)) := by
  obtain ⟨hk,hv⟩ := h.basic i
  have he : X.a (.inl i) = pg κ (X.v (.inl i)).1 (by rw [hk];decide) :=
    ps_eq_of_gauge hv (by rw [hv,hk])
  simp only [localVertex,vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk]
  rw [← h.fα t d w,← h.fβ t d w,← h.fL t d w,he]
  rfl
end Valid

end QED.ChainPilot.Mixed
end
