/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedCounter

/-!
# Vertex factors with charge and mass insertions on the open fermion line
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
open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real
open Mixed (realize localVertex ctTerm node siteTerm spinTerm light internalTerm pieceTerm norm inner)

noncomputable def openNode {b : ℕ} (P : Params) (D : Ct) (f : Fields) (l : Option (Fin b) → Id)
    (k : Momentum) (i j : Id) : Rule b → ℂ
  | .gauge a => I * P.e * gamma (l a) i j
  | .current a => I * ((P.e^2 * D.d₁ f 0 * P.e : ℝ) : ℂ) * gamma (l a) i j
  | .kinetic => -I * fermionCtMatrix (P.e^2 * D.d₂ f 0) (P.e^2 * D.dm f 0)
      ((flavors P).mass f) k i j

theorem at_open (P : Params) (D : Ct) (φ : Graded.Flavoring Fields κ)
    (p' p : Momentum) (k : Line C → Momentum) (s : FieldsAt κ)
    (v : Wick.FermionVertex κ) (a : Option (Fin H.b) → Wick.PhotonSlot κ) (u : Rule H.b)
    (hr : OpenRule (H:=H) v a u) (hg : on gr v.1 = 0) :
    localVertex P D C gr φ p' p k s v.1 =
    openNode P D (φ v) (s.2.2 ∘ a) (psiMomentum₂ C (fun _ => p) k v)
      (s.1 v) (s.2.1 v) u := by
  simp only [localVertex,hg,v.2,↓reduceDIte]
  cases u with
  | gauge b =>
    obtain ⟨hk,hv⟩ := hr
    have he : a b = pg κ v.1 (by rw [hk];decide) :=
      ps_eq_of_gauge hv (by rw [hv,hk])
    rw [vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ hk,openNode,Function.comp_apply,he]
    rfl
  | current b =>
    obtain ⟨hk,hv⟩ := hr
    have hu : (a b).2.val < 1 := by
      exact (a b).2.isLt.trans_eq (by rw [hv,hk];rfl)
    have he : a b = pg κ v.1 (by rw [hk];decide) := ps_ext hv (by
      change _ = 0
      omega)
    rw [vertexFactor_eq_of_gaugeCt _ _ _ _ _ _ _ _ _ _ _ hk,openNode,Function.comp_apply,he]
    rfl
  | kinetic =>
    rw [vertexFactor_eq_of_fermionCt _ _ _ _ _ _ _ _ _ _ _ hr,openNode]
    rfl

noncomputable def incoming (H : Host) (p' p : Momentum) (ℓ : Fin H.l → Momentum) :
    Fin (H.m+1) → Momentum :=
  Fin.cons p (fun j => realize p' p ℓ (H.electron j))

noncomputable def atOpen (P : Params) (D : Ct) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (x : Spin H) (i : Fin (H.m+1)) :=
  openNode P D (.inl 0) (fun a => a.elim t.2.2 d.1) (incoming H p' p ℓ i)
    ((Fin.snoc x.1 t.1 : Fin (H.m+1) → Id) i) ((Fin.cons t.2.1 x.2 : Fin (H.m+1) → Id) i)
    (H.rule i)

namespace Valid
variable (h : Valid X gr)
include h
variable (P : Params) (D : Ct) (x : Paint H) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (w : Bind H)

theorem kinetic (j : ELine H) :
    psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (head j)) = realize p' p ℓ (pF j) := by
  rw [← h.heads,psiMomentum₂_of_isRight (X.e j).2]
  exact h.mom_e p' p ℓ j

theorem open_mom (i : Fin (H.m+1)) :
    psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (.inl i)) = incoming H p' p ℓ i := by
  cases i using Fin.cases with
  | zero => rw [psiMomentum₂_of_inl h.input,incoming,Fin.cons_zero]
  | succ j =>
    rw [incoming,Fin.cons_succ]
    exact h.kinetic p' p ℓ (.inl j)

theorem open_factor (i : Fin (H.m+1)) :
    localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w)
      (X.v (.inl i)).1 = atOpen P D H p' p ℓ t d w.1 i := by
  rw [at_open P D _ _ _ _ _ _ _ _ (h.basic i) (h.level0 _),h.flav_at,h.fα,h.fβ,h.open_mom]
  have hl : (h.fields t d w).2.2 ∘ (X.a ∘ Sum.inl) = (fun a => a.elim t.2.2 d.1) :=
    funext fun s => h.fL t d w (.inl s)
  rw [hl]
  rfl

theorem inner_factor (i : Fin H.r) (j : Fin (H.A i).r) :
    localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w)
        (X.v (.inr ⟨i,j⟩)).1 =
      node P D (x ⟨i,(H.A i).cycle j⟩) (indices (d.2 i) (w.2 i).1)
        ((H.A i).electron (feed H p' p ℓ i) (pickLoop H ℓ i) j)
        ((w.2 i).2.1 j) ((w.2 i).2.2 j) ((H.A i).rule j) := by
  rw [Mixed.at_node P D _ _ _ _ _ _ _ _ (h.legs i j) (h.level0 _),h.flav_at,h.fα,h.fβ,
    show psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (.inr ⟨i,j⟩)) =
      _ from h.kinetic p' p ℓ (.inr ⟨i,j⟩),side_e]
  have hl : (h.fields t d w).2.2 ∘ X.side i = indices (d.2 i) (w.2 i).1 :=
    funext fun s => h.fL t d w (.inr ⟨i,s⟩)
  rw [hl]
  rfl
end Valid

end QED.ChainPilot.Marked
end
