/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedSites

/-!
# Separate the open vertices, electron line and all photon propagators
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

noncomputable def spine (P : Params) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (x : Spin H) :=
  ∏ i, (1/I) * electronPropagator P.m P.ε (realize p' p ℓ (H.electron i)) (x.2 i) (x.1 i)

def atTip (d : Keys H) : Tip H.b H.r → Id
  | .inl i => d.1 i
  | .inr (i,j) => ![(d.2 i).1,(d.2 i).2] j

noncomputable def links (P : Params) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (d : Keys H) :=
  ∏ i, light P (realize p' p ℓ (H.light i)) (atTip d (H.start i)) (atTip d (H.stop i))

def colors (x : Paint H) (i : Fin H.r) : Colors (H.A i) := fun j => x ⟨i,j⟩

namespace Valid
variable (h : Valid X gr)
include h
variable (P : Params) (D : Ct) (x : Paint H) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (w : Bind H)

theorem vertex_product (hw : Wired H) :
    (∏ i, localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w) i) =
      (∏ j, atOpen P D H p' p ℓ t d w.1 j) *
      ∏ i, siteTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i)
        (d.2 i) (colors x i) (w.2 i) := by
  rw [h.splits,Fintype.prod_sum_type,Fintype.prod_sigma,Fintype.prod_sigma,mul_assoc]
  simp only [h.ct_vertex hw,h.open_factor,h.inner_factor,siteTerm,colors,Finset.prod_mul_distrib]

theorem electron_product [Fintype (FermionLine C)] :
    (∏ e : FermionLine C, (1/I) * electronPropagator ((flavors P).mass (h.flav x e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) =
      spine P H p' p ℓ w.1 * ∏ i,
        spinTerm P (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (colors x i) (w.2 i) := by
  rw [h.prod_e,Fintype.prod_sum_type,Fintype.prod_sigma]
  simp only [h.heads,h.tails,h.flav_at,h.fα,h.fβ,h.mom_e,side_e,
    head,tail,tint,alpha,beta,Fin.cons_succ,Fin.snoc_castSucc]
  rfl

theorem photon (j : PLine H) :
    light P (h.mom p' p ℓ (.inr (X.g j))) ((h.fields t d w).2.2 (X.g j).1)
      ((h.fields t d w).2.2 (X.g j).head) =
    light P (realize p' p ℓ (pG j)) (lor t.2.2 d w (start j)) (lor t.2.2 d w (stop j)) := by
  rw [h.mom_g,h.fromPort,h.toPort,h.fL,h.fL,src,dst]
  cases X.rev j
  · rfl
  · simp only [↓reduceIte,Mixed.light_neg]
    exact Mixed.light_comm ..

theorem photon_product [Fintype (PhotonLine C)] :
    (∏ g : PhotonLine C, (1/I)*photonPropagator P.mγ P.Λ P.ε (h.mom p' p ℓ (.inr g))
      ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) =
      Marked.links P H p' p ℓ d *
      ∏ i, internalTerm P (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (w.2 i) := by
  change (∏ g : PhotonLine C, light P (h.mom p' p ℓ (.inr g))
    ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) = _
  rw [h.prod_g,Fintype.prod_sum_type,Fintype.prod_sigma]
  have e (a : Tip H.b H.r) : lor t.2.2 d w (outerPort a) = atTip d a := by
    rcases a with j|⟨i,j⟩
    · rfl
    fin_cases j <;> rfl
  simp only [h.photon,start,stop,e,side_g]
  rfl

end Valid

end QED.ChainPilot.Marked
end
