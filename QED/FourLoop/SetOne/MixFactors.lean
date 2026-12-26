/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixPhoton

/-!
# Factoring all vertices and electron lines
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

namespace Valid
variable (h : Valid X gr)
include h

open Spectral.Path (Vopen Fopen op op_sum)
variable (P : Params) (D : Ct) (x : Paint A B) (p' p : Momentum)
    (ℓ : Fin (L A B) → Momentum) (t : Ends) (d : Keys) (w : Bind A B)

theorem siteA_factor (i : Fin A.r) :
    localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w)
        (X.v (.inr (.inl i))).1 =
      node P D (x (.inl (A.cycle i))) (indices d.2.1 w.2.1.1)
        (A.electron (ℓ 0) (qa ℓ) i) (w.2.1.2.1 i) (w.2.1.2.2 i) (A.rule i) := by
  rw [at_node P D _ _ _ _ _ _ _ _ (h.legA i) (h.level0 _),h.flav_at,h.fα,h.fβ,
    show psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (.inr (.inl i))) =
      A.electron (ℓ 0) (qa ℓ) i from h.kinetic p' p ℓ (.inr (.inl i))]
  have hl : (h.fields t d w).2.2 ∘ (X.a ∘ pA) = indices d.2.1 w.2.1.1 :=
    funext fun s => h.fL t d w (pA s)
  rw [hl]
  rfl

theorem siteB_factor (i : Fin B.r) :
    localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w)
        (X.v (.inr (.inr i))).1 =
      node P D (x (.inr (B.cycle i))) (indices d.2.2 w.2.2.1)
        (B.electron (ℓ 0) (qb ℓ) i) (w.2.2.2.1 i) (w.2.2.2.2 i) (B.rule i) := by
  rw [at_node P D _ _ _ _ _ _ _ _ (h.legB i) (h.level0 _),h.flav_at,h.fα,h.fβ,
    show psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ) (X.v (.inr (.inr i))) =
      B.electron (ℓ 0) (qb ℓ) i from h.kinetic p' p ℓ (.inr (.inr i))]
  have hl : (h.fields t d w).2.2 ∘ (X.a ∘ pB) = indices d.2.2 w.2.2.1 :=
    funext fun s => h.fL t d w (pB s)
  rw [hl]
  rfl


theorem vertex_product :
    (∏ i, localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w) i) =
      Vopen P.e t.2.2 d.1.1 d.1.2 t.1 t.2.1 w.1 *
      siteTerm P D A (ℓ 0) (qa ℓ) d.2.1 (x ∘ Sum.inl) w.2.1 *
      siteTerm P D B (ℓ 0) (qb ℓ) d.2.2 (x ∘ Sum.inr) w.2.2 := by
  rw [h.splits,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type,Fin.prod_univ_three]
  simp only [h.ct_vertex,h.open_factor,h.siteA_factor,h.siteB_factor,siteTerm,Function.comp_apply,
    duo,level,Sum.elim_inl,Sum.elim_inr]
  have he :
      I * P.e * gamma (lor t.2.2 d w (.inl 0)) (alpha t.1 w (.inl 0)) (beta t.2.1 w (.inl 0)) *
      (I * P.e * gamma (lor t.2.2 d w (.inl 1)) (alpha t.1 w (.inl 1)) (beta t.2.1 w (.inl 1))) *
      (I * P.e * gamma (lor t.2.2 d w (.inl 2)) (alpha t.1 w (.inl 2)) (beta t.2.1 w (.inl 2))) =
      Vopen P.e t.2.2 d.1.1 d.1.2 t.1 t.2.1 w.1 := rfl
  rw [he]
  ring

theorem electron_product [Fintype (FermionLine C)] :
    (∏ e : FermionLine C, (1/I) * electronPropagator ((flavors P).mass (h.flav x e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) =
      Fopen P p' p (-(ℓ 0)) w.1 * (spinTerm P A (ℓ 0) (qa ℓ) (x ∘ Sum.inl) w.2.1 *
        spinTerm P B (ℓ 0) (qb ℓ) (x ∘ Sum.inr) w.2.2) := by
  rw [h.prod_e,Fintype.prod_sum_type,Fintype.prod_sum_type,Fin.prod_univ_two]
  simp only [h.heads,h.tails,h.flav_at,h.fα,h.fβ,h.mom_e,Fopen,sub_neg_eq_add]
  rfl

end Valid

end QED.ChainPilot.Mixed
end
