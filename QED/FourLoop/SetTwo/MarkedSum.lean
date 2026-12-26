/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFactors

/-!
# Spin sums on the host and on each polarization are independent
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

noncomputable def spinPath (P : Params) (D : Ct) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (y : Spin H) :=
  (∏ j, atOpen P D H p' p ℓ t d y j) * spine P H p' p ℓ y * links P H p' p ℓ d

noncomputable def onHost (P : Params) (D : Ct) (H : Host) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) :=
  ∑ y, spinPath P D H p' p ℓ t d y

theorem independent {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S]
    {B : ι → Type} [∀ i, Fintype (B i)]
    (f : S → ℂ) (g : (i : ι) → B i → ℂ) :
    (∑ z : S × ((i : ι) → B i), f z.1 * ∏ i, g i (z.2 i)) =
      (∑ x, f x) * ∏ i, ∑ y, g i y := by
  rw [Fintype.sum_prod_type,Fintype.prod_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

namespace Valid
variable (h : Valid X gr)
include h
variable (P : Params) (D : Ct) (x : Paint H) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (w : Bind H)

open scoped Classical in
theorem point (hw : Wired H) :
    (∏ i, localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w) i) *
    (∏ e : FermionLine C, (1/I) * electronPropagator ((flavors P).mass (h.flav x e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) *
    (∏ g : PhotonLine C, (1/I)*photonPropagator P.mγ P.Λ P.ε (h.mom p' p ℓ (.inr g))
      ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) =
    spinPath P D H p' p ℓ t d w.1 * ∏ i, pieceTerm P D (H.A i)
      (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i) (colors x i) (w.2 i) := by
  rw [h.vertex_product P D x p' p ℓ t d w hw,h.electron_product,h.photon_product]
  simp only [pieceTerm,spinPath,Finset.prod_mul_distrib]
  ring

theorem amplitude (hw : Wired H) :
    Graded.contractionAmplitude P (flavors P) D C (h.flav x) gr (fun _ => p) (fun _ => p'-p)
      (h.mom p' p ℓ) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
    ∑ d, onHost P D H p' p ℓ t d *
      ∏ i, ∑ w, pieceTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i)
        (d.2 i) (colors x i) w := by
  classical
  rw [Graded.contractionAmplitude,h.constrain]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Eq.trans ?_ (independent (spinPath P D H p' p ℓ t d) (fun i =>
    pieceTerm P D (H.A i) (feed H p' p ℓ i) (pickLoop H ℓ i) (d.2 i) (colors x i)))
  exact Finset.sum_congr rfl fun w _ => h.point P D x p' p ℓ t d w hw

end Valid

end QED.ChainPilot.Marked
end
