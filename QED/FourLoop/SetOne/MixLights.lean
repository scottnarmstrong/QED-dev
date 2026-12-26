/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixFactors

/-!
# Every photon line, and the pointwise spinor sum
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

theorem light_neg (P : Params) (k : Momentum) (i j : Id) : light P (-k) i j = light P k i j := by
  rw [light,light,photonPropagator_neg']

theorem light_comm (P : Params) (k : Momentum) (i j : Id) : light P k i j = light P k j i := by
  rw [light,light,photonPropagator_comm']

namespace Valid
variable (h : Valid X gr)
include h

open Spectral.Path (Vopen Fopen op op_sum)
variable (P : Params) (D : Ct) (x : Paint A B) (p' p : Momentum)
    (ℓ : Fin (L A B) → Momentum) (t : Ends) (d : Keys) (w : Bind A B)

theorem photon (j : PLine A B) :
    light P (h.mom p' p ℓ (.inr (X.g j))) ((h.fields t d w).2.2 (X.g j).1)
      ((h.fields t d w).2.2 (X.g j).head) =
    light P (pG ℓ j) (lor t.2.2 d w (start j)) (lor t.2.2 d w (stop j)) := by
  rw [h.mom_g,h.src,h.dst,h.fL,h.fL]
  cases X.rev j
  · rfl
  · simp only [↓reduceIte,light_neg]
    exact light_comm ..

theorem photon_product [Fintype (PhotonLine C)] :
    (∏ g : PhotonLine C, (1/I)*photonPropagator P.mγ P.Λ P.ε (h.mom p' p ℓ (.inr g))
      ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) =
      Mixed.links P (ℓ 0) d * (internalTerm P A (ℓ 0) (qa ℓ) w.2.1 *
        internalTerm P B (ℓ 0) (qb ℓ) w.2.2) := by
  change (∏ g : PhotonLine C, light P (h.mom p' p ℓ (.inr g)) ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) = _
  rw [h.prod_g,Fintype.prod_sum_type,Fintype.prod_sum_type,Fin.prod_univ_three]
  simp only [h.photon,pG,light_neg]
  rfl

open scoped Classical in
theorem point :
    (∏ i, localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w) i) *
    (∏ e : FermionLine C, (1/I) * electronPropagator ((flavors P).mass (h.flav x e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) ((h.fields t d w).2.1 e.1) ((h.fields t d w).1 e.tail)) *
    (∏ g : PhotonLine C, (1/I)*photonPropagator P.mγ P.Λ P.ε (h.mom p' p ℓ (.inr g))
      ((h.fields t d w).2.2 g.1) ((h.fields t d w).2.2 g.head)) =
    Vopen P.e t.2.2 d.1.1 d.1.2 t.1 t.2.1 w.1 * Fopen P p' p (-(ℓ 0)) w.1 *
      Mixed.links P (ℓ 0) d *
      pieceTerm P D A (ℓ 0) (qa ℓ) d.2.1 (x ∘ Sum.inl) w.2.1 *
      pieceTerm P D B (ℓ 0) (qb ℓ) d.2.2 (x ∘ Sum.inr) w.2.2 := by
  rw [h.vertex_product,h.electron_product,h.photon_product]
  unfold pieceTerm
  ring

theorem amplitude :
    Graded.contractionAmplitude P (flavors P) D C (h.flav x) gr (fun _ => p) (fun _ => p'-p)
      (h.mom p' p ℓ) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
    ∑ d : Keys, op P p' p (-(ℓ 0)) t.2.2 t.1 t.2.1 d.1.1 d.1.2 * Mixed.links P (ℓ 0) d *
      (∑ r, pieceTerm P D A (ℓ 0) (qa ℓ) d.2.1 (x ∘ Sum.inl) r) *
      (∑ s, pieceTerm P D B (ℓ 0) (qb ℓ) d.2.2 (x ∘ Sum.inr) s) := by
  classical
  rw [Graded.contractionAmplitude,h.constrain]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← op_sum,Fintype.sum_prod_type]
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => lhs; rw [Finset.mul_sum]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ =>
    h.point P D x p' p ℓ t d (y,r,s)
end Valid

end QED.ChainPilot.Mixed
end
