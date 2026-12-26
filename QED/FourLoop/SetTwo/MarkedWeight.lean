/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFlavor

/-!
# Orbit equality for every loop and the product of regulator weights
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
open Mixed (Orbit step weight)

namespace Valid
variable (h : Valid X gr)
include h

noncomputable def orbit (P : Params) (j : Loops H) : ClosedLoop C :=
  ⟨Quotient.mk _ (.inr (X.v (startSite j))),fun _ he => by
    have hf := GradedProof.VP2.fermionFlavor_eq_of_sameCycle _ (h.preserves P (fun _ => .inl 1))
      (Quotient.exact he)
    rw [Graded.fermionFlavor,Graded.fermionFlavor,h.flav_at,tint_at] at hf
    exact zero_ne_one (Sum.inl.inj hf)⟩

theorem bijective (P : Params) : Function.Bijective (h.orbit P) := by
  constructor
  · intro i j he
    by_contra hn
    let f : Paint H := fun k => if k = j then .inl 1 else .inl 0
    have hf := GradedProof.VP2.fermionFlavor_eq_of_sameCycle _ (h.preserves P f)
      (Quotient.exact (congrArg Subtype.val he))
    change h.flav f (X.v (startSite i)) = h.flav f (X.v (startSite j)) at hf
    rw [h.flav_at,h.flav_at,tint_at,tint_at] at hf
    simp [f,hn] at hf
  rintro ⟨q,hq⟩
  obtain ⟨y,rfl⟩ := Quotient.exists_rep q
  rcases y with i | t
  · exact absurd rfl (hq i)
  obtain ⟨s,rfl⟩ := h.fermions.2 t
  rcases s with i | ⟨j,i⟩
  · exfalso
    apply hq 0
    clear hq
    induction i using Fin.induction with
    | zero => exact (step h.input).symm
    | succ i hi => exact hi.trans (step (h.internal (.inl i))).symm
  refine ⟨⟨j,(H.A j).cycle i⟩,Subtype.ext ?_⟩
  exact (H.A j).along (fun k => (Quotient.mk _ (.inr (X.v (.inr ⟨j,k⟩))) : Orbit C))
    (fun k => (step (h.internal (.inr ⟨j,k⟩))).symm) i

theorem weights (P : Params) (x : Paint H) :
    (Graded.loopWeight (flavors P) C (h.flav x) : ℂ) =
      ∏ i, weight P (fun j => x ⟨i,j⟩ : Colors (H.A i)) := by
  classical
  unfold Graded.loopWeight
  rw [← (Equiv.ofBijective _ (h.bijective P)).prod_comp,Complex.ofReal_prod]
  have he : ∀ i, Graded.fermionFlavor (flavors P) (h.flav x) (h.orbit P i).1.out = x i := by
    intro i
    have hv := GradedProof.VP2.fermionFlavor_eq_of_sameCycle _ (h.preserves P x)
      (Quotient.exact (Quotient.out_eq (h.orbit P i).1))
    rw [hv]
    exact (h.flav_at x (startSite i)).trans (tint_at x i)
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  exact congrArg (fun r => ((flavors P).coeff r : ℂ)) (he ⟨i,j⟩)

end Valid

end QED.ChainPilot.Marked
end
