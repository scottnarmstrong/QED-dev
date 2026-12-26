/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixColor

/-!
# The product of the Pauli–Villars weights
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

abbrev Orbit (C : Contraction 1 1 κ) := Quotient (Equiv.Perm.SameCycle.setoid C.1.1)

noncomputable def weight (P : Params) (x : Colors A) :=
  ∏ i, ((flavors P).coeff (x i):ℂ)

theorem step {x y : Fin 1 ⊕ Wick.FermionVertex κ} (hx : C.1.1 x = y) :
    (Quotient.mk _ x : Orbit C) = Quotient.mk _ y := by
  subst y
  exact Quotient.sound (Equiv.Perm.SameCycle.refl C.1.1 x).apply_right

namespace Valid
variable (h : Valid X gr)
include h

noncomputable def orbit (P : Params) (j : Loops A B) : ClosedLoop C :=
  ⟨Quotient.mk _ (.inr (X.v (startSite j))),fun _ he => by
    have hf := GradedProof.VP2.fermionFlavor_eq_of_sameCycle _ (h.preserves P (fun _ => .inl 1))
      (Quotient.exact he)
    rw [Graded.fermionFlavor,Graded.fermionFlavor,h.flav_at,tint_at] at hf
    exact zero_ne_one (Sum.inl.inj hf)⟩

theorem bijective (P : Params) : Function.Bijective (h.orbit P) := by
  constructor
  · intro i j he
    by_contra hn
    let f : Paint A B := fun k => if k = j then .inl 1 else .inl 0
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
  rcases s with i | i | i
  · exfalso
    apply hq 0
    fin_cases i
    · exact (step h.input).symm
    · exact (step h.output).trans (step (h.internal (.inl 1)))
    · exact step h.output
  · refine ⟨.inl (A.cycle i),Subtype.ext ?_⟩
    exact A.along (fun t => (Quotient.mk _ (.inr (X.v (.inr (.inl t)))) : Orbit C))
      (fun j => (step (h.internal (.inr (.inl j)))).symm) i
  · refine ⟨.inr (B.cycle i),Subtype.ext ?_⟩
    exact B.along (fun t => (Quotient.mk _ (.inr (X.v (.inr (.inr t)))) : Orbit C))
      (fun j => (step (h.internal (.inr (.inr j)))).symm) i

theorem weights (P : Params) (x : Paint A B) :
    (Graded.loopWeight (flavors P) C (h.flav x) : ℂ) =
      weight P (x ∘ Sum.inl : Colors A) * weight P (x ∘ Sum.inr : Colors B) := by
  classical
  unfold Graded.loopWeight
  rw [← (Equiv.ofBijective _ (h.bijective P)).prod_comp,Complex.ofReal_prod]
  have he : ∀ i, Graded.fermionFlavor (flavors P) (h.flav x) (h.orbit P i).1.out = x i := by
    intro i
    have hv := GradedProof.VP2.fermionFlavor_eq_of_sameCycle _ (h.preserves P x)
      (Quotient.exact (Quotient.out_eq (h.orbit P i).1))
    rw [hv]
    exact (h.flav_at x (startSite i)).trans (tint_at x i)
  rw [show weight P (x ∘ Sum.inl : Colors A) * weight P (x ∘ Sum.inr : Colors B) =
    ∏ i, ((flavors P).coeff (x i):ℂ) from (Fintype.prod_sum_type (fun i : Loops A B => ((flavors P).coeff (x i):ℂ))).symm]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (fun r => ((flavors P).coeff r : ℂ)) (he i)

end Valid

end QED.ChainPilot.Mixed
end
