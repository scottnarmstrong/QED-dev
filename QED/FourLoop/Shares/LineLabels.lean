/-
Released under Apache 2.0. Ported from the marked-line files of SetTwo by port.py.
-/
module

public import QED.FourLoop.Shares.LineFlow

/-!
# Flavor, spin and Lorentz labels of a self-energy witness
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.Shares.Line
open QED.ChainPilot
open QED.ChainPilot.Marked hiding Data Valid balance Conserved
  matrix offset Invertible
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ}
variable {H : Host}
variable {X : Data C H} {gr : Graded.Grading κ}
open Complex QED.TwoLoop.Insertion
open scoped Real
open Mixed (weight)
open ChainProof.SetANest

abbrev Orbit (C : Contraction 1 0 κ) := Quotient (Equiv.Perm.SameCycle.setoid C.1.1)

theorem step {x y : Fin 1 ⊕ Wick.FermionVertex κ} (hx : C.1.1 x = y) :
    (Quotient.mk _ x : Orbit C) = Quotient.mk _ y :=
  Quotient.sound ⟨1,by simp [hx]⟩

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

namespace Valid
variable (h : Valid X gr)
include h

noncomputable def fields (t : Ends) (d : Keys H) (w : Bind H) : FieldsAt κ :=
  (alpha t.1 w ∘ h.sites.symm,beta t.2.1 w ∘ h.sites.symm,lor t.2.2 d w ∘ live ∘ h.ports.symm)

theorem fα (t : Ends) (d : Keys H) (w : Bind H) (s : Site H) :
    (h.fields t d w).1 (X.v s) = alpha t.1 w s := by simp only [fields,h.pre_v,Function.comp_apply]

theorem fβ (t : Ends) (d : Keys H) (w : Bind H) (s : Site H) :
    (h.fields t d w).2.1 (X.v s) = beta t.2.1 w s := by
  simp only [fields,h.pre_v,Function.comp_apply]

theorem fL (t : Ends) (d : Keys H) (w : Bind H) (s : Dock H) :
    (h.fields t d w).2.2 (X.a (live s)) = lor t.2.2 d w (live s) := by
  simp only [fields,h.pre_a,Function.comp_apply]

def read (X : Data C H) (s : FieldsAt κ) : (Id × Id) × Keys H × Bind H :=
  let a := s.1 ∘ X.v
  let b := s.2.1 ∘ X.v
  let l := s.2.2 ∘ X.a ∘ live
  ((a (.inl (Fin.last _)),b (.inl 0)),
    ((fun k => l (.inl k)),fun j => (l (.inr ⟨j,.inl 0⟩),l (.inr ⟨j,.inl 1⟩))),
    ((fun i => a (.inl i.castSucc)),fun i => b (.inl i.succ)),
    fun j => extractCell (fun i => a (.inr ⟨j,i⟩)) (fun i => b (.inr ⟨j,i⟩))
      (fun k => l (.inr ⟨j,k⟩)))

theorem fA (t : Ends) (d : Keys H) (w : Bind H) (k : Fin H.b) :
    (h.fields t d w).2.2 (X.a (.inl (some k))) = d.1 k := h.fL t d w (.inl k)

theorem fB (t : Ends) (d : Keys H) (w : Bind H) (x : (i : Fin H.r) × (H.A i).Photon) :
    (h.fields t d w).2.2 (X.a (.inr x)) = indices (d.2 x.1) (w.2 x.1).1 x.2 :=
  h.fL t d w (.inr x)

/-- The label at the absent probe is a parameter that does not enter the fields. -/
noncomputable def fieldEquiv (μ : Id) : ((Id × Id) × Keys H × Bind H) ≃ FieldsAt κ where
  toFun t := h.fields (t.1.1,t.1.2,μ) t.2.1 t.2.2
  invFun := read X
  left_inv t := by
    simp only [read,extractCell,Function.comp_apply,h.fα,h.fβ,h.fA,h.fB,alpha,beta,live,
      Fin.snoc_last,Fin.snoc_castSucc,Fin.cons_zero,Fin.cons_succ]
    rfl
  right_inv t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext u
      obtain ⟨s,rfl⟩ := h.fermions.2 u
      rw [h.fα]
      rcases s with j|⟨i,j⟩
      · cases j using Fin.lastCases <;> simp only [alpha,Fin.snoc_last,Fin.snoc_castSucc] <;> rfl
      rfl
    · funext u
      obtain ⟨s,rfl⟩ := h.fermions.2 u
      rw [h.fβ]
      rcases s with j|⟨i,j⟩
      · cases j using Fin.cases <;> simp only [beta,Fin.cons_zero,Fin.cons_succ] <;> rfl
      rfl
    · funext u
      obtain ⟨s,rfl⟩ := h.slots.2 u
      refine (h.fL _ _ _ s).trans ?_
      rcases s with j | ⟨i,j|⟨k,b⟩⟩
      · rfl
      · fin_cases j <;> rfl
      · cases b <;> rfl

theorem external_fields (a b : Wick.FermionVertex κ → Id) (l : Wick.PhotonSlot κ → Id)
    (i j : Id) :
    ((∀ i' t, C.1.1 (.inl i') = .inr t → a t = i) ∧
        (∀ t i', C.1.1 (.inr t) = .inl i' → b t = j) ∧
        (∀ (j' : Fin 0) u, C.1.2 (.inl j') = .inr u → l u = (![] : Fin 0 → Id) j')) ↔
      (a (X.v (.inl (Fin.last _))),b (X.v (.inl 0))) = (i,j) := by
  simp only [Fin.forall_fin_one,h.output,h.input_iff,Sum.inr.injEq,forall_eq,forall_eq',
    Prod.mk.injEq,IsEmpty.forall_iff,and_true]

theorem constrain (i j μ : Id)
    (F : (Wick.FermionVertex κ → Id) → (Wick.FermionVertex κ → Id) →
      (Wick.PhotonSlot κ → Id) → ℂ) :
    (∑ α, ∑ β, ∑ l, (if (∀ i' t, C.1.1 (.inl i') = .inr t → α t = i) ∧
        (∀ t i', C.1.1 (.inr t) = .inl i' → β t = j) ∧
        (∀ (j' : Fin 0) a, C.1.2 (.inl j') = .inr a →
          l a = (![] : Fin 0 → Id) j') then (1:ℂ) else 0) * F α β l) =
      ∑ d, ∑ w, let s := h.fields (i,j,μ) d w; F s.1 s.2.1 s.2.2 := by
  let Y := fun t : FieldsAt κ =>
    if (t.1 (X.v (.inl (Fin.last _))),t.2.1 (X.v (.inl 0))) = (i,j)
    then F t.1 t.2.1 t.2.2 else 0
  calc
    _ = ∑ t, Y t := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Y,h.external_fields,ite_mul,one_mul,zero_mul]
    _ = _ := by
      rw [← (h.fieldEquiv μ).sum_comp,Fintype.sum_prod_type]
      have he (t : Id × Id) (d : Keys H) (w : Bind H) :
          Y (h.fieldEquiv μ (t,d,w)) =
          if t = (i,j) then
            let s := h.fields (i,j,μ) d w
            F s.1 s.2.1 s.2.2
          else 0 := by
        change Y (h.fields (t.1,t.2,μ) d w) = _
        simp only [Y,h.fα,h.fβ]
        have ht : (alpha t.1 w (.inl (Fin.last _)),beta t.2 w (.inl 0)) = t := by
          simp only [alpha,beta,Fin.snoc_last,Fin.cons_zero]
        rw [ht]
        split <;> simp_all only
      conv_lhs => arg 2; ext; rw [Fintype.sum_prod_type]
      simp only [he,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,
        ↓reduceIte]
end Valid

end QED.FourLoop.Shares.Line
end
