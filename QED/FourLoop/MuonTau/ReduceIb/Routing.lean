module

public import QED.FourLoop.SetOne.MixJoint
public import QED.FourLoop.MuonTau.Links

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open QED.Graded QED.OrderNine Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real QED.TwoLoop.Enumeration

namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}
variable {F : Type} [Fintype F] [DecidableEq F]
variable (Φ : Lepton.Flavors F)

abbrev LoopColors (F : Type) (A : Piece) := Fin A.n → F
abbrev LoopPaint (F : Type) (A B : Piece) := Loops A B → F

def tintWith (x : LoopPaint F A B) : Site A B → F
  | .inl _ => Φ.openLine
  | .inr (.inl i) => x (.inl (A.cycle i))
  | .inr (.inr i) => x (.inr (B.cycle i))

omit [Fintype F] [DecidableEq F] in
theorem tintWith_at (x : LoopPaint F A B) (j : Loops A B) : tintWith Φ x (startSite j) = x j := by
  cases j <;> simp only [startSite,tintWith,Piece.root]

namespace Valid
variable (h : Valid X gr)
include h

noncomputable def flavWith (x : LoopPaint F A B) : Graded.Flavoring F κ := tintWith Φ x ∘ h.sites.symm

omit [Fintype F] [DecidableEq F] in
theorem flavWith_at (x : LoopPaint F A B) (s : Site A B) : h.flavWith Φ x (X.v s) = tintWith Φ x s := by
  simp only [flavWith,h.pre_v,Function.comp_apply]

omit [Fintype F] [DecidableEq F] in
theorem preservesWith (x : LoopPaint F A B) :
    Graded.Preserves Φ C (h.flavWith Φ x) := by
  rintro (i|t)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h.output,Graded.fermionFlavor,Graded.fermionFlavor,h.flavWith_at Φ,tintWith]
  obtain ⟨s,rfl⟩ := h.fermions.2 t
  have he (j : ELine A B) :
      Graded.fermionFlavor Φ (h.flavWith Φ x) (C.1.1 (.inr (X.v (head j)))) =
      Graded.fermionFlavor Φ (h.flavWith Φ x) (Sum.inr (X.v (head j)) :
        Fin 1 ⊕ Wick.FermionVertex κ) := by
    rw [h.internal,Graded.fermionFlavor,Graded.fermionFlavor,h.flavWith_at Φ,h.flavWith_at Φ]
    rcases j with j|j|j <;> simp only [head,tail,tintWith,Piece.one]
  rcases s with i | j
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [h.input,Graded.fermionFlavor,Graded.fermionFlavor,h.flavWith_at Φ,tintWith]
    · exact he (.inl 0)
    exact he (.inl 1)
  exact he (.inr j)

omit [Fintype F] [DecidableEq F] in
theorem unique_flavWith {φ : Graded.Flavoring F κ}
    (hh : Graded.Preserves Φ C φ) :
    h.flavWith Φ (fun i => φ (X.v (startSite i))) = φ := by
  have h0 := hh (.inr (X.v (.inl 0)))
  have h1 := hh (.inr (X.v (head (.inl 0))))
  have h2 := hh (.inl 0)
  rw [h.input,Graded.fermionFlavor,Graded.fermionFlavor] at h0
  rw [h.internal,Graded.fermionFlavor,Graded.fermionFlavor] at h1
  rw [h.output,Graded.fermionFlavor,Graded.fermionFlavor] at h2
  funext t
  obtain ⟨s,rfl⟩ := h.fermions.2 t
  rw [h.flavWith_at Φ]
  have he (j : ELine A B) : φ (X.v (tail j)) = φ (X.v (head j)) := by
    have hc := hh (.inr (X.v (head j)))
    rw [h.internal,Graded.fermionFlavor,Graded.fermionFlavor] at hc
    exact hc
  rcases s with i | i | i
  · fin_cases i
    · exact h0
    · exact h0.trans h1
    · exact h2.symm
  · exact A.along (fun i => φ (X.v (.inr (.inl i)))) (fun j => he (.inr (.inl j))) i
  exact B.along (fun i => φ (X.v (.inr (.inr i)))) (fun j => he (.inr (.inr j))) i

omit [DecidableEq F] in
theorem sum_flavWith [Fintype (Graded.Flavoring F κ)]
    [DecidablePred (Graded.Preserves Φ C)] (G : Graded.Flavoring F κ → ℂ) :
    ∑ φ ∈ (Finset.univ : Finset (Graded.Flavoring F κ)).filter
      (Graded.Preserves Φ C), G φ = ∑ x : LoopPaint F A B, G (h.flavWith Φ x) := by
  refine Finset.sum_nbij' (fun φ i => φ (X.v (startSite i))) (h.flavWith Φ)
    (fun _ _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.preservesWith Φ x⟩)
    (fun φ hh => h.unique_flavWith Φ (Finset.mem_filter.mp hh).2) ?_ ?_
  · intro x _
    funext i
    rw [h.flavWith_at Φ,tintWith_at]
  · intro φ hh
    rw [h.unique_flavWith Φ (Finset.mem_filter.mp hh).2]

end Valid

noncomputable def weightWith (x : LoopColors F A) :=
  ∏ i, (Φ.coeff (x i):ℂ)

namespace Valid
variable (h : Valid X gr)
include h

omit [Fintype F] [DecidableEq F] in
theorem weightsWith (P : Params) (x : LoopPaint F A B) :
    (Graded.loopWeight Φ C (h.flavWith Φ x) : ℂ) =
      weightWith Φ (x ∘ Sum.inl : LoopColors F A) * weightWith Φ (x ∘ Sum.inr : LoopColors F B) := by
  classical
  unfold Graded.loopWeight
  rw [← (Equiv.ofBijective _ (h.bijective P)).prod_comp,Complex.ofReal_prod]
  have he : ∀ i, Graded.fermionFlavor Φ (h.flavWith Φ x) (h.orbit P i).1.out = x i := by
    intro i
    have hv := GradedProof.VP2.fermionFlavor_eq_of_sameCycle _ (h.preservesWith Φ x)
      (Quotient.exact (Quotient.out_eq (h.orbit P i).1))
    rw [hv]
    exact (h.flavWith_at Φ x (startSite i)).trans (tintWith_at Φ x i)
  rw [show weightWith Φ (x ∘ Sum.inl : LoopColors F A) * weightWith Φ (x ∘ Sum.inr : LoopColors F B) =
    ∏ i, (Φ.coeff (x i):ℂ) from (Fintype.prod_sum_type (fun i : Loops A B => (Φ.coeff (x i):ℂ))).symm]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (fun r => (Φ.coeff r : ℂ)) (he i)

end Valid

end QED.ChainPilot.Mixed

end
