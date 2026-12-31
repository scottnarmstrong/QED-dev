module

public import QED.FourLoop.MuonTau.ReduceIIa.Rows

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex
open QED.WickModel (Params Contraction ClosedLoop)
open QED.Graded
open scoped Classical
open QED.ChainPilot.Marked
open QED.PowerCounting (Color coloring)

namespace QED.FourLoop.MuonTau

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {B : Host} {X : Data C B} {g : Grading κ} {F : Type}
variable (h : Valid X g) (P : Params) (Φ : Lepton.Flavors F)

/-- The checked marked routes enumerate actual closed cycles, independently of
how many flavour labels are available. -/
def markedOrbit : Loops B ≃ ClosedLoop C := Equiv.ofBijective _ (h.bijective P)

/-- A label per closed cycle determines the flavouring of all fermion vertices. -/
def markedColor (x : Loops B → F) : Color C F := x ∘ (markedOrbit h P).symm

def markedFlavor (x : Loops B → F) : Flavoring F κ := coloring Φ (markedColor h P x)

/-- Each open site carries the theory's open-line species. -/
theorem markedFlavor_open (x : Loops B → F) (i : Fin (B.m + 1)) :
    markedFlavor h P Φ x (X.v (.inl i)) = Φ.openLine := by
  have hv := PowerCounting.valid Φ (markedColor h P x)
  induction i using Fin.induction with
  | zero =>
    have he := hv (.inr (X.v (.inl 0)))
    rw [h.input, fermionFlavor, fermionFlavor] at he
    exact he.symm
  | succ j ih =>
    have he := hv (.inr (X.v (head (.inl j))))
    rw [h.internal, fermionFlavor, fermionFlavor] at he
    exact he.symm.trans ih

/-- Each closed site carries the chosen label of its cycle. -/
theorem markedFlavor_closed (x : Loops B → F) (i : Fin B.r) (j : Fin (B.A i).r) :
    markedFlavor h P Φ x (X.v (.inr ⟨i,j⟩)) = x ⟨i,(B.A i).cycle j⟩ := by
  let φ := markedFlavor h P Φ x
  have hv := PowerCounting.valid Φ (markedColor h P x)
  have he (k : ELine B) : φ (X.v (tail k)) = φ (X.v (head k)) := by
    have hc := hv (.inr (X.v (head k)))
    rw [h.internal, fermionFlavor, fermionFlavor] at hc
    exact hc
  have ho (z : Loops B) : φ (X.v (startSite z)) = x z := by
    have heq := GradedProof.VP2.fermionFlavor_eq_of_sameCycle Φ hv
      (Quotient.exact (Quotient.out_eq (h.orbit P z).1))
    have hs := congrFun (PowerCounting.read_color Φ (markedColor h P x)) (h.orbit P z)
    change fermionFlavor Φ φ (h.orbit P z).1.out = _ at hs
    change fermionFlavor Φ φ (h.orbit P z).1.out = fermionFlavor Φ φ (.inr (X.v (startSite z))) at heq
    rw [heq, fermionFlavor] at hs
    exact hs.trans (congrArg x ((markedOrbit h P).symm_apply_apply z))
  have hh := (B.A i).along (fun j => φ (X.v (.inr ⟨i,j⟩))) (fun j => he (.inr ⟨i,j⟩)) j
  exact hh.symm.trans (ho ⟨i,(B.A i).cycle j⟩)

/-- Sum once over the independent flavours of all closed cycles. -/
theorem marked_sum [Fintype F] (A : Flavoring F κ → ℂ) :
    ∑ φ ∈ Finset.univ.filter (Preserves Φ C), (loopWeight Φ C φ : ℂ) * A φ =
      ∑ x : Loops B → F, (∏ j, (Φ.coeff (x j) : ℂ)) * A (markedFlavor h P Φ x) := by
  classical
  rw [PowerCounting.color_sum]
  let e := (markedOrbit h P).arrowCongr (Equiv.refl F)
  refine (Fintype.sum_equiv e.symm _ _ fun x => ?_)
  have he : markedColor h P (e.symm x) = x := by
    funext z
    change x ((markedOrbit h P) ((markedOrbit h P).symm z)) = x z
    rw [Equiv.apply_symm_apply]
  rw [markedFlavor, he, ← (markedOrbit h P).prod_comp]
  rfl

end QED.FourLoop.MuonTau

end
end
