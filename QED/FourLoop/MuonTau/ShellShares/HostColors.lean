module

public import QED.FourLoop.MuonTau.ShellShares.Affine
public import QED.FourLoop.Shares.LineLabels
public import QED.FourLoop.SetTwo.MarkedWeight

/-! Closed-cycle flavour sums for routed self-energy and vertex hosts. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel (Params Contraction ClosedLoop)
open Graded
open PowerCounting (Color coloring tag tag_around tag_open classify)
open ChainPilot.Marked

noncomputable section

variable {N na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 na κ}
variable {H : Host} {F : Type} [Fintype F] (Φ : Lepton.Flavors F)

/-- Apply the generic colouring to the cycles named by a host witness. -/
def hostColoring (e : Loops H ≃ ClosedLoop C) (x : Loops H → F) : Flavoring F κ :=
  coloring Φ (x ∘ e.symm)

/-- The signed coefficient of the closed loop is distributed once, regardless
of the number of fermion vertices in that loop. -/
theorem hostColor_sum (e : Loops H ≃ ClosedLoop C) (A : Flavoring F κ → ℂ) :
    ∑ φ ∈ Finset.univ.filter (Preserves Φ C), (loopWeight Φ C φ : ℂ) * A φ =
      ∑ x : Loops H → F, (∏ i, (Φ.coeff (x i) : ℂ)) * A (hostColoring Φ e x) := by
  rw [PowerCounting.color_sum]
  let E : (Loops H → F) ≃ Color C F := Equiv.arrowCongr e (Equiv.refl F)
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∏ z, (Φ.coeff ((x ∘ e.symm) z) : ℂ)) * A (coloring Φ (x ∘ e.symm)) = _
  rw [← e.prod_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hostColoring]

omit [Fintype F] in
theorem hostColor_open (e : Loops H ≃ ClosedLoop C) (x : Loops H → F) (t : Wick.FermionVertex κ)
    (ht : tag C (.inr t) = none) : hostColoring Φ e x t = Φ.openLine := by
  simp only [hostColoring, coloring, ht, Option.elim]

omit [Fintype F] in
theorem hostColor_closed (e : Loops H ≃ ClosedLoop C) (x : Loops H → F) (t : Wick.FermionVertex κ)
    (i : Loops H) (ht : tag C (.inr t) = some (e i)) : hostColoring Φ e x t = x i := by
  simp only [hostColoring, coloring, ht, Option.elim, Function.comp_apply, Equiv.symm_apply_apply]

variable {gr : Grading κ}

/-- The site of a closed cycle named by the existing routing equivalence. -/
private theorem tag_closed_of_orbit (a : PowerCounting.SpinEnds C) (z : ClosedLoop C)
    (h : PowerCounting.orbit C a = z.1) : tag C a = some z := by
  unfold tag
  have hz : ∀ i : Fin 1, PowerCounting.orbit C (.inl i) ≠ z.1 := z.2
  rw [h, classify, dite_eq_left hz]

section Self

variable {C : Contraction 1 0 κ} {X : Shares.Line.Data C H}
variable (h : Shares.Line.Valid X gr)
include h

/-- The same loop naming used by the one-lepton self-energy routing. -/
def selfCycles (P : Params) : Loops H ≃ ClosedLoop C := Equiv.ofBijective (h.orbit P) (h.bijective P)

theorem selfCycles_open (i : Fin (H.m + 1)) : tag C (.inr (X.v (.inl i))) = none := by
  induction i using Fin.induction with
  | zero =>
    have ht := (tag_around C (.inr (X.v (.inl 0)))).symm
    rw [h.input, tag_open] at ht
    exact ht
  | succ i hi =>
    have ht := (tag_around C (.inr (X.v (head (.inl i))))).symm
    rw [h.internal] at ht
    exact ht.trans hi

theorem selfCycles_closed (P : Params) (i : Fin H.r) (j : Fin (H.A i).r) :
    tag C (.inr (X.v (.inr ⟨i,j⟩))) = some (selfCycles h P ⟨i,(H.A i).cycle j⟩) := by
  apply tag_closed_of_orbit
  exact ((H.A i).along (fun k => PowerCounting.orbit C (.inr (X.v (.inr ⟨i,k⟩))))
    (fun k => (Shares.Line.step (h.internal (.inr ⟨i,k⟩))).symm) j).symm

end Self

section Vertex

variable {C : Contraction 1 1 κ} {X : Data C H}
variable (h : Valid X gr)
include h

/-- The same loop naming used by the one-lepton vertex routing. -/
def vertexCycles (P : Params) : Loops H ≃ ClosedLoop C := Equiv.ofBijective (h.orbit P) (h.bijective P)

theorem vertexCycles_open (i : Fin (H.m + 1)) : tag C (.inr (X.v (.inl i))) = none := by
  induction i using Fin.induction with
  | zero =>
    have ht := (tag_around C (.inr (X.v (.inl 0)))).symm
    rw [h.input, tag_open] at ht
    exact ht
  | succ i hi =>
    have ht := (tag_around C (.inr (X.v (head (.inl i))))).symm
    rw [h.internal] at ht
    exact ht.trans hi

theorem vertexCycles_closed (P : Params) (i : Fin H.r) (j : Fin (H.A i).r) :
    tag C (.inr (X.v (.inr ⟨i,j⟩))) = some (vertexCycles h P ⟨i,(H.A i).cycle j⟩) := by
  apply tag_closed_of_orbit
  exact ((H.A i).along (fun k => PowerCounting.orbit C (.inr (X.v (.inr ⟨i,k⟩))))
    (fun k => (ChainPilot.Mixed.step (h.internal (.inr ⟨i,k⟩))).symm) j).symm

end Vertex

end
end QED.FourLoop.MuonTau

end
