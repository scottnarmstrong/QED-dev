module

public import QED.FourLoop.SetOne.TripleRoute
public import QED.FourLoop.PowerCounting.FlowColor

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex QED.WickModel QED.OneLoop QED.Dirac
open QED.ChainProof.HCBB2 QED.ChainProof.HCValue QED.TwoLoop.NestedVP
open QED.PowerCounting (Color coloring tag tag_around tag_open tag_rep)

namespace QED.ChainPilot.Spectral.Path

variable {N n d : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
  {S : Shape n d} {X : Data C n d}

namespace Valid

variable (h : Valid X S)
include h

/-- The closed cycles are indexed by the bubble sites in the routing witness. -/
def bubbleEquiv : Fin n ≃ ClosedLoop C := Equiv.ofBijective _ ⟨h.cycle_inj, h.cycle_surj⟩

/-- Open sites carry no closed-cycle tag. -/
theorem tag_open_site (i : Fin 3) : tag C (.inr (X.v (.inl i))) = none := by
  fin_cases i
  · have e := tag_around C (.inr (X.v (.inl 0)))
    rw [h.input, tag_open] at e
    exact e.symm
  · have e := tag_around C (.inr (X.v (.inl 1)))
    rw [show C.1.1 (.inr (X.v (.inl 1))) = .inr (X.v (.inl 0)) from h.internal (.inl 0),
      ] at e
    have e0 := tag_around C (.inr (X.v (.inl 0)))
    rw [h.input, tag_open] at e0
    exact e.symm.trans e0.symm
  · have e := tag_around C (.inl 0)
    rw [h.output, tag_open] at e
    exact e

/-- The two fermion vertices of one bubble carry the same tag. -/
theorem tag_bubble_site (i : Fin n) (b : Bool) :
    tag C (.inr (X.v (.inr (i,b)))) = some (h.bubbleCycle i) := by
  have e : tag C (.inr (X.v (.inr (i,false)))) = some (h.bubbleCycle i) := by
    have he := tag_rep (h.bubbleCycle i)
    unfold tag at he ⊢
    rw [show PowerCounting.orbit C (h.bubbleCycle i).1.out =
      PowerCounting.orbit C (.inr (X.v (.inr (i,false)))) from Quotient.out_eq _] at he
    exact he
  cases b
  · exact e
  · have he := tag_around C (.inr (X.v (.inr (i,true))))
    rw [show C.1.1 (.inr (X.v (.inr (i,true)))) = .inr (X.v (.inr (i,false)))
      from h.internal (.inr (i,true)), e] at he
    exact he.symm

variable {F : Type} (Φ : Lepton.Flavors F)

/-- A choice of independent loop flavours, reindexed by the bubble witness. -/
def loopColor (x : Fin n → F) : Color C F := x ∘ h.bubbleEquiv.symm

theorem color_at_open (x : Fin n → F) (i : Fin 3) :
    (coloring Φ (h.loopColor x)) (X.v (.inl i)) = Φ.openLine := by
  simp [coloring, h.tag_open_site]

theorem color_at_bubble (x : Fin n → F) (i : Fin n) (b : Bool) :
    (coloring Φ (h.loopColor x)) (X.v (.inr (i,b))) = x i := by
  have e : h.bubbleEquiv i = h.bubbleCycle i := rfl
  simp [coloring, h.tag_bubble_site, loopColor, ← e]

def liftFlavor (φ : Graded.Flavoring F κ) : Lepton.Flavoring Φ κ :=
  ⟨φ, fun t ht => by
    obtain ⟨s, rfl⟩ := h.fermions.2 t
    exact absurd (h.gauge s) ht⟩

open scoped Classical in
/-- Reindex the entire flavour sum using the existing closed-cycle colour bijection. -/
theorem sum_colors [Fintype F] [DecidableEq F] (G : Lepton.Flavoring Φ κ → ℂ) :
    ∑ φ ∈ Finset.univ.filter (Lepton.Preserves Φ C), (Lepton.loopWeight Φ C φ : ℂ) * G φ =
      ∑ x : Fin n → F, (∏ i, (Φ.coeff (x i) : ℂ)) * G (h.liftFlavor Φ (coloring Φ (h.loopColor x))) := by
  classical
  have he : (∑ φ ∈ Finset.univ.filter (Lepton.Preserves Φ C),
      (Lepton.loopWeight Φ C φ : ℂ) * G φ) =
      ∑ φ ∈ Finset.univ.filter (Graded.Preserves Φ C),
        (Graded.loopWeight Φ C φ : ℂ) * G (h.liftFlavor Φ φ) := by
    refine Finset.sum_nbij' Subtype.val (h.liftFlavor Φ) ?_ ?_ ?_ ?_ ?_
    · intro φ hφ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2⟩
    · intro φ hφ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2⟩
    · intro φ _
      rfl
    · intro φ _
      rfl
    · intro φ _
      rfl
  rw [he]
  change (∑ φ ∈ Finset.univ.filter (Graded.Preserves Φ C),
    (Graded.loopWeight Φ C φ : ℂ) * (G ∘ h.liftFlavor Φ) φ) = _
  rw [PowerCounting.color_sum Φ C (G ∘ h.liftFlavor Φ)]
  let e : (Fin n → F) ≃ Color C F := Equiv.arrowCongr h.bubbleEquiv (Equiv.refl F)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∏ z, (Φ.coeff (h.loopColor x z) : ℂ)) * G (h.liftFlavor Φ (coloring Φ (h.loopColor x))) = _
  rw [← h.bubbleEquiv.prod_comp]
  simp [loopColor]

end Valid
end QED.ChainPilot.Spectral.Path
end
end
