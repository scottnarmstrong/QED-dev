/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNineDisjoint
public import QED.FourLoop.OpenLine.OpenFixed
public import QED.FourLoop.Statement.OrderNineRemainder

/-!
# The exact four-way split and a complex-valued open contribution at fixed cutoffs
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration Real
namespace QED.OrderNine
noncomputable section


open OpenCatalogue

def openSector : Amplitude := fun P D p' p ε => Routing.openLine P (flavors P) D ε p' p

/-- The complementary family may include a photon counterterm without a closed loop. -/
def otherSector : Amplitude := fun P D p' p ε =>
  Graded.familyVertex {P with ε} (flavors P) D
    (fun C g => (restSel C g ∧ ¬ Mixed.selects Mixed.table C g) ∧ ¬ ThreeLoop.IsOpenLineOnly C)
    9 p' p

theorem split_open : Mixed.others = openSector + otherSector := by
  funext P D p' p ε
  unfold Mixed.others Mixed.complement
  rw [filtered _ _ _ _ _ _ _ (fun C => ThreeLoop.IsOpenLineOnly C)]
  have he : (fun {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
       (g : Graded.Grading κ) =>
       (restSel C g ∧ ¬ Mixed.selects Mixed.table C g) ∧ ThreeLoop.IsOpenLineOnly C) =
      (fun {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
        (_ : Graded.Grading κ) => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) := by
    funext N κ C g
    exact propext ⟨fun h => ⟨h.1.1.1.1,h.2⟩,fun h => ⟨open_others h.2 h.1 g,h.2⟩⟩
  rw [he]
  rfl

theorem four_parts : total = triple + Mixed.selected + (openSector + otherSector) := by
  rw [split_two,split_open]
  rfl

def openValue (P : Params) (D : Ct) := Routing.result P (flavors P) D

/-- The error here measures transfer dependence at fixed cutoffs. -/
def At (Y : Amplitude) (z : ℂ) (r : ℝ) (P : Params) (D : Ct) : Prop :=
  ∃ Q > 0, ∀ p' p, shell P.m Q p' p →
    ∃ V F, Approaches (Y P D p' p) V ∧ OneLoop.IsFormFactorPair P.e P.m p' p V F ∧
      ‖observable P F - z‖ < r

theorem close_iff {Y : Amplitude} {A r : ℝ} {P : Params} {D : Ct} :
    CloseAt Y A r P D ↔ At Y A r P D := Iff.rfl

theorem open_at {P : Params} (hx : Regulated P) (D : Ct) {r : ℝ} (hr : 0 < r) :
    At openSector (openValue P D) r P D := by
  obtain ⟨q,hq,h⟩ := Routing.fixed P (flavors P) D hx.hm hx.he hx.hγ hx.hΛ r hr
  refine ⟨q,hq,?_⟩
  rintro p' p ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨⟨V,hV,-⟩,hf⟩ := h p' p ⟨h₁,h₂,h₃,h₄,h₅⟩ h₆
  obtain ⟨⟨F,hF,-⟩,hv⟩ := hf V hV
  exact ⟨V,F,hV,hF,hv _ hF⟩

end
end QED.OrderNine
end
