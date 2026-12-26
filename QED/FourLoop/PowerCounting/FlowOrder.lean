/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Levels needed for a flavored counterterm on an internal fermion line
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

open QED.Graded

theorem slot_bound (g : Grading κ) (t : Wick.FermionVertex κ) (h : κ t.1 ≠ .gauge) :
    (∑ i, (κ i).photonSlots) + 2 * (level g t.1 + 1) ≤ gradedOrder κ g := by
  let d (i : Fin N) := (κ i).order - (κ i).photonSlots
  have hh : ∑ i, (κ i).order = (∑ i, (κ i).photonSlots) + ∑ i, d i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold d
    cases κ i <;> rfl
  have hd : 2 ≤ d t.1 := by
    have hx := t.2
    unfold d
    cases he : κ t.1 <;> first | decide | contradiction
  have hu := hd.trans (Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _))
  have hw := Finset.single_le_sum (f:=fun x : CtVertex κ => 2 * g x)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨t.1,h⟩)
  rw [gradedOrder,level,dite_eq_right h,hh]
  omega

variable {F : Type} (Φ : Lepton.Flavors F) (D : Counterterms F)

def Uniform (b : ℕ) : Prop := ∀ x j, j < b →
    D.d₁ x j = D.d₁ Φ.openLine j ∧ D.d₂ x j = D.d₂ Φ.openLine j ∧ D.dm x j = D.dm Φ.openLine j

/-- With an external fermion pair, levels strictly below b suffice through order
2b+5. For example a total order of nine needs only levels zero and one. -/
theorem sufficient {b : ℕ} (hu : Uniform Φ D b) (hc : IsOnePI C) {g : Grading κ}
    (hb : (0 < nf ∧ gradedOrder κ g < 2*b+6) ∨ gradedOrder κ g < 2*b+2) :
    Shared Φ D g C := by
  intro φ hp f hf
  by_cases he : φ f.1 = Φ.openLine
  · simp [he]
  refine hu _ _ ?_
  have h := slot_bound g f.1 hf
  rcases hb with ⟨hn,hb⟩|hb
  · have := four_ports Φ hc hn hp f.1 he
    omega
  · omega

end
end QED.PowerCounting
end
