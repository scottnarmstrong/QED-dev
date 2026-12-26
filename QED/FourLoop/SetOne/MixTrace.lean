/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixLocal
public import QED.GradedProof.VP2ClassG
public import QED.GradedProof.VP2ClassF
public import QED.GradedProof.VP2VAmp

/-!
# Closed spin sums in the three possible lengths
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

noncomputable def loopSum {n : ℕ} (C : Fin n → ℂ) (V S : Fin n → Matrix Id Id ℂ) (y : ℂ) :=
  ∑ α : Fin n → Id, ∑ β : Fin n → Id,
    ((∏ i, C i * V i (α i) (β i)) * 1) *
      (∏ i, (1/I)*S i (β i) (α (@Fin.ofNat n ⟨i.pos.ne'⟩ (i.val+1)))) * y

theorem sum_pi_one {Z : Type} [Fintype Z] (F : (Fin 1 → Z) → ℂ) :
    ∑ f, F f = ∑ f, F (fun _ => f) := by
  exact (Equiv.funUnique (Fin 1) Z).symm.sum_comp F |>.symm

theorem sum_pi_null {Z : Type} [Fintype Z] (F : (Fin 0 → Z) → ℂ) :
    ∑ f, F f = F Fin.elim0 := by
  simpa only [Fintype.sum_unique] using
    congrArg F (Subsingleton.elim (default : Fin 0 → Z) Fin.elim0)

theorem loop2 (C : Fin 2 → ℂ) (V S : Fin 2 → Matrix Id Id ℂ) (y : ℂ) :
    loopSum C V S y =
    (C 0 * C 1) * (1/I)^2 * Matrix.trace (V 0 * S 0 * V 1 * S 1) * y := by
  rw [loopSum,← sum_spinor_loop2 (x₁ := (0 : Fin 2)) (x₂ := (1 : Fin 2))
    (by decide) (by decide),Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  ring!

theorem loop3 (C : Fin 3 → ℂ) (V S : Fin 3 → Matrix Id Id ℂ) (y : ℂ) :
    loopSum C V S y =
    (C 0 * C 1 * C 2) * (1/I)^3 * Matrix.trace (V 0 * S 0 * V 1 * S 1 * V 2 * S 2) * y := by
  rw [loopSum,← sum_spinor_loop3 (x₁ := (0 : Fin 3)) (x₂ := (1 : Fin 3)) (x₃ := (2 : Fin 3))
    (by decide) (by decide) (by decide) (by decide),Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  ring!

theorem loop4 (C : Fin 4 → ℂ) (V S : Fin 4 → Matrix Id Id ℂ) (y : ℂ) :
    loopSum C V S y =
    (C 0 * C 1 * C 2 * C 3) * (1/I)^4 * Matrix.trace (V 0 * S 0 * V 1 * S 1 * V 2 * S 2 * V 3 * S 3) * y := by
  rw [loopSum,← sum_spinor_loop4 (x₁ := (0 : Fin 4)) (x₂ := (1 : Fin 4)) (x₃ := (2 : Fin 4)) (x₄ := (3 : Fin 4))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  ring!

end QED.ChainPilot.Mixed
end
