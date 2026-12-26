/-
Adapted from QED-dev by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCLimCtKind
public import QED.GradedProof.VP2WeightsRelabel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erasing local charge marks preserves the graph and its sign
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
namespace QED.OrderNine.VertexReduction
noncomputable section

variable {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} {C : Contraction nf na κ} {g : Grading κ}

theorem sign (C : Contraction nf na κ) : fermionSign (toGK C) = fermionSign C := by
  simp only [fermionSign,toGK,Equiv.Perm.sign_permCongr]
  rw [Fintype.card_congr (fvGK (κ := κ))]

theorem joined (C : Contraction nf na κ) (S : Set (Line C)) :
    Joined (toGK C) (lineGK C '' S) = Joined C S := by
  funext u v
  apply propext
  unfold WickModel.Joined
  rw [← (lineGK C).exists_congr_right]
  simp only [lineGK_ends,Set.mem_image_equiv,Equiv.symm_apply_apply]

theorem connected (C : Contraction nf na κ) :
    VerticesConnected (toGK C) ↔ VerticesConnected C := by
  have h := joined C ∅
  rw [Set.image_empty] at h
  rw [VerticesConnected,h]
  rfl

theorem loops (h : VerticesConnected C) : loopCount (toGK C) = loopCount C := by
  rcases Nat.eq_zero_or_pos N with hn|hn
  · subst hn
    rw [loopCount_eq_zero_of_fin_zero,loopCount_eq_zero_of_fin_zero]
  · have h₁ := TwoLoop.LoopBoundTwo.loopCount_add_eq h hn
    have h₂ := TwoLoop.LoopBoundTwo.loopCount_add_eq ((connected C).mpr h) hn
    have h₃ := Nat.card_congr (lineGK C)
    omega

theorem irreducible (C : Contraction nf na κ) : IsOnePI (toGK C) ↔ IsOnePI C := by
  have hB : ∀ f, IsBridge (lineGK C f) ↔ IsBridge f := by
    intro f
    have hh := joined C {f}
    rw [Set.image_singleton] at hh
    rw [IsBridge,hh,lineGK_ends]
    rfl
  have hp (x : Fin na ⊕ Wick.PhotonSlot κ) (j : Fin na) : extPGK x ≠ .inl j ↔ x ≠ .inl j := by
    cases x <;> simp
  have hA : ExternalsAttached (toGK C) ↔ ExternalsAttached C := by
    simp only [ExternalsAttached,toGK_fst_inl,toGK_snd_inl,Ne,extFGK_eq_inl_iff]
    exact and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => hp _ _)
  rw [IsOnePI,IsOnePI,hA,connected]
  apply and_congr_right'
  apply and_congr_right'
  rw [← (lineGK C).forall_congr_right]
  simp only [hB]

end
end QED.OrderNine.VertexReduction
end
