/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertStatement
import Mathlib.Tactic.Abel

/-!
# Change of loop coordinates under insertion
-/

@[expose] public section

open QED.WickModel QED.Graded QED.PowerCounting QED.TwoLoop.Routing
open QED.TwoLoop.Relabel QED.ChainProof.RepsIntBB
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {nf na N N' : ℕ} {κ : Fin N → Wick.VertexKind} {κ' : Fin N' → Wick.VertexKind}
variable {C : Contraction nf na κ} {B : Contraction nf (na + 1) κ'}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec} {L : ℕ}

private theorem intAffine_zsmul {A : (Fin L → Vec) → Vec} (hA : IsIntAffine A) (z : ℤ) :
    IsIntAffine (fun x => z • A x) := by
  obtain ⟨m, b, h⟩ := hA
  refine ⟨fun i => z * m i, z • b, fun x => ?_⟩
  simp only [h, smul_add, Finset.smul_sum, mul_smul]

/-- If two graphs have the same conserved line momenta after extending and restricting
the subdivided line, their frozen loop routings are related by an integer affine
change of coordinates with determinant a unit. -/
theorem routing_insertion : RoutingInsertion (nf := nf) (na := na) (κ := κ) := by
  intro N' L κ' C B po pi q S hC hB hsum hsum' hL hL'
  let cRoute := fun ℓ : Fin L → Vec => lineMomentum₂ C po pi q ℓ
  let bRoute := fun ℓ : Fin L → Vec => lineMomentum₂ B po pi (Fin.snoc q 0) ℓ
  let ext := fun w : Line C → Vec => fun i : Line B => S.sign i • w (S.old i)
  let rest := fun w : Line B → Vec => fun i : Line C => S.sign (S.new i) • w (S.new i)
  have he : ∀ ℓ, IsConserved B po pi (Fin.snoc q 0) (ext (cRoute ℓ)) :=
    fun ℓ => S.extend _ (isConserved_lineMomentum₂ hC hsum ℓ)
  have hr : ∀ ℓ, IsConserved C po pi q (rest (bRoute ℓ)) :=
    fun ℓ => S.restrict _ (isConserved_lineMomentum₂ hB hsum' ℓ)
  have affineE (i : Fin L) : IsIntAffine (fun ℓ => chordValues hL' (ext (cRoute ℓ)) i) := by
    exact intAffine_zsmul (IsIntAffine.lineMomentum₂ C po pi q _) _
  have affineR (i : Fin L) : IsIntAffine (fun ℓ => chordValues hL (rest (bRoute ℓ)) i) := by
    exact intAffine_zsmul (IsIntAffine.lineMomentum₂ B po pi (Fin.snoc q 0) _) _
  choose m c hm using affineE
  choose m' c' hm' using affineR
  let M : Matrix (Fin L) (Fin L) ℤ := m
  let M' : Matrix (Fin L) (Fin L) ℤ := m'
  have hf (ℓ : Fin L → Vec) : ext (cRoute ℓ) = bRoute (matAct M ℓ + c) := by
    funext i
    apply eq_lineMomentum₂_of_isConserved (he ℓ)
    intro j hj
    have h := chordMomentum_chordValues hL' (ext (cRoute ℓ)) hj
    rw [show chordValues hL' (ext (cRoute ℓ)) = matAct M ℓ + c by
      funext k
      exact hm k ℓ] at h
    exact h.symm
  have hg (ℓ : Fin L → Vec) : rest (bRoute ℓ) = cRoute (matAct M' ℓ + c') := by
    funext i
    apply eq_lineMomentum₂_of_isConserved (hr ℓ)
    intro j hj
    have h := chordMomentum_chordValues hL (rest (bRoute ℓ)) hj
    rw [show chordValues hL (rest (bRoute ℓ)) = matAct M' ℓ + c' by
      funext k
      exact hm' k ℓ] at h
    exact h.symm
  have hid (ℓ : Fin L → Vec) : matAct M' (matAct M ℓ + c) + c' = ℓ := by
    have hh := hg (matAct M ℓ + c)
    rw [← hf] at hh
    have heq : rest (ext (cRoute ℓ)) = cRoute ℓ :=
      S.left _ (isConserved_lineMomentum₂ hC hsum ℓ)
    rw [heq] at hh
    have hh' := congrArg (chordValues hL) hh
    simpa only [cRoute, chordValues_lineMomentum₂] using hh'.symm
  have hzero : matAct M' c + c' = 0 := by
    simpa only [show matAct M (0 : Fin L → Vec) = 0 by funext i; simp [matAct],
      zero_add] using hid 0
  have hone : M' * M = 1 := eq_one_of_matAct fun ℓ => by
    have hh := hid ℓ
    rw [matAct_add, matAct_matAct, add_assoc, hzero, add_zero] at hh
    exact hh
  have hdet : IsUnit (Matrix.det M) := by
    apply IsUnit.of_mul_eq_one_right (Matrix.det M')
    rw [← Matrix.det_mul, hone, Matrix.det_one]
  exact ⟨M, c, hdet, fun ℓ i => congrFun (hf ℓ) i⟩

end

end QED.Textbook.Insertion

end
