/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.ClosedWard
public import QED.Textbook.ClosedGrading
public import QED.Textbook.ClosedRenormalization
public import QED.Textbook.ClosedPartition

/-!
# Summing the closed-cycle insertion identities over the graded orders
-/

@[expose] public section

open QED.WickModel QED.Graded QED.OrderNine QED.FourLoop
open QED.Numerical.Level QED.PowerCounting QED.LeptonFamilies QED.Textbook.Insertion
open scoped Classical

namespace QED.Textbook

noncomputable section

variable {P : Params} {D : Ct}

/-- The ordinary marked two-photon sum at charge order e^(2(m+1)),
with both external momenta zero and both photon indices equal to 2. -/
def closedOrdinary (P : Params) (D : Ct) (m : ℕ) : ℂ :=
  ordinaryPart P (electronFlavors P) D (2*(m+1)) true
    (0 : Fin 0 → Vec) (0 : Fin 0 → Vec) (0 : Fin 1 → Vec) ![] ![] ![2] 2

private theorem weighted_cancel (K : ℕ)
    (V W : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction 0 1 κ → Grading κ → ℂ)
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 1 κ) (g : Grading κ),
      IsOnePI C → gradedOrder κ g = K → V C g + W C g = 0) :
    weightedSum 0 1 K (fun C _ => IsOnePI C) V +
      weightedSum 0 1 K (fun C _ => IsOnePI C) W = 0 := by
  unfold weightedSum
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_eq_zero fun N _ => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun κ _ => Finset.sum_eq_zero fun g hg => ?_
  refine Finset.sum_eq_zero fun C hc => ?_
  rw [h C g (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hg).2, mul_zero]

/-- The weighted line and contact correspondences and cancellation on each
reduced graph give the triangular recurrence for the ordinary marked
vacuum-polarization sums. -/
theorem closed_ordinary_recurrence (hp : Regulated P)
    (hD : ∀ l, BlockedBelow D leptonRep l)
    (ho : OrdinaryInsertion (nf := 0) (na := 1) (F := Fields))
    (ht : ContactInsertion (nf := 0) (na := 1) (F := Fields))
    (hcancel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}
      (C : Contraction 0 1 κ) (g : Grading κ) (m : ℕ),
      IsOnePI C → gradedOrder κ g = 2*m+1 →
        integratedInsertions P (electronFlavors P) D C g 0 0 0 ![] ![] ![2] 2 true false +
          integratedInsertions P (electronFlavors P) D C g 0 0 0 ![] ![] ![2] 2 true true = 0)
    (m : ℕ) :
    closedOrdinary P D m + ∑ j ∈ Finset.range m,
      ((P.e^(2*(j+1)) * D.d₂ (electronFlavors P).openLine j : ℝ) : ℂ) *
        closedOrdinary P D (m-j-1) = 0 := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hU : Unshifted P (electronFlavors P) 0 1 (2*m+1) 0 0 0 :=
    fun _ _ _ _ => closed_lineClear hp
  have h₂ (f : Fields) (j : ℕ) (hj : 2*(j+1) ≤ 2*m+1) :
      D.d₂ f j = D.d₂ (electronFlavors P).openLine j := by
    change D.d₂ f j = D.d₂ OrderNine.electron j
    simpa only [rep_eq] using (hD (m+1) f j (by omega)).2.1
  have hOrd := ho P (electronFlavors P) D leptonRep (2*m+1) true
    0 0 0 ![] ![] ![2] 2 (by decide) hA.toBlocks (hD _) hU (by simp)
  have hContact := ht P (electronFlavors P) D leptonRep (2*m+1) true
    0 0 0 ![] ![] ![2] 2 (by decide) hA.toBlocks (hD _) h₂ hU (by simp)
  have hz := weighted_cancel (2*m+1)
    (fun C g => integratedInsertions P (electronFlavors P) D C g 0 0 0 ![] ![] ![2] 2 true false)
    (fun C g => integratedInsertions P (electronFlavors P) D C g 0 0 0 ![] ![] ![2] 2 true true)
    (fun C g hc hg => hcancel C g m hc hg)
  rw [← hOrd, hContact] at hz
  rw [show (2*m+1)/2 = m by omega] at hz
  have hs : (∑ j ∈ Finset.range m,
        ((P.e^(2*(j+1)) * D.d₂ (electronFlavors P).openLine j : ℝ) : ℂ) *
          fullOrdinaryPart P (electronFlavors P) D (2*m+1+1-2*(j+1)) true
            0 0 0 ![] ![] ![2] 2) =
      ∑ j ∈ Finset.range m,
        ((P.e^(2*(j+1)) * D.d₂ (electronFlavors P).openLine j : ℝ) : ℂ) *
          closedOrdinary P D (m-j-1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt := Finset.mem_range.mp hj
    rw [closed_fullOrdinary_eq, closedOrdinary,
      show 2*m+1+1-2*(j+1) = 2*(m-j-1+1) by omega]
  rw [hs, show 2*m+1+1 = 2*(m+1) by omega] at hz
  exact hz

/-- Given the weighted insertion identities, cancellation of both local
insertions for each reduced graph, and the partition of the two-photon sum,
the vacuum polarization at zero momentum vanishes at every positive order.
This uses only triangular induction over the field and vertex coefficients. -/
theorem closed_vacuum_of_insertions (hp : Regulated P)
    (hD : ∀ l, BlockedBelow D leptonRep l)
    (ho : OrdinaryInsertion (nf := 0) (na := 1) (F := Fields))
    (ht : ContactInsertion (nf := 0) (na := 1) (F := Fields))
    (hb : CountertermBookkeeping (nf := 0) (na := 1) (F := Fields))
    (hcancel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}
      (C : Contraction 0 1 κ) (g : Grading κ) (m : ℕ),
      IsOnePI C → gradedOrder κ g = 2*m+1 →
        integratedInsertions P (electronFlavors P) D C g 0 0 0 ![] ![] ![2] 2 true false +
          integratedInsertions P (electronFlavors P) D C g 0 0 0 ![] ![] ![2] 2 true true = 0)
    (hpart : ∀ m, photonLimit P (electronFlavors P) D (m+1) 0 2 2 =
      (1 / Complex.I) * (closedOrdinary P D m + ∑ j ∈ Finset.range m,
        countertermPart P (electronFlavors P) D (2*(m+1)) j true 0 0 0 ![] ![] ![2] 2))
    (m : ℕ) :
    photonLimit P (electronFlavors P) D (m+1) 0 2 2 = 0 := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hzero : (Fin.snoc (0 : Fin 1 → Vec) (0 : Vec) : Fin 2 → Vec) = 0 := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact Fin.snoc_last _ _
    · exact Fin.snoc_castSucc _ _ i
  have hU (K : ℕ) : Unshifted P (electronFlavors P) 0 2 K 0 0 (Fin.snoc 0 0) := by
    rw [hzero]
    exact fun _ _ _ _ => closed_lineClear hp
  let z₁ (j : ℕ) : ℂ := ((P.e^(2*(j+1)) * D.d₁ (electronFlavors P).openLine j : ℝ) : ℂ)
  let z₂ (j : ℕ) : ℂ := ((P.e^(2*(j+1)) * D.d₂ (electronFlavors P).openLine j : ℝ) : ℂ)
  have hrec : ∀ n ≤ m, closedOrdinary P D n +
      ∑ j ∈ Finset.range n, z₂ j * closedOrdinary P D (n-j-1) = 0 :=
    fun n _ => closed_ordinary_recurrence hp hD ho ht hcancel n
  have hs : (∑ j ∈ Finset.range m,
      countertermPart P (electronFlavors P) D (2*(m+1)) j true 0 0 0 ![] ![] ![2] 2) =
        ∑ j ∈ Finset.range m, z₁ j * closedOrdinary P D (m-j-1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt := Finset.mem_range.mp hj
    have hshare (f : Fields) : D.d₁ f j = D.d₁ (electronFlavors P).openLine j := by
      change D.d₁ f j = D.d₁ OrderNine.electron j
      simpa only [rep_eq] using (hD (j+1) f j (by omega)).1
    have hh := hb P (electronFlavors P) D leptonRep (2*(m-j-1+1)) j true
      0 0 0 ![] ![] ![2] 2 hA.toBlocks (hD _) (hU _) (hU _) hshare
    rw [show 2*(m-j-1+1)+2*(j+1) = 2*(m+1) by omega, closed_fullOrdinary_eq] at hh
    exact hh
  rw [hpart m, hs, closed_graded_zero (z₁ := z₁) hrec, mul_zero]

end

end QED.Textbook

end
