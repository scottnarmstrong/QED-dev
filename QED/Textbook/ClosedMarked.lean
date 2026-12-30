/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.ClosedWard
public import QED.TwoLoop.NestedVP

/-!
# Absolute integrability of each marked fermion insertion
-/

@[expose] public section

open MeasureTheory Complex QED.WickModel QED.Graded QED.OrderNine QED.FourLoop
open QED.PowerCounting QED.LeptonFamilies QED.Textbook.Insertion
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop.Relabel QED.TwoLoop.NestedVP
open scoped Classical

namespace QED.Textbook

noncomputable section

private theorem integrable_cast {L L' : ℕ} (h : L' = L)
    (f : Loops L' → ℂ) (hf : Integrable f) :
    Integrable (fun x : Loops L => f (fun j => x (Fin.cast h j))) := by
  subst L'
  simpa using hf

variable {P : Params} {D : Ct} {N m : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction 0 1 κ} {g : Grading κ}

/-- The local density of an ordinary insertion or a kinetic contact on a
proper one-photon graph is absolutely integrable, given the pointwise
marked-density correspondence with its integer-affine routing. -/
theorem closed_markedDensity_integrable (hp : Regulated P) (hD : BlockedBelow D leptonRep (m+1))
    (hc : IsOnePI C) (hg : gradedOrder κ g = 2*m+1)
    (hmark : MarkedDensityCorrespondence (nf := 0) (na := 1) (κ := κ) (F := Fields))
    (μ : Fin 1 → Fin 4) (mark : Mark C) (hkind : ∀ t, mark = .inr t → κ t.1 = .fermionCt) :
    Integrable (markedDensity P (electronFlavors P) D C g 0 0 0 ![] ![] μ 2 mark) := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hshare (f : Fields) (j : ℕ) (hj : 2*(j+1) ≤ gradedOrder κ g) :
      D.d₂ f j = D.d₂ (electronFlavors P).openLine j := by
    change D.d₂ f j = D.d₂ OrderNine.electron j
    simpa only [rep_eq] using (hD f j (by omega)).2.1
  obtain ⟨N', κ', B, h, g', M, c, hB, hM, hclear, hgrade, hvalue⟩ :=
    hmark P (electronFlavors P) D C g 0 0 0 ![] ![] μ 2 mark hc (by decide)
      (by simp) (closed_lineClear hp) hshare hkind
  have hg' : gradedOrder κ' g' < 2*(m+1+1) := by
    cases mark <;> simp only at hgrade <;> omega
  have hblocked := hD.blocked (C := B) (Φ := electronFlavors P) hg'
  let θ : Shift (n B) := fun _ j => c (Fin.cast h j) 0
  let f : Loops (n B) → ℂ :=
    originalDensity P (electronFlavors P) D B g' 0 0 (Fin.snoc 0 0) ![] ![]
      (Fin.snoc μ 2) θ
  have hf : Integrable f := by
    exact (amplitude_turn P _ _ _ ![] ![] (Fin.snoc μ 2) hA.toBlocks hblocked
      (External.of_one hB (by decide)) hclear).imaginary.const_mul _
  have hf' := integrable_cast h f hf
  let a : Loops (n C) := fun j => Fin.cons 0 (Fin.tail (c j))
  have hdet : |LinearMap.det (matrixAct Vec M)| = 1 := by
    rw [det_matrixAct_pi, abs_pow, abs_intCast_det_eq_one hM, one_pow]
  obtain ⟨hp', he'⟩ := measurePreserving_linear_add volume (matrixAct Vec M) hdet a
  have hf'' := (hp'.integrable_comp_emb he').mpr hf'
  let coeff : ℂ := match mark with
    | .inl _ => 1
    | .inr t =>
      ((P.e ^ (2*(level g t.1+1)) * D.d₂ (electronFlavors P).openLine (level g t.1) : ℝ) : ℂ)
  have heq (x : Loops (n C)) :
      (fun j : Fin (n B) => (matrixAct Vec M x + a) (Fin.cast h j)) =
        (fun j => matAct M x (Fin.cast h j) + Fin.cons 0 (Fin.tail (c (Fin.cast h j)))) := by
    funext j
    rfl
  apply (hf''.const_mul coeff).congr (Filter.Eventually.of_forall fun x => ?_)
  change coeff * f (fun j => (matrixAct Vec M x + a) (Fin.cast h j)) =
    markedDensity P (electronFlavors P) D C g 0 0 0 ![] ![] μ 2 mark x
  rw [heq x]
  dsimp only [coeff, f, θ]
  cases mark <;> exact (hvalue x).symm

private theorem nonkinetic_mark_zero
    (t : Wick.FermionVertex κ) (hk : κ t.1 ≠ .fermionCt) (μ : Fin 1 → Fin 4)
    (w : Line C → CVec) :
    markedAmplitude P (electronFlavors P) D C g 0 0 ![] ![] μ w 2 (some (.inr t)) = 0 := by
  unfold markedAmplitude
  refine Finset.sum_eq_zero fun φ _ => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
    Finset.sum_eq_zero fun lor _ => ?_
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_left
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  simp [contactEntry, hk]

private theorem markedAmplitude_integrable (hp : Regulated P)
    (hD : BlockedBelow D leptonRep (m+1)) (hc : IsOnePI C) (hg : gradedOrder κ g = 2*m+1)
    (hmark : MarkedDensityCorrespondence (nf := 0) (na := 1) (κ := κ) (F := Fields))
    (μ : Fin 1 → Fin 4) (mark : Mark C) :
    Integrable (fun x => markedAmplitude P (electronFlavors P) D C g 0 0 ![] ![] μ
      (imaginaryLines 0 0 0 C 0 x) 2 (some mark)) := by
  by_cases hkind : ∀ t, mark = .inr t → κ t.1 = .fermionCt
  · have hi := closed_markedDensity_integrable hp hD hc hg hmark μ mark hkind
    have hne : (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hh := hi.const_mul (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)
    have he (x : Loops (n C)) : imaginaryMomenta C 0 0 0 0 x =
        imaginaryLines 0 0 0 C 0 x := rfl
    simpa only [markedDensity, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, he] using hh
  · push Not at hkind
    obtain ⟨t, ht, hn⟩ := hkind
    subst mark
    simp only [nonkinetic_mark_zero (P := P) (D := D) (g := g) t hn μ]
    change Integrable (0 : Loops (n C) → ℂ)
    exact integrable_zero _ _ _

/-- The sum over all ordinary insertion marks on a cycle is absolutely
integrable, with the sum of regulator flavours inside each marked density. -/
theorem closed_lineInsertions_integrable (hp : Regulated P)
    (hD : BlockedBelow D leptonRep (m+1)) (hc : IsOnePI C) (hg : gradedOrder κ g = 2*m+1)
    (hmark : MarkedDensityCorrespondence (nf := 0) (na := 1) (κ := κ) (F := Fields))
    (μ : Fin 1 → Fin 4) (z : ClosedLoop C) :
    Integrable (fun x => lineInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
      (imaginaryLines 0 0 0 C 0 x) 2 (some z)) := by
  unfold lineInsertions
  exact integrable_finsetSum _ fun f _ => markedAmplitude_integrable hp hD hc hg hmark μ (.inl f)

/-- The sum over all kinetic contact marks on a cycle is absolutely
integrable, with the sum of regulator flavours inside each marked density. -/
theorem closed_contactInsertions_integrable (hp : Regulated P)
    (hD : BlockedBelow D leptonRep (m+1)) (hc : IsOnePI C) (hg : gradedOrder κ g = 2*m+1)
    (hmark : MarkedDensityCorrespondence (nf := 0) (na := 1) (κ := κ) (F := Fields))
    (μ : Fin 1 → Fin 4) (z : ClosedLoop C) :
    Integrable (fun x => contactInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
      (imaginaryLines 0 0 0 C 0 x) 2 (some z)) := by
  unfold contactInsertions
  exact integrable_finsetSum _ fun t _ => markedAmplitude_integrable hp hD hc hg hmark μ (.inr t)

end

end QED.Textbook

end
