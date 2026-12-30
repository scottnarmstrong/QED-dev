/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertDeletion
public import QED.Textbook.InsertGrading
public import QED.Textbook.InsertRelabel
public import QED.Textbook.EnergyAmplitude

/-!
# Integrating an ordinary photon insertion
-/

@[expose] public section

open MeasureTheory Complex QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.TwoLoop.Relabel QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB
open QED.TwoLoop.JointIntegralInvariance
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} [Fintype F] [DecidableEq F]

/-- Inserting an ordinary vertex on a fermion propagator gives the density of the
appended labelled graph, after an integer unimodular change of loop momenta and
transport of the imaginary-energy contour. -/
def OrdinaryDensityCorrespondence : Prop :=
  ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (C : Contraction nf na κ) (g : Grading κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4) (f : FermionLine C),
    IsOnePI C → 0 < nf + na →
    (∑ i, po i) = (∑ i, pi i) + ∑ j, q j →
    LineClear P Φ po pi q C 0 →
    ∃ (h : n (appendInsertion C f) = n C)
      (M : Matrix (Fin (n C)) (Fin (n C)) ℤ) (c : Fin (n C) → Vec),
      IsUnit M.det ∧
      LineClear P Φ po pi (Fin.snoc q 0) (appendInsertion C f)
        (fun _ j => c (Fin.cast h j) 0) ∧
      ∀ x : Loops (n C),
        markedDensity P Φ D C g po pi q a b μ ν (.inl f) x =
          originalDensity P Φ D (appendInsertion C f) (appendGrading g)
            po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
            (fun _ j => c (Fin.cast h j) 0)
            (fun j => matAct M x (Fin.cast h j) +
              Fin.cons 0 (Fin.tail (c (Fin.cast h j))))

private theorem affine_integral {L L' : ℕ} (h : L' = L)
    (M : Matrix (Fin L) (Fin L) ℤ) (hm : IsUnit M.det) (c : Loops L)
    (f : Loops L' → ℂ) (hf : Integrable f) :
    Integrable (fun x : Loops L => f (fun j => matAct M x (Fin.cast h j) + c (Fin.cast h j))) ∧
      (∫ x : Loops L, f (fun j => matAct M x (Fin.cast h j) + c (Fin.cast h j))) =
        ∫ x, f x := by
  subst L'
  let A := matrixAct (Fin 4 → ℝ) M
  have hd : |LinearMap.det A| = 1 := by
    rw [det_matrixAct_pi, abs_pow, abs_intCast_det_eq_one hm, one_pow]
  have hn : LinearMap.det A ≠ 0 := by
    intro he
    rw [he, abs_zero] at hd
    exact zero_ne_one hd
  let e := (A.equivOfDetNeZero hn).toContinuousLinearEquiv
  have he : (e : Loops L → Loops L) = A := rfl
  have hp : MeasurePreserving e volume volume := by
    refine ⟨e.continuous.measurable, ?_⟩
    rw [he, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, abs_inv, hd, inv_one,
      ENNReal.ofReal_one, one_smul]
  have hfc : Integrable (fun x => f (x + c)) :=
    (measurePreserving_add_right volume c).integrable_comp_of_integrable hf
  have hfun : (fun x : Loops L => f (fun j =>
      matAct M x (Fin.cast rfl j) + c (Fin.cast rfl j))) = (fun x => f (e x + c)) := rfl
  rw [hfun]
  refine ⟨hp.integrable_comp_of_integrable hfc, ?_⟩
  rw [show (∫ x, f (e x + c)) = ∫ x, f (x + c) from
    hp.integral_comp e.toHomeomorph.measurableEmbedding (fun x => f (x + c)),
    integral_add_right_eq_self]

variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
variable (C : Contraction nf na κ) (g : Grading κ)
variable (po pi : Fin nf → Vec) (q : Fin na → Vec)
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4)

/-- A marked ordinary insertion is integrable, and its integral with the Wick
Jacobian is the value of the proper graph formed by appending the new vertex. -/
theorem ordinaryMark_integral
    (hden : OrdinaryDensityCorrespondence (F := F) (nf := nf) (na := na))
    (rep : F → F) (f : FermionLine C)
    (hc : IsOnePI C) (he : 0 < nf + na)
    (hm : (∑ i, po i) = (∑ i, pi i) + ∑ j, q j)
    (hB : Blocks Φ rep) (hD : BlockedBelow D rep ((gradedOrder κ g + 1) / 2))
    (hclear : LineClear P Φ po pi q C 0) :
    Integrable (markedDensity P Φ D C g po pi q a b μ ν (.inl f)) ∧
      I ^ n C * ∫ x, markedDensity P Φ D C g po pi q a b μ ν (.inl f) x =
        limitValue P Φ D (appendInsertion C f) (appendGrading g)
          po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) := by
  obtain ⟨h, M, c, hM, hclearB, hd⟩ := hden P Φ D C g po pi q a b μ ν f hc he hm hclear
  let B := appendInsertion C f
  let G := appendGrading g
  let θ : Shift (n B) := fun _ j => c (Fin.cast h j) 0
  let A := originalDensity P Φ D B G po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) θ
  have hcB := appendInsertion_onePI f hc
  have hExt := External.of_one hcB (by omega)
  have hblocked : Blocked Φ D G rep B := hD.blocked (by
    change gradedOrder (appendGauge κ) (appendGrading g) < _
    rw [gradedOrder_append]
    omega)
  have hA : Integrable A :=
    (amplitude_turn P po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) hB hblocked hExt
      hclearB).imaginary.const_mul _
  have ha := affine_integral h M hM (fun j => Fin.cons 0 (Fin.tail (c j))) A hA
  have hfun : markedDensity P Φ D C g po pi q a b μ ν (.inl f) =
    fun x => A (fun j => matAct M x (Fin.cast h j) +
      Fin.cons 0 (Fin.tail (c (Fin.cast h j)))) := funext hd
  rw [hfun]
  refine ⟨ha.1, ?_⟩
  rw [ha.2, limitValue_imaginary P po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
    hB hblocked hExt hclearB]
  unfold A originalDensity imaginaryValue
  rw [integral_const_mul]
  have hp : I ^ n C = I ^ n B := congrArg (fun k : ℕ => I ^ k) h.symm
  rw [hp, ← mul_assoc]
  rfl

omit [DecidableEq F] in
private theorem ordinaryIntegrand (closed : Bool) (x : Loops (n C)) :
    (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
      (if closed then ∑ z : ClosedLoop C,
          lineInsertions P Φ D C g pi q a b μ (imaginaryMomenta C po pi q 0 x) ν (some z)
        else lineInsertions P Φ D C g pi q a b μ (imaginaryMomenta C po pi q 0 x) ν none) =
      ∑ f : FermionLine C,
        if (tag C (.inr f.1)).isSome = closed then
          markedDensity P Φ D C g po pi q a b μ ν (.inl f) x else 0 := by
  cases closed
  · simp only [Bool.false_eq_true, ite_false, lineInsertions, Finset.mul_sum,
      markedDensity]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    cases hz : tag C (.inr f.1) <;> simp [onPath, hz]
  · simp only [ite_true, lineInsertions, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    cases hz : tag C (.inr f.1) with
    | none => simp [onPath, hz]
    | some z => simp [onPath, hz, markedDensity]

/-- The sum of integrated ordinary insertions equals the sum of the appended
ordinary graph values over marked internal fermion lines of the chosen class. -/
theorem integratedOrdinary_lines
    (hden : OrdinaryDensityCorrespondence (F := F) (nf := nf) (na := na))
    (rep : F → F) (closed : Bool) (hc : IsOnePI C) (he : 0 < nf + na)
    (hm : (∑ i, po i) = (∑ i, pi i) + ∑ j, q j)
    (hB : Blocks Φ rep) (hD : BlockedBelow D rep ((gradedOrder κ g + 1) / 2))
    (hclear : LineClear P Φ po pi q C 0) :
    integratedInsertions P Φ D C g po pi q a b μ ν closed false =
      ∑ f : FermionLine C,
        if (tag C (.inr f.1)).isSome = closed then
          limitValue P Φ D (appendInsertion C f) (appendGrading g)
            po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) else 0 := by
  unfold integratedInsertions
  simp only [Bool.false_eq_true, ite_false]
  simp_rw [ordinaryIntegrand P Φ D C g po pi q a b μ ν closed]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hz : (tag C (.inr f.1)).isSome = closed
    · simp only [hz, ite_true]
      exact (ordinaryMark_integral P Φ D C g po pi q a b μ ν hden rep f hc he hm hB hD
        hclear).2
    · simp [hz]
  · intro f _
    by_cases hz : (tag C (.inr f.1)).isSome = closed
    · simp only [hz, ite_true]
      exact (ordinaryMark_integral P Φ D C g po pi q a b μ ν hden rep f hc he hm hB hD
        hclear).1
    · simp [hz]

end

end QED.Textbook.Insertion

end
