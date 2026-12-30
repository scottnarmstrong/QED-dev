/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertContactDensity

/-!
# Integrating a kinetic contact insertion
-/

@[expose] public section

open MeasureTheory Complex QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.TwoLoop.Relabel QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} [Fintype F] [DecidableEq F]

private theorem integrable_cast {L L' : ℕ} (h : L' = L)
    (f : Loops L' → ℂ) (hf : Integrable f) :
    Integrable (fun x : Loops L => f (fun j => x (Fin.cast h j))) := by
  subst L'
  simpa using hf

private theorem integral_cast {L L' : ℕ} (h : L' = L) (f : Loops L' → ℂ) :
    (∫ x : Loops L, f (fun j => x (Fin.cast h j))) = ∫ x, f x := by
  subst L'
  rfl

/-- The level of a kinetic vertex fits within the charge order of its graph. -/
theorem contactLevel_bound (g : Grading κ) (v : Fin N) (hv : κ v = .fermionCt) :
    2 * (level g v + 1) ≤ gradedOrder κ g := by
  have hh := QED.GradedProof.two_mul_add_two_le g (⟨v, by simp [hv]⟩ : CtVertex κ)
  rw [show level g v = g ⟨v, by simp [hv]⟩ by simp [level, hv]]
  omega

variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
variable (C : Contraction nf na κ) (g : Grading κ)
variable (po pi : Fin nf → Vec) (q : Fin na → Vec)
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4)

/-- The marked density of a kinetic counterterm on a proper graph is absolutely
integrable, and its imaginary-energy integral gives the transformed ordinary graph
value multiplied by the common field-renormalization coefficient. -/
theorem contactMark_integral (rep : F → F) (t : Wick.FermionVertex κ)
    (ht : κ t.1 = .fermionCt) (hc : IsOnePI C) (he : 0 < nf + na)
    (hB : Blocks Φ rep) (hD : BlockedBelow D rep ((gradedOrder κ g + 1) / 2))
    (hclear : LineClear P Φ po pi q C 0)
    (hshare : ∀ f k, 2 * (k + 1) ≤ gradedOrder κ g → D.d₂ f k = D.d₂ Φ.openLine k) :
    Integrable (markedDensity P Φ D C g po pi q a b μ ν (.inr t)) ∧
      I ^ n C * ∫ x, markedDensity P Φ D C g po pi q a b μ ν (.inr t) x =
        ((P.e ^ (2 * (level g t.1 + 1)) * D.d₂ Φ.openLine (level g t.1) : ℝ) : ℂ) *
          limitValue P Φ D (contactGraph t.1 ht C) (contactGrade t.1 g)
            po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) := by
  let B := contactGraph t.1 ht C
  let G := contactGrade t.1 g
  let h : n B = n C := contactLoopCount t.1 ht C
  let f := originalDensity P Φ D B G po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) 0
  let d : ℂ := ((P.e ^ (2 * (level g t.1 + 1)) * D.d₂ Φ.openLine (level g t.1) : ℝ) : ℂ)
  have hclearB := contactClear t.1 ht C P Φ po pi q hclear
  have hcB := contactOnePI t.1 ht C hc
  have hExt := External.of_one hcB (by omega)
  have hgrade := contactGrade_order t.1 ht g
  have hblocked : Blocked Φ D G rep B := hD.blocked (by
    change gradedOrder (contactKinds κ t.1) (contactGrade t.1 g) < _
    omega)
  have hf : Integrable f :=
    (amplitude_turn P po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) hB hblocked hExt
      hclearB).imaginary.const_mul _
  have hfun : markedDensity P Φ D C g po pi q a b μ ν (.inr t) =
      fun x => d * f (fun j => x (Fin.cast h j)) := by
    funext x
    exact contactDensity_eq P Φ D C g po pi q a b μ ν t hclear hshare ht x
  rw [hfun]
  refine ⟨(integrable_cast h f hf).const_mul d, ?_⟩
  rw [integral_const_mul, integral_cast h]
  rw [limitValue_imaginary P po pi (Fin.snoc q 0) a b (Fin.snoc μ ν) hB hblocked hExt hclearB]
  unfold f originalDensity imaginaryValue
  rw [integral_const_mul]
  have hn : n B = n C := h
  rw [← hn]
  have hl (x : Loops (n B)) : imaginaryMomenta B po pi (Fin.snoc q 0) 0 x =
      imaginaryLines po pi (Fin.snoc q 0) B 0 x := rfl
  simp_rw [hl]
  dsimp only [d]
  ring

omit [DecidableEq F] in
private theorem nonkinetic_zero (t : Wick.FermionVertex κ) (ht : κ t.1 ≠ .fermionCt)
    (x : Loops (n C)) :
    markedDensity P Φ D C g po pi q a b μ ν (.inr t) x = 0 := by
  unfold markedDensity
  apply mul_eq_zero_of_right
  unfold markedAmplitude
  refine Finset.sum_eq_zero fun φ _ => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
    Finset.sum_eq_zero fun lor _ => ?_
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_left
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  simp [contactEntry, ht]

omit [DecidableEq F] in
private theorem contactIntegrand (closed : Bool) (x : Loops (n C)) :
    (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
      (if closed then ∑ z : ClosedLoop C,
          contactInsertions P Φ D C g pi q a b μ (imaginaryMomenta C po pi q 0 x) ν (some z)
        else contactInsertions P Φ D C g pi q a b μ (imaginaryMomenta C po pi q 0 x) ν none) =
      ∑ t : Wick.FermionVertex κ,
        if (tag C (.inr t)).isSome = closed then
          markedDensity P Φ D C g po pi q a b μ ν (.inr t) x else 0 := by
  cases closed
  · simp only [Bool.false_eq_true, ite_false, contactInsertions, Finset.sum_filter,
      Finset.mul_sum, markedDensity, onPath, Option.isSome_eq_false_iff]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : tag C (.inr t) = none <;> simp [h]
  · simp only [ite_true, contactInsertions, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases h : tag C (.inr t) with
    | none => simp [onPath, h]
    | some z => simp [onPath, h, markedDensity]

/-- The integrated contribution at one specified vertex, with the zero-transfer
photon attached there and the kinetic coefficient factored out. It vanishes
unless the vertex is kinetic and belongs to the specified class of fermion paths. -/
def contactVertexValue (v : Fin N) (closed : Bool) : ℂ :=
  if ht : κ v = .fermionCt then
    if (tag C (.inr ⟨v, by simp [ht]⟩)).isSome = closed then
      ((P.e ^ (2 * (level g v + 1)) * D.d₂ Φ.openLine (level g v) : ℝ) : ℂ) *
        limitValue P Φ D (contactGraph v ht C) (contactGrade v g)
          po pi (Fin.snoc q 0) a b (Fin.snoc μ ν)
    else 0
  else 0

/-- The integrated sum of all kinetic insertions is the sum of these graph values
over the labels of the original vertices. -/
theorem integratedContacts_vertices (rep : F → F) (closed : Bool)
    (hc : IsOnePI C) (he : 0 < nf + na) (hB : Blocks Φ rep)
    (hD : BlockedBelow D rep ((gradedOrder κ g + 1) / 2))
    (hclear : LineClear P Φ po pi q C 0)
    (hshare : ∀ f k, 2 * (k + 1) ≤ gradedOrder κ g → D.d₂ f k = D.d₂ Φ.openLine k) :
    integratedInsertions P Φ D C g po pi q a b μ ν closed true =
      ∑ v, contactVertexValue P Φ D C g po pi q a b μ ν v closed := by
  unfold integratedInsertions
  simp only [ite_true]
  simp_rw [contactIntegrand P Φ D C g po pi q a b μ ν closed]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum, ← Fintype.sum_subtype_add_sum_subtype (fun v => κ v ≠ .photonCt)]
    have hz : (∑ v : {v // ¬ κ v ≠ .photonCt},
        contactVertexValue P Φ D C g po pi q a b μ ν v.1 closed) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      have hv := not_not.mp v.2
      simp [contactVertexValue, hv]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : κ t.1 = .fermionCt
    · rw [contactVertexValue, dite_eq_left ht]
      by_cases hz : (tag C (.inr t)).isSome = closed
      · simp only [hz, ite_true]
        exact (contactMark_integral P Φ D C g po pi q a b μ ν rep t ht hc he hB hD
          hclear hshare).2
      · simp [hz]
    · simp only [contactVertexValue, dite_eq_right ht, nonkinetic_zero P Φ D C g po pi q a b μ
        ν t ht, ite_self, integral_zero, mul_zero]
  · intro t _
    by_cases ht : κ t.1 = .fermionCt
    · by_cases hz : (tag C (.inr t)).isSome = closed
      · simp only [hz, ite_true]
        exact (contactMark_integral P Φ D C g po pi q a b μ ν rep t ht hc he hB hD
          hclear hshare).1
      · simp [hz]
    · simp only [nonkinetic_zero P Φ D C g po pi q a b μ ν t ht, ite_self]
      exact integrable_zero _ _ _

end

end QED.Textbook.Insertion

end
