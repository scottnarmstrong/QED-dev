/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkArrange
public import QED.FourLoop.SetFour.LoopJointTensor

/-!
# Group IV(b): the loop with a mass insertion as a sum over the places

* `massAt m P`: the loop with the sites `m`, the lines `P` and one mass insertion on each line in
  turn. It does not depend on the site where the numbering begins, and it changes the sign if the
  loop is read backward;
* `massBase`: the six places of the external photon and the derivative on the loop with three
  photons, with the external photon first;
* `massVal`: the integral of a place over the momentum of the loop;
* `integral_massRing`: **the integral of `massRing`** as a sum over these places.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.FormalTrace QED.TotalProof.Lbl Matrix
open QED.FourLoop.LoopB.Labels hiding Place momAt

namespace QED.FourLoop.LoopB.Link

open QED.FourLoop.Ring

/-! ### The loop with a mass insertion, numbered from another site or read backward -/

/-- The loop with five sites `m`, the lines `P` and one mass insertion on each line in turn. -/
noncomputable def massAt (m : Fin 5 → Fin 4) (P : Fin 5 → E4) : ℂ :=
  massFive (fun j => gammaE (m j)) P

theorem integrable_massAt (m : Fin 5 → Fin 4) (q : Fin 5 → E4) :
    Integrable fun L : E4 => massAt m fun j => L + q j := by
  obtain ⟨K, _, hK⟩ := near_mass
  exact (⟨measurable_massFive, hK⟩ :
    LoopBounds K fun m => massFive fun i => gammaE (m i)).integrable m q

private theorem massAt_rotate (m : Fin 5 → Fin 4) (P : Fin 5 → E4) :
    massAt (fun i => m (i + 1)) (fun i => P (i + 1)) = massAt m P := by
  have h (N S : Fin 5 → Mat) : five (fun j => N (j + 1)) (fun j => S (j + 1)) = five N S := by
    rw [five_eq, five_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rfl
  rw [massAt, massFive, massAt, massFive]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 5))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h (fun j => gammaE (m j))]
  congr 1
  funext i
  simp only [Function.update_apply, Equiv.coe_addRight, add_left_inj]
  rfl

private theorem massAt_turnBy (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (r : Fin 5) :
    massAt (fun i => m (i + r)) (fun i => P (i + r)) = massAt m P := by
  induction r using Fin.induction with
  | zero => simp only [Fin.isValue, add_zero]
  | succ r ih =>
    have e (i : Fin 5) : i + r.succ = i + 1 + r.castSucc := by
      rw [← Fin.coeSucc_eq_succ]
      abel
    simp only [e]
    rw [massAt_rotate (fun i => m (i + r.castSucc)) (fun i => P (i + r.castSucc)), ih]

private theorem massAt_turn (m : Fin 5 → Fin 4) (P : Fin 5 → E4) :
    massAt (fun j => m (-j)) (fun j => -P (4 - j)) = -massAt m P := by
  rw [massAt, massFive, massAt, massFive, ← Finset.sum_neg_distrib,
    ← Equiv.sum_comp (Equiv.subLeft (4 : Fin 5))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← five_turn]
  congr 1
  funext i
  have h : i = 4 - j ↔ 4 - i = j := by
    rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add, eq_comm, add_comm]
  by_cases hi : 4 - i = j
  · have hi' := h.2 hi
    subst hi'
    simp [turnM_mul, turnM_propE]
  · simp [h, hi, props, turnM_propE]

/-- The integral of a loop with a mass insertion. -/
noncomputable def massInt (m : Fin 5 → Fin 4) (q : Fin 5 → E4) : ℂ :=
  ∫ L : E4, massAt m fun j => L + q j

private theorem massInt_step (m : Fin 5 → Fin 4) {q q' : Fin 5 → E4}
    (h : ∀ j, q (j + 1) - q j = q' (j + 1) - q' j) : massInt m q = massInt m q' := by
  have h1 (j : Fin 5) (hj : q j = q' j + (q 0 - q' 0)) :
      q (j + 1) = q' (j + 1) + (q 0 - q' 0) := by
    rw [← sub_add_cancel (q (j + 1)) (q j), h, hj]
    abel
  have h0 : q 0 = q' 0 + (q 0 - q' 0) := by abel
  have h2 (j : Fin 5) : q j = q' j + (q 0 - q' 0) := by
    fin_cases j
    · exact h0
    · exact h1 0 h0
    · exact h1 1 (h1 0 h0)
    · exact h1 2 (h1 1 (h1 0 h0))
    · exact h1 3 (h1 2 (h1 1 (h1 0 h0)))
  rw [massInt, massInt,
    ← integral_add_right_eq_self (fun L => massAt m fun j => L + q' j) (q 0 - q' 0)]
  refine integral_congr_ae (.of_forall fun L => ?_)
  simp only
  congr 1
  funext j
  rw [h2 j]
  abel

private theorem massInt_turn (m : Fin 5 → Fin 4) (q : Fin 5 → E4) :
    massInt (fun j => m (-j)) (fun j => -q (4 - j)) = -massInt m q := by
  rw [massInt, massInt, ← integral_neg_eq_self, ← integral_neg]
  refine integral_congr_ae (.of_forall fun L => ?_)
  have h : (fun j => -L + -q (4 - j)) = fun j => -(L + q (4 - j)) := by
    funext j
    rw [neg_add]
  simp only [h]
  exact massAt_turn m fun j => L + q j

/-! ### The tables -/

/-- The order and the line of a place read forward. -/
private def massFwd (p : MassPlace) : Fin 6 × Fin 4 :=
  ((p.toPlace.fwd 0).1, (p.toPlace.fwd 0).2.1)

/-- The order and the line of a place read backward. -/
private def massBwd (p : MassPlace) : Fin 6 × Fin 4 :=
  ((p.toPlace.bwd 0).1, (p.toPlace.bwd 0).2.1)

/-- The places of the two letters, without the place of the insertion. -/
def massBase : Finset MassPlace := massPlain.filter fun p => p.ins = 0

private theorem mass_table : (∀ p ∈ massBase, p.toPlace ∈ plain) ∧
    (Finset.univ.filter fun x : Fin 6 × Fin 4 => ∃ r, source x.1 r = 2 ∧ x.2.val ≤ r.val) =
      massBase.image massFwd ∪ massBase.image massBwd := by
  decide +kernel

private theorem mass_inj : ∀ p ∈ massBase, ∀ q ∈ massBase, (massFwd p = massFwd q → p = q) ∧
    (massBwd p = massBwd q → p = q) ∧ massFwd p ≠ massBwd q := by
  decide +kernel

section Route

variable (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)

private theorem wordSite_eq (i : Fin 6) (t : Fin 4) :
    wordSite i t a u ρ = fun j => labIdx a u ρ (labWord i t j) := by
  funext j
  induction j using Fin.succAboveCases t.succ with
  | x => simp [wordSite, labWord, labAt, labIdx]
  | p j =>
    simp only [wordSite, labWord, labAt, Fin.insertNth_apply_succAbove]
    induction j using Fin.cases with
    | zero => rfl
    | succ r =>
      simp only [labBase, Fin.cons_succ]
      generalize source i r = r
      fin_cases r <;> rfl

private theorem wordMom_eq (i : Fin 6) (t : Fin 4) :
    wordMom i t k₁ k₃ = labMom k₁ k₃ (labWord i t) := by
  have hlt : ∀ (t : Fin 4) (j : Fin 5) (s : Fin 4),
      j < t.succ.succAbove s ↔ t.predAbove j < s := by decide
  have hx : labOut k₁ k₃ 4 = 0 := rfl
  have hr (r : Fin 3) (h : 3 ≤ 5) : labOut k₁ k₃ (r.castLE h) = outMom k₁ k₃ r := by
    fin_cases r <;> rfl
  funext j
  rw [wordMom, baseMom, labMom, Fin.sum_univ_succAbove _ t.succ]
  simp only [labWord, labAt, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hx, ite_self,
    zero_add, hlt]
  rw [Fin.sum_univ_succ (n := 3), ite_eq_right (Fin.not_lt_zero _), zero_add]
  simp only [labBase, Fin.cons_succ, hr, Fin.lt_def, Fin.val_succ, Nat.lt_succ_iff]

/-- The integral of the loop with a mass insertion, with the momenta `ringMom`. -/
noncomputable def massVal (p : Place) : ℂ :=
  ∫ L : E4, massAt (fun j => labIdx a u ρ (turnSite 0 (p.site j)))
    fun j => ringMom k₁ k₃ 0 (L, 0) (p.lineOf j)

private theorem ringMom_line (p : Place) (L : E4) :
    (fun j => ringMom k₁ k₃ 0 (L, 0) (p.lineOf j)) =
      fun j => L + ringMom k₁ k₃ 0 0 (p.lineOf j) := by
  funext j
  generalize p.lineOf j = i
  fin_cases i <;> simp [ringMom, add_assoc]

theorem integrable_massVal (p : Place) : Integrable fun L : E4 =>
    massAt (fun j => labIdx a u ρ (turnSite 0 (p.site j)))
      fun j => ringMom k₁ k₃ 0 (L, 0) (p.lineOf j) := by
  simp only [ringMom_line]
  exact integrable_massAt _ _

private theorem massVal_eq (p : Place) : massVal k₁ k₃ a u ρ p =
    massInt (fun j => labIdx a u ρ (turnSite 0 (p.site j)))
      fun j => ringMom k₁ k₃ 0 0 (p.lineOf j) := by
  simp only [massVal, ringMom_line]
  rfl

private theorem word_step (i : Fin 6) (t : Fin 4) (r j : Fin 5) :
    wordMom i t k₁ k₃ (j + 1 + r) - wordMom i t k₁ k₃ (j + r) =
      labOut k₁ k₃ (labWord i t (j + 1 + r)) := by
  rw [wordMom_eq, add_right_comm, labMom_step _ _ _ (sum_labWord _ _)]

private theorem mass_fwd (p : Place) (hp : p ∈ plain) :
    massInt (wordSite (p.fwd 0).1 (p.fwd 0).2.1 a u ρ)
      (wordMom (p.fwd 0).1 (p.fwd 0).2.1 k₁ k₃) = massVal k₁ k₃ a u ρ p := by
  have h : massInt (wordSite (p.fwd 0).1 (p.fwd 0).2.1 a u ρ)
      (wordMom (p.fwd 0).1 (p.fwd 0).2.1 k₁ k₃) =
        massInt (fun j => wordSite (p.fwd 0).1 (p.fwd 0).2.1 a u ρ (j + -p.find 3))
          (fun j => wordMom (p.fwd 0).1 (p.fwd 0).2.1 k₁ k₃ (j + -p.find 3)) :=
    integral_congr_ae (.of_forall fun L => (massAt_turnBy _ (fun j => L + _) _).symm)
  rw [h, massVal_eq]
  simp only [wordSite_eq, fwd_site 0 p hp]
  refine massInt_step _ fun j => ?_
  rw [word_step, fwd_site 0 p hp, ringMom_step k₁ k₃ 0 0 hp]

private theorem mass_bwd (p : Place) (hp : p ∈ plain) :
    massInt (wordSite (p.bwd 0).1 (p.bwd 0).2.1 a u ρ)
      (wordMom (p.bwd 0).1 (p.bwd 0).2.1 k₁ k₃) = -massVal k₁ k₃ a ρ u p := by
  have h : massInt (wordSite (p.bwd 0).1 (p.bwd 0).2.1 a u ρ)
      (wordMom (p.bwd 0).1 (p.bwd 0).2.1 k₁ k₃) =
        massInt (fun j => wordSite (p.bwd 0).1 (p.bwd 0).2.1 a u ρ (j + p.find 4))
          (fun j => wordMom (p.bwd 0).1 (p.bwd 0).2.1 k₁ k₃ (j + p.find 4)) :=
    integral_congr_ae (.of_forall fun L => (massAt_turnBy _ (fun j => L + _) _).symm)
  have h1 (z : Fin 5) : labIdx a u ρ (swapSite z) = labIdx a ρ u z := by fin_cases z <;> rfl
  have h2 (z : Fin 5) : labOut k₁ k₃ (swapSite z) = labOut k₁ k₃ z := by fin_cases z <;> rfl
  rw [h, massVal_eq, ← massInt_turn]
  simp only [wordSite_eq, bwd_site 0 p hp, h1]
  refine massInt_step _ fun j => ?_
  have h3 : 4 - (j + 1) + 1 = 4 - j := by abel
  have h4 : 4 - j = -(j + 1) := by
    revert j
    decide
  have h5 := ringMom_step k₁ k₃ 0 0 hp (4 - (j + 1))
  rw [h3] at h5
  rw [word_step, bwd_site 0 p hp, h2, neg_sub_neg, h5, h4]

private theorem mass_fwd_pair {p : Place} (hp : p ∈ plain) {x : Fin 6 × Fin 4}
    (hx : x = ((p.fwd 0).1, (p.fwd 0).2.1)) : massInt (wordSite x.1 x.2 a u ρ)
      (wordMom x.1 x.2 k₁ k₃) = massVal k₁ k₃ a u ρ p := by
  subst hx
  exact mass_fwd k₁ k₃ a u ρ p hp

private theorem mass_bwd_pair {p : Place} (hp : p ∈ plain) {x : Fin 6 × Fin 4}
    (hx : x = ((p.bwd 0).1, (p.bwd 0).2.1)) : massInt (wordSite x.1 x.2 a u ρ)
      (wordMom x.1 x.2 k₁ k₃) = -massVal k₁ k₃ a ρ u p := by
  subst hx
  exact mass_bwd k₁ k₃ a u ρ p hp

private theorem integral_massRing_order : ∫ L : E4, massRing k₁ k₃ L a u ρ =
    ∑ x : Fin 6 × Fin 4 with ∃ r, source x.1 r = 2 ∧ x.2.val ≤ r.val,
      massInt (wordSite x.1 x.2 a u ρ) (wordMom x.1 x.2 k₁ k₃) := by
  have h (L : E4) : massRing k₁ k₃ L a u ρ = ∑ x : Fin 6 × Fin 4, wordCoeff x.1 x.2 *
      massAt (wordSite x.1 x.2 a u ρ) fun j => L + wordMom x.1 x.2 k₁ k₃ j := by
    rw [massRing_eq, Fintype.sum_prod_type]
    rfl
  simp only [h]
  rw [integral_finsetSum _ fun x _ => (integrable_massAt _ _).const_mul _, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, wordCoeff, ite_mul, one_mul, zero_mul]
  rfl

/-- **The integral of the loop with a mass insertion** as a sum over the places. -/
theorem integral_massRing : ∫ L : E4, massRing k₁ k₃ L a u ρ =
    ∑ p ∈ massBase, (massVal k₁ k₃ a u ρ p.toPlace - massVal k₁ k₃ a ρ u p.toPlace) := by
  rw [integral_massRing_order, mass_table.2, Finset.sum_union, Finset.sum_image, Finset.sum_image,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := mass_table.1 p hp
    rw [mass_fwd_pair k₁ k₃ a u ρ hp' (x := massFwd p) rfl,
      mass_bwd_pair k₁ k₃ a u ρ hp' (x := massBwd p) rfl, sub_eq_add_neg]
  · exact fun p hp q hq e => (mass_inj p hp q hq).2.1 e
  · exact fun p hp q hq e => (mass_inj p hp q hq).1 e
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hy
    exact (mass_inj p hp q hq).2.2 e.symm

end Route

end QED.FourLoop.LoopB.Link

end
