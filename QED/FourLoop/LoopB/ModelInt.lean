/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.ModelCerts

/-!
# Group IV(b): the products of powers are integrable

* `bases_det`: the bases of the certificates are bases;
* `loop_checked`, `mass_checked`: every product of powers that occurs has a certificate;
* `integrable_model`: **the products of powers that bound the integrand are integrable**.
-/

@[expose] public section

open MeasureTheory QED.DimReg

namespace QED.FourLoop.LoopB.Link

/-- The determinants of the bases are not zero. -/
theorem det_checked : ∀ E : Fin 3, ((![0, 1, 3, 6] :: bases (decide (E = 1))).all fun b =>
    !(LineCone.detL 4 (List.ofFn fun i => List.ofFn fun j : Fin 4 =>
      lineCoef E (b i) j.castSucc)).natAbs.beq 0) = true := by
  decide +kernel

theorem bases_det (E : Fin 3) (b : Fin 4 → Fin 12)
    (hb : b ∈ ![0, 1, 3, 6] :: bases (decide (E = 1))) :
    LineCone.detL 4 (List.ofFn fun i => List.ofFn fun j : Fin 4 =>
      lineCoef E (b i) j.castSucc) ≠ 0 := by
  intro h
  have h1 := List.all_eq_true.1 (det_checked E) b hb
  rw [h] at h1
  exact absurd h1 (by decide)

theorem isBase_of_mem {E : Fin 3} {n c : ℕ} : ∀ p ∈ decode (decide (E = 1)) n c,
    LineCone.IsBase (fun h (i : Fin 4) => (lineCoef E h i.castSucc : ℝ)) p.2 := by
  induction n generalizing c with
  | zero => simp [decode]
  | succ n ih =>
    intro p hp
    rw [decode] at hp
    split_ifs at hp
    · simp at hp
    · rcases List.mem_cons.1 hp with rfl | h
      · refine isBase_of_det (bases_det E _ ?_)
        rw [List.getD_eq_getElem?_getD]
        cases h1 : (bases (decide (E = 1)))[c % 32]? with
        | none => simp
        | some b => exact List.mem_cons_of_mem _ (List.mem_of_getElem? h1)
      · exact ih p h

/-- The table of the lines agrees with the bases. -/
theorem lineRow_checked : ∀ (one : Bool) (h : Fin 12) (i : Fin 32), (lineRow one h).testBit i =
    decide (((bases one).getD i ![0, 1, 3, 6]) 0 = h ∨ ((bases one).getD i ![0, 1, 3, 6]) 1 = h ∨
      ((bases one).getD i ![0, 1, 3, 6]) 2 = h ∨ ((bases one).getD i ![0, 1, 3, 6]) 3 = h) := by
  decide +kernel

theorem weight_eq (one : Bool) (h : Fin 12) (n c : ℕ) :
    weight one h n c = count (decode one n c) h := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [weight, decode]
    by_cases h0 : c = 0
    · subst h0
      rfl
    · have h1 : c.beq 0 = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
        exact h0
      have h2 := lineRow_checked one h ⟨c % 32, Nat.mod_lt _ (by norm_num)⟩
      rw [h1, Bool.cond_false, ite_eq_right h0, ih, h2, Bool.cond_decide, count, count,
        List.map_cons, List.sum_cons]

theorem total_eq (one : Bool) (n c : ℕ) : total n c = ((decode one n c).map Prod.fst).sum := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [total, decode]
    by_cases h0 : c = 0
    · subst h0
      rfl
    · have h1 : c.beq 0 = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
        exact h0
      rw [h1, Bool.cond_false, ite_eq_right h0, ih, List.map_cons, List.sum_cons]

/-- Whether a product of powers has a certificate. -/
def HasCert (E : Fin 3) (c : Case) : Prop :=
  ∃ z ∈ certs (decide (E = 1)) c.a c.b c.ph c.r c.s,
    c.Ok (fun h => weight (decide (E = 1)) h 17 z) ∧ total 17 z = den

instance (E : Fin 3) (c : Case) : Decidable (HasCert E c) := by
  unfold HasCert
  infer_instance

theorem loop_checked : ∀ E : Fin 3, ∀ p ∈ outerPows E, ∀ r s : Bool, ∀ u ∈ loopPows E,
    HasCert E ⟨p.1, p.2, true, u, r, s⟩ := by
  decide +kernel

theorem mass_checked : ∀ p ∈ outerPows 0, ∀ r : Bool, ∀ u ∈ massPows,
    HasCert 0 ⟨p.1, p.2, false, u, r, false⟩ := by
  decide +kernel

theorem HasCert.integrable {e : (Fin 4 → ℝ) → ℝ} (he : ElecWeight e) {E : Fin 3} {c : Case}
    (h : HasCert E c) : Integrable fun k => ∏ h, c.fac e h (lineMom E h k) := by
  obtain ⟨z, -, h1, h2⟩ := h
  simp only [weight_eq] at h1
  exact integrable_case he ((total_eq _ _ _).symm.trans h2) h1 isBase_of_mem

theorem prod_fac (e : (Fin 4 → ℝ) → ℝ) (c : Case) (x : Fin 12 → Fin 4 → ℝ) :
    ∏ h, c.fac e h (x h) = outerFac e c.a (x 0) * photFac c.r 0 (x 1) * outerFac e c.b (x 2) *
      (if c.ph then photFac c.s slack (x 3) else 1) *
        ∏ i : Fin 6, loopFac (c.u i) (x (Fin.natAdd 6 i)) := by
  refine (Fin.prod_univ_add (M := ℝ) (a := 6) (b := 6) _).trans ?_
  unfold Case.fac
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  rw [Fin.prod_univ_six]
  cases c.ph <;> simp

/-- **The products of powers that bound the integrand are integrable.** -/
theorem integrable_model {e : (Fin 4 → ℝ) → ℝ} (he : ElecWeight e) {E : Fin 3} {a b : ℕ} {ph : Bool}
    {u : Fin 6 → ℕ} (h : IsPattern E a b ph u) : Integrable (model e E a b ph u) := by
  have h0 (v : Fin 4 → ℝ) : ‖v‖ ^ (-2 : ℤ) = photFac true 0 v + photFac false 0 v := by
    rw [← photFac_add, Real.rpow_zero, mul_one]
  obtain ⟨h1, h2⟩ := h
  cases ph
  · obtain ⟨rfl, h3⟩ : E = 0 ∧ u ∈ massPows := h2
    refine (((mass_checked _ h1 true u h3).integrable he).add
      ((mass_checked _ h1 false u h3).integrable he)).congr (.of_forall fun k => ?_)
    simp only [Pi.add_apply, prod_fac, model, h0]
    simp only [Bool.false_eq_true, ite_false]
    ring
  · have h3 : u ∈ loopPows E := h2
    have h4 (r s) := (loop_checked E _ h1 r s u h3).integrable he
    refine (((h4 true true).add (h4 true false)).add ((h4 false true).add (h4 false false))).congr
      (.of_forall fun k => ?_)
    simp only [Pi.add_apply, prod_fac, model, photFac_add, h0 (lineMom E 1 k)]
    simp only [ite_true]
    ring

end QED.FourLoop.LoopB.Link

end
