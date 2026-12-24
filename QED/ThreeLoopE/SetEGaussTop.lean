/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussBound
import QED.ChainProof.SetDDomPolySound
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The top part of the Gaussian mean

The correctness of the checks `eTop` and `eSeven` of `SetEGaussRun.lean`: the part of the Gaussian
mean of the top weight, modulo the ideal of some of the variables. This file is independent of the
family.
-/

public section

namespace QED.ThreeLoopE.SetEGauss

open MvPolynomial QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ChainProof.SetDModel

/-! ### The insertions as packed operators -/

/-- The derivative part of a packed operator. -/
noncomputable def eDer (l : List (ℕ × DomPoly)) (P : ERing) : ERing :=
  (l.map fun y => eVal y.2 * pderiv (Fin.ofNat 11 y.1) P).sum

theorem eActAux_val {keep : ℕ → Bool} {S : AddSubgroup ERing}
    (hS : ∀ m (c : ℤ), keep m = false → (c : ERing) * eMono m ∈ S) {p : DomPoly}
    (hp : ∀ t ∈ p, domSmall t.1 = true) : ∀ {l : List (ℕ × DomPoly)},
    (∀ y ∈ l, y.1 < 11 ∧ ∀ t ∈ y.2, domSmall t.1 = true) →
    eDer l (eVal p) - ((l.flatMap fun y => y.2.map fun t => eLow keep y.1 t.1 t.2 p).map
      eVal).sum ∈ S
  | [], _ => by simp [eDer]
  | y :: l, hl => by
    have ih := eActAux_val hS hp (l := l) fun u hu => hl u (List.mem_cons_of_mem _ hu)
    obtain ⟨hy, ht⟩ := hl y List.mem_cons_self
    have h1 : ∀ q : DomPoly, (∀ t ∈ q, domSmall t.1 = true) →
        eVal q * pderiv (Fin.ofNat 11 y.1) (eVal p) -
          ((q.map fun t => eLow keep y.1 t.1 t.2 p).map eVal).sum ∈ S := fun q hq => by
      induction q with
      | nil => simp
      | cons t q ih =>
        have h2 := S.add_mem (eLow_val hS hy (c := t.2) (hq t List.mem_cons_self) hp)
          (ih fun u hu => hq u (List.mem_cons_of_mem _ hu))
        have h3 : (⟨y.1, hy⟩ : Fin 11) = Fin.ofNat 11 y.1 := Fin.ext (Nat.mod_eq_of_lt hy).symm
        rw [h3] at h2
        rw [eVal_cons, List.map_cons, List.map_cons, List.sum_cons]
        convert h2 using 1; ring
    have h2 := S.add_mem (h1 y.2 ht) ih
    rw [eDer, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    convert h2 using 1
    rw [eDer]; ring

theorem eAct_val {keep : ℕ → Bool} {S : AddSubgroup ERing}
    (hS : ∀ m (c : ℤ), keep m = false → (c : ERing) * eMono m ∈ S) {p : DomPoly}
    (hp : ∀ t ∈ p, domSmall t.1 = true) {o : EOp} (h1 : ∀ t ∈ o.1, domSmall t.1 = true)
    (h2 : ∀ y ∈ o.2, y.1 < 11 ∧ ∀ t ∈ y.2, domSmall t.1 = true) :
    eVal o.1 * eVal p + eDer o.2 (eVal p) - eVal (eAct keep o p) ∈ S := by
  have h3 := S.add_mem (eMul_val hS h1 hp) (eActAux_val hS hp h2)
  rw [eMul, eVal_tree, List.map_map] at h3
  rw [eAct, eVal_tree, List.map_append, List.sum_append, List.map_map]
  convert h3 using 1; ring

theorem eOps_small : ∀ v < 9, (∀ t ∈ (eOps.getD v ([], [])).1, domSmall t.1 = true) ∧
    ∀ y ∈ (eOps.getD v ([], [])).2, y.1 < 11 ∧ ∀ t ∈ y.2, domSmall t.1 = true := by
  decide +kernel

theorem eFor_X (x : Fin 10) : eFor (X x.castSucc) = X x := by
  rw [eFor, aeval_X, Fin.snoc_castSucc]

theorem eFor_pderiv (y : Fin 10) (P : ERing) :
    eFor (pderiv y.castSucc P) = pderiv y (eFor P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : eFor (C a) = C a := eFor.commutes a
    rw [this, pderiv_C, pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp =>
    have h : eFor (pderiv y.castSucc (X x)) = pderiv y (eFor (X x)) := by
      refine Fin.lastCases ?_ (fun x => ?_) x
      · rw [eFor, aeval_X, Fin.snoc_last, pderiv_X_of_ne (Fin.castSucc_ne_last y).symm]; simp
      · rw [eFor_X, pderiv_X, pderiv_X]
        by_cases h : x = y
        · subst h; simp
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (Fin.castSucc_injective _ h'),
            map_zero]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, h]

private theorem mono2 {a b : Fin 11} : eMono (domVar a + domVar b) = X a * X b := by
  rw [eMono_add (domVar_small a a.2) (domVar_small b b.2), eMono_var, eMono_var]

private theorem eFor_S (a : Fin 3) : eFor (eMono (eS a)) = gVarS a := by
  fin_cases a
  exacts [(congrArg eFor (eMono_var 0)).trans (eFor_X 0),
    (congrArg eFor (eMono_var 1)).trans (eFor_X 1), (congrArg eFor (eMono_var 2)).trans (eFor_X 2)]

private theorem eC_var (a b : Fin 3) : ∃ k : Fin 11, eC a b = domVar k ∧
    eFor (X k) = gVarC a b := by
  refine ⟨((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) a b).castSucc, ?_,
    eFor_X _⟩
  fin_cases a <;> fin_cases b <;> rfl

private theorem eFor_C (a b : Fin 3) : eFor (eMono (eC a b)) = gVarC a b := by
  obtain ⟨k, h1, h2⟩ := eC_var a b
  rw [h1, eMono_var, h2]

private theorem eFor_CS (a b c : Fin 3) :
    eFor (eMono (eC a b + eS c)) = gVarC a b * gVarS c := by
  obtain ⟨k, h1, h2⟩ := eC_var a b
  have h3 : domSmall (eS c) = true := domVar_small _ (by omega)
  rw [eMono_add (by rw [h1]; exact domVar_small k k.2) h3, map_mul, eFor_C, eFor_S]

private theorem eFor_CC (a b c e : Fin 3) :
    eFor (eMono (eC a b + eC c e)) = gVarC a b * gVarC c e := by
  obtain ⟨k, h1, h2⟩ := eC_var a b
  obtain ⟨l, h3, h4⟩ := eC_var c e
  rw [eMono_add (by rw [h1]; exact domVar_small k k.2) (by rw [h3]; exact domVar_small l l.2),
    map_mul, eFor_C, eFor_C]

theorem gInU_op (a : Fin 3) (P : ERing) : gInU (gBas a) (eFor P) =
    eFor (eVal (eOpU a).1 * P + eDer (eOpU a).2 P) := by
  have hp : ∀ y : Fin 10, eFor (pderiv (Fin.ofNat 11 y.val) P) = pderiv y (eFor P) := fun y => by
    have h : Fin.ofNat 11 y.val = y.castSucc :=
      Fin.ext (Nat.mod_eq_of_lt (show y.val < 11 by omega))
    rw [h, eFor_pderiv]
  have p0 := hp 0
  have p1 := hp 1
  have p2 := hp 2
  rw [gInU, gFst_apply, der_eq_sum]
  simp only [gDU_X, Fin.sum_univ_succ, Fin.sum_univ_zero, gTen, gSv_bas, gCv_bas]
  simp only [eOpU, eDer, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_mul,
    eVal_cons, eVal_nil, map_intCast, map_zero, eFor_S, eFor_C]
  erw [p0, p1, p2]
  simp

theorem gInQ_op (a b : Fin 3) (P : ERing) : gInQ (gBas a) (gBas b) (eFor P) =
    eFor (eVal (eOpQ a b).1 * P + eDer (eOpQ a b).2 P) := by
  have hp : ∀ y : Fin 10, eFor (pderiv (Fin.ofNat 11 y.val) P) = pderiv y (eFor P) := fun y => by
    have h : Fin.ofNat 11 y.val = y.castSucc :=
      Fin.ext (Nat.mod_eq_of_lt (show y.val < 11 by omega))
    rw [h, eFor_pderiv]
  have p0 := hp 0
  have p1 := hp 1
  have p2 := hp 2
  have p3 := hp 3
  have p4 := hp 4
  have p5 := hp 5
  have p6 := hp 6
  have p7 := hp 7
  have p8 := hp 8
  have hd : eFor (eMono (domVar 9 + eC a b)) = X 9 * gVarC a b := by
    obtain ⟨k, h1, h2⟩ := eC_var a b
    rw [h1, ← h2]
    exact (congrArg eFor (mono2 (a := 9) (b := k))).trans (by rw [map_mul]; congr 1; exact eFor_X 9)
  have hs : eFor (eMono (eS a + eS b)) = gVarS a * gVarS b := by
    have h : ∀ a, domSmall (eS a) = true := fun a => domVar_small _ (by omega)
    rw [eMono_add (h a) (h b), map_mul, eFor_S, eFor_S]
  rw [gInQ, gFst_apply, der_eq_sum]
  simp only [gDQ_X, Fin.sum_univ_succ, Fin.sum_univ_zero, gTen, gSv_bas, gCv_bas]
  simp only [eOpQ, eDer, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_mul,
    eVal_cons, eVal_nil, map_intCast, map_zero, eFor_CS, eFor_CC, hd, hs]
  erw [p0, p1, p2, p3, p4, p5, p6, p7, p8]
  simp
  exact Or.inl (by ring)

/-- The packed operators are the insertions of the scalar products. -/
theorem gLet_op {v : ℕ} (hv : v < 9) (P : ERing) : gLet (Fin.ofNat 10 v) (eFor P) =
    eFor (eVal (eOps.getD v ([], [])).1 * P + eDer (eOps.getD v ([], [])).2 P) := by
  match v, hv with
  | 0, _ => exact gInU_op 0 P
  | 1, _ => exact gInU_op 1 P
  | 2, _ => exact gInU_op 2 P
  | 3, _ => exact gInQ_op 0 0 P
  | 4, _ => exact gInQ_op 0 1 P
  | 5, _ => exact gInQ_op 0 2 P
  | 6, _ => exact gInQ_op 1 1 P
  | 7, _ => exact gInQ_op 1 2 P
  | 8, _ => exact gInQ_op 2 2 P

/-! ### The ideal of some of the variables -/

/-- The ideal generated by the variables `ks`. -/
noncomputable def eIdl (ks : List ℕ) : Ideal (MvPolynomial (Fin 10) ℤ) :=
  Ideal.span (X '' {x : Fin 10 | x.val ∈ ks})

theorem mem_eIdl {ks : List ℕ} {P : MvPolynomial (Fin 10) ℤ} :
    P ∈ eIdl ks ↔ ∀ m ∈ P.support, ∃ x : Fin 10, x.val ∈ ks ∧ m x ≠ 0 :=
  mem_ideal_span_X_image

theorem gFst_mem {ks : List ℕ} {a : MvPolynomial (Fin 10) ℤ}
    {D : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ)}
    (h : ∀ x : Fin 10, x.val ∈ ks → gFst a D (X x) ∈ eIdl ks) {Q : MvPolynomial (Fin 10) ℤ}
    (hQ : Q ∈ eIdl ks) : gFst a D Q ∈ eIdl ks := by
  refine Submodule.span_induction (p := fun Q _ => gFst a D Q ∈ eIdl ks) ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨x, hx, rfl⟩; exact h x hx
  · rw [map_zero]; exact zero_mem _
  · intro p q _ _ hp hq; rw [map_add]; exact add_mem hp hq
  · intro p q hq hq'
    have h1 : gFst a D (p • q) = p * gFst a D q + D p * q := by
      simp only [gFst_apply, smul_eq_mul, Derivation.leibniz]; ring
    rw [h1]
    exact add_mem (Ideal.mul_mem_left _ _ hq') (Ideal.mul_mem_left _ _ hq)

theorem gLet_fst (x : Fin 10) : ∃ a D, gLet x = gFst a D := by
  revert x
  exact (gTen_forall (p := fun _ (B : Module.End ℤ _) => ∃ a D, B = gFst a D)).2
    ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩,
      ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

theorem eAvoid_mem {ks : List ℕ} (hks : ∀ k ∈ ks, k < 9) {n : ℕ} (h : eAvoid ks n = false) :
    eFor (eMono n) ∈ eIdl ks := by
  rw [eFor_eMono, mem_eIdl]
  intro m hm
  rw [Finset.mem_singleton.1 (support_monomial_subset hm)]
  by_contra hc
  push Not at hc
  refine Bool.false_ne_true (h.symm.trans (List.all_eq_true.2 fun k hk => ?_))
  have h1 : domDigit k n = 0 := by
    rw [← hc ⟨k, by have := hks k hk; omega⟩ hk, eExpF_apply]
  rw [h1]; rfl

/-- The insertions which pass `eIdealOk` preserve the ideal. -/
theorem gLet_mem {ks : List ℕ} (hks : ∀ k ∈ ks, k < 9) {v : ℕ} (hv : v < 9)
    (h : ∀ k ∈ ks, ∀ y ∈ (eOps.getD v ([], [])).2, y.1 = k → ∀ t ∈ y.2, eAvoid ks t.1 = false)
    {Q : MvPolynomial (Fin 10) ℤ} (hQ : Q ∈ eIdl ks) : gLet (Fin.ofNat 10 v) Q ∈ eIdl ks := by
  obtain ⟨a, D, hD⟩ := gLet_fst (Fin.ofNat 10 v)
  have hX : ∀ x : Fin 10, x.val ∈ ks → gLet (Fin.ofNat 10 v) (X x) ∈ eIdl ks := fun x hx => by
    have hx' : (X x : MvPolynomial (Fin 10) ℤ) ∈ eIdl ks := Ideal.subset_span ⟨x, hx, rfl⟩
    rw [← eFor_X, gLet_op hv, map_add, map_mul, eFor_X]
    refine add_mem (Ideal.mul_mem_left _ _ hx') ?_
    have h1 : ∀ l : List (ℕ × DomPoly), (∀ y ∈ l, y.1 < 11) →
        (∀ y ∈ l, y.1 = x.val → ∀ t ∈ y.2, eAvoid ks t.1 = false) →
        eFor (eDer l (X x.castSucc)) ∈ eIdl ks := fun l hl1 hl2 => by
      rw [eDer, map_list_sum, List.map_map]
      refine list_sum_mem fun P hP => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hP
      rw [Function.comp_apply, map_mul]
      by_cases hyx : y.1 = x.val
      · refine Ideal.mul_mem_right _ _ ?_
        have h2 := hl2 y hy hyx
        generalize y.2 = q at h2
        induction q with
        | nil => simp
        | cons t q ih =>
          rw [eVal_cons, map_add, map_mul]
          exact add_mem (Ideal.mul_mem_left _ _ (eAvoid_mem hks (h2 t List.mem_cons_self)))
            (ih fun u hu => h2 u (List.mem_cons_of_mem _ hu))
      · have h3 : (x.castSucc : Fin 11) ≠ Fin.ofNat 11 y.1 := fun h => hyx (by
          have := congrArg Fin.val h
          rw [Fin.val_castSucc, Fin.val_ofNat, Nat.mod_eq_of_lt (hl1 y hy)] at this
          exact this.symm)
        rw [pderiv_X_of_ne h3, map_zero, mul_zero]; exact zero_mem _
    exact h1 _ (fun y hy => ((eOps_small v hv).2 y hy).1) (h x.val hx)
  rw [hD] at hX ⊢
  exact gFst_mem hX hQ

/-! ### The Gaussian mean of a packed polynomial -/

theorem eForget_digit {n j : ℕ} (hj : j < 10) :
    domDigit j (n % 32 ^ 9) + domDigit j (domDigit 9 n * domVar 9) = domDigit j n := by
  have h9 : domDigit 9 n < 32 := Nat.mod_lt _ (by norm_num)
  rw [digit_d _ h9 j (by omega)]
  by_cases h : j = 9
  · subst h
    rw [domDigit_eq 9 (n % 32 ^ 9), Nat.div_eq_of_lt (Nat.mod_lt _ (by norm_num))]; simp
  · rw [ite_eq_right h, add_zero, domDigit_eq, domDigit_eq]
    obtain ⟨i, hi⟩ : ∃ i, 9 = j + (i + 1) := ⟨8 - j, by omega⟩
    rw [hi, pow_add, Nat.mod_mul_right_div_self, pow_succ']
    exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)

theorem eForget_val (R : DomPoly) : eFor (eMVal (eForget R)) = eFor (eVal R) := by
  induction R with
  | nil => rfl
  | cons t R ih =>
    have h : eForget (t :: R) = (t.1 % 32 ^ 9, [(domDigit 9 t.1 * domVar 9, t.2)]) :: eForget R :=
      rfl
    have h1 : eExpF (t.1 % 32 ^ 9) + eExpF (domDigit 9 t.1 * domVar 9) = eExpF t.1 := by
      ext x
      rw [Finsupp.add_apply, eExpF_apply, eExpF_apply, eExpF_apply]; exact eForget_digit x.2
    rw [h, eMVal_cons, map_add, ih, eVal_cons, eVal_cons, eVal_nil, add_zero, map_add]
    simp only [map_mul, map_intCast, eFor_eMono]
    rw [← h1, mul_left_comm, monomial_mul_monomial, one_mul]

theorem gE_d (c : ℤ) (j : ℕ) : gE ((c : MvPolynomial (Fin 10) ℤ) * X 9 ^ j) =
    (c : MvPolynomial (Fin 10) ℤ) * X 9 ^ j := by
  have h : ∀ j : ℕ, gE (X 9 ^ j) = X 9 ^ j := fun j => by
    induction j with
    | zero => rw [pow_zero, gE_one]
    | succ j ih => rw [pow_succ', gE_mul, gEnd_d, ih]
  rw [← map_intCast (C : ℤ →+* MvPolynomial (Fin 10) ℤ), gE_mul, Int.cast_id, gEnd_C, h]

theorem gE_coef {j : ℕ} (hj : j < 16) (x : ℤ) :
    gE (eFor (eVal [(j * domVar 9, x)])) = eFor (eVal [(j * domVar 9, x)]) := by
  have h9 : eFor (X 9) = X 9 := eFor_X 9
  rw [eVal_cons, eVal_nil, add_zero, eMono_d (by omega), map_mul, map_pow, map_intCast, h9, gE_d]

/-- The dropped terms: the ideal, or nothing. -/
noncomputable def eIdlS (ks : List ℕ) : ℕ → AddSubgroup (MvPolynomial (Fin 10) ℤ)
  | 0 => (eIdl ks).toAddSubgroup
  | _ + 1 => ⊥

/-- **The Gaussian mean of a packed polynomial**, modulo the ideal of the variables `ks`. -/
theorem eMean_sound {ks : List ℕ} {us : List (ℕ × ℕ)} (h : eIdealOk ks us = true)
    {R Q : DomPoly} (hR : eSmall R = true) (hQ : eMean ks us R = some Q) :
    gE (eFor (eVal R)) - eFor (eVal Q) ∈ eIdl ks := by
  rw [eIdealOk, Bool.and_eq_true] at h
  have hks : ∀ k ∈ ks, k < 9 := fun k hk => Nat.le_of_ble_eq_true (List.all_eq_true.1 h.1 k hk)
  have hus : ∀ p ∈ us, p.1 < 9 ∧ (p.2 = 1 ∨ p.2 = 0 ∧ ∀ k ∈ ks,
      ∀ y ∈ (eOps.getD p.1 ([], [])).2, y.1 = k → ∀ t ∈ y.2, eAvoid ks t.1 = false) :=
    fun p hp => by
      have h1 := List.all_eq_true.1 h.2 p hp
      rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h1
      refine ⟨Nat.le_of_ble_eq_true h1.1, h1.2.imp Nat.eq_of_beq_eq_true fun h2 =>
        ⟨Nat.eq_of_beq_eq_true h2.1, fun k hk y hy hyk t ht => ?_⟩⟩
      have h3 := List.all_eq_true.1 (List.all_eq_true.1 h2.2 k hk) y hy
      rw [hyk, Bool.or_eq_true] at h3
      rcases h3 with h3 | h3
      · simp at h3
      · simpa using List.all_eq_true.1 h3 t ht
  have hkeep : ∀ rem m (c : ℤ), eKeepM ks rem m = false →
      eFor.toRingHom.toAddMonoidHom ((c : ERing) * eMono m) ∈ eIdlS ks rem := fun rem m c hm => by
    cases rem with
    | zero =>
      change eFor _ ∈ eIdl ks
      rw [map_mul]; exact Ideal.mul_mem_left _ _ (eAvoid_mem hks hm)
    | succ n => cases hm
  have key := eRun_sound (val := eFor.toRingHom.toAddMonoidHom)
    (Ev := gE.toAddMonoidHom.comp eFor.toRingHom.toAddMonoidHom) (S := eIdlS ks)
    (A := fun v => (gLet (Fin.ofNat 10 v)).toAddMonoidHom)
    (good := fun c => ∃ j x, j < 16 ∧ c = [(j * domVar 9, x)]) ?_ hkeep 300 us 0 (eForget R) Q
    ?_ ?_ ?_ ?_ hQ
  · have h2 : gE (eFor (eMVal (eForget R))) - eFor (eVal Q) ∈ eIdl ks := key
    rwa [eForget_val] at h2
  · rintro _ ⟨j, x, hj, rfl⟩
    refine ⟨?_, fun t ht => ?_⟩
    · exact gE_coef hj x
    · rw [List.mem_singleton.1 ht]; exact small_d j hj
  · intro p hp rem b hb
    obtain ⟨h1, h2⟩ := eOps_small p.1 (hus p hp).1
    have h3 := eAct_val (keep := eKeepM ks rem)
      (S := (eIdlS ks rem).comap eFor.toRingHom.toAddMonoidHom)
      (fun m c hm => hkeep rem m c hm) (eSmall_spec hb) h1 h2
    have h4 : eFor (_ - _) ∈ eIdlS ks rem := h3
    rw [map_sub, ← gLet_op (hus p hp).1] at h4
    exact h4
  · intro p hp rem y hy
    obtain ⟨hv, hr | ⟨hr, hi⟩⟩ := hus p hp
    · rw [hr] at hy
      rw [(AddSubgroup.mem_bot.1 hy : y = 0), map_zero]; exact zero_mem _
    · rw [hr, add_zero] at hy
      cases rem with
      | zero => exact gLet_mem hks hv hi hy
      | succ n => rw [(AddSubgroup.mem_bot.1 hy : y = 0), map_zero]; exact zero_mem _
  · intro p hp
    have hv := (hus p hp).1
    refine ⟨by omega, fun P => ?_⟩
    have h1 : (⟨p.1, by omega⟩ : Fin 11) = (Fin.ofNat 10 p.1).castSucc :=
      Fin.ext (Nat.mod_eq_of_lt (show p.1 < 10 by omega)).symm
    have h2 : gE (eFor (X (⟨p.1, by omega⟩ : Fin 11) * P)) =
        gLet (Fin.ofNat 10 p.1) (gE (eFor P)) := by rw [map_mul, h1, eFor_X, gE_X_mul]
    exact h2
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨_, _, domDigit_lt (eSmall_spec hR u hu) (by norm_num), rfl⟩

theorem eShift_exact {k : ℕ} {c : ℤ} (hk : domSmall k = true) {l : DomPoly}
    (hl : ∀ t ∈ l, domSmall t.1 = true) :
    eVal (eShift (fun _ => true) k c l) = (c : ERing) * eMono k * eVal l := by
  have := eShift_val (keep := fun _ => true) (S := ⊥) (c := c) (fun _ _ h => by cases h) hk hl
  exact (sub_eq_zero.1 (AddSubgroup.mem_bot.1 this)).symm

/-- **The part of top weight in the Gaussian mean.** It is `q`, up to monomials containing one of
the variables `ks`. -/
theorem eTop_sound {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {ω : Fin 3 → ℕ}
    (hω : ∀ a, ω a < 8) {sg : List ℤ → ℤ} {ν : List ℤ} {T : LinComb} {vs us : List (ℕ × ℕ)}
    {N : ℕ} {ks : List ℕ} {q : DomPoly} (h : eTop L e sg ν T ω N vs ks us q = true) :
    ∀ m ∈ (gE (gScal L e sg (gPow ν) T) - eFor (eVal q)).support,
      Finsupp.weight (gWt ω) m < N ∨
        Finsupp.weight (gWt ω) m = N ∧ ∃ x : Fin 10, x.val ∈ ks ∧ m x ≠ 0 := by
  classical
  simp only [eTop, Bool.and_eq_true] at h
  obtain ⟨hT, hD, h⟩ := h
  split at h
  · cases h
  rename_i R hR
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, hs, hi, hav, hq, h⟩ := h
  split at h
  · cases h
  rename_i Q hQ
  have h0 : eVal Q = eVal q := by
    have h1 := congrArg eVal (List.isEmpty_iff.1 h)
    rw [eVal_addE, eShift_exact rfl (eSmall_spec hq), eMono_zero, eVal_nil] at h1
    push_cast at h1
    linear_combination h1
  have h1 := eMean_sound hi hs hQ
  rw [h0, mem_eIdl] at h1
  intro m hm
  have h2 : gE (gScal L e sg (gPow ν) T) - eFor (eVal q) =
      gE (gScal L e sg (gPow ν) T - eFor (eVal R)) + (gE (eFor (eVal R)) - eFor (eVal q)) := by
    rw [map_sub]; ring
  rw [h2] at hm
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  · obtain ⟨n, hn, h3⟩ := gE_support ω hm
    rw [h3]; exact Or.inl (eExpand_top hω hT hD hR hw n hn)
  · obtain ⟨x, hx, hx0⟩ := h1 m hm
    refine Or.inr ⟨?_, x, hx, hx0⟩
    rcases Finset.mem_union.1 (support_sub _ _ _ hm) with hm | hm
    · obtain ⟨n, hn, h3⟩ := gE_support ω hm
      rw [h3]; exact (eWtOk_spec hw).2 n hn
    · obtain ⟨t, ht, rfl⟩ := eFor_support hm
      rw [eExpF_apply] at hx0
      exact absurd (Nat.eq_of_beq_eq_true
        (List.all_eq_true.1 (List.all_eq_true.1 hav t ht) x.val hx)) hx0

/-! ### The contraction -/

theorem eVal_splitP {v : ℕ} (hv : v < 11) : ∀ l : DomPoly,
    eVal l = eVal (eRestP v l) + X ⟨v, hv⟩ * eVal (ePeelP v l)
  | [] => by simp [eRestP, ePeelP]
  | t :: l => by
    have ih := eVal_splitP hv l
    have h1 : eRestP v (t :: l) = bif Nat.beq (domDigit v t.1) 0 then t :: eRestP v l
      else eRestP v l := rfl
    have h2 : ePeelP v (t :: l) = bif Nat.beq (domDigit v t.1) 0 then ePeelP v l else
      (Nat.sub t.1 (domVar v), t.2) :: ePeelP v l := rfl
    rw [h1, h2, eVal_cons, ih]
    cases h : Nat.beq (domDigit v t.1) 0
    · have h0 : domDigit v t.1 ≠ 0 := Nat.ne_of_beq_eq_false h
      have h3 : eMono t.1 = X ⟨v, hv⟩ * eMono (Nat.sub t.1 (domVar v)) := eMono_sub hv h0
      simp only [Bool.cond_false, eVal_cons]
      rw [h3]; ring
    · simp only [Bool.cond_true, eVal_cons]; ring

theorem eFreeU_spec : ∀ {l : DomPoly}, eFreeU l = true → ∀ t ∈ l, t.1 % 32768 = 0
  | [], _ => by simp
  | u :: l, h => by
    have he : eFreeU (u :: l) = bif Nat.beq (Nat.mod u.1 32768) 0 then eFreeU l else false := rfl
    rw [he] at h
    cases hu : Nat.beq (Nat.mod u.1 32768) 0
    · rw [hu] at h; cases h
    · rw [hu] at h
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      exacts [Nat.eq_of_beq_eq_true hu, eFreeU_spec h t ht]

/-- Polynomials free of the `u_a` act on the ideal of the means. -/
theorem gEnd_free {l : DomPoly} (h : eFreeU l = true) {Q : MvPolynomial (Fin 10) ℤ}
    (hQ : Q ∈ eIdl [0, 1, 2]) : gEnd (eFor (eVal l)) Q ∈ eIdl [0, 1, 2] := by
  have hi : ∀ v < 9, 3 ≤ v → ∀ k ∈ [0, 1, 2], ∀ y ∈ (eOps.getD v ([], [])).2, y.1 = k →
      ∀ t ∈ y.2, eAvoid [0, 1, 2] t.1 = false := by decide +kernel
  let Pr : MvPolynomial (Fin 10) ℤ → Prop := fun P => ∀ Q ∈ eIdl [0, 1, 2],
    gEnd P Q ∈ eIdl [0, 1, 2]
  have h1 : Pr 1 := fun Q hQ => by rw [map_one]; exact hQ
  have hm : ∀ P P', Pr P → Pr P' → Pr (P * P') := fun P P' hP hP' Q hQ => by
    rw [map_mul]; exact hP _ (hP' _ hQ)
  have hX : ∀ x : Fin 10, 3 ≤ x.val → Pr (X x) := fun x hx Q hQ => by
    by_cases h9 : x.val < 9
    · have h2 : x = Fin.ofNat 10 x.val := Fin.ext (Nat.mod_eq_of_lt x.2).symm
      rw [gEnd_X, h2]
      exact gLet_mem (by decide) h9 (hi x.val h9 hx) hQ
    · have h2 : x = 9 := Fin.ext (by omega)
      rw [h2, gEnd_d]; exact Ideal.mul_mem_left _ _ hQ
  have hp : ∀ x : Fin 10, 3 ≤ x.val → ∀ n : ℕ, Pr (X x ^ n) := fun x hx n => by
    induction n with
    | zero => rw [pow_zero]; exact h1
    | succ n ih => rw [pow_succ]; exact hm _ _ ih (hX x hx)
  have h' := eFreeU_spec h
  clear h
  induction l with
  | nil => simp
  | cons t l ih =>
    have h2 : Pr (eFor (eMono t.1)) := by
      rw [eFor_eMono, monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, C_1, one_mul]
      refine Finset.prod_induction _ Pr hm h1 fun x _ => ?_
      by_cases hx : 3 ≤ x.val
      · exact hp x hx _
      · have h3 := h' t List.mem_cons_self
        have h4 : eExpF t.1 x = 0 := by
          rw [eExpF_apply, domDigit_eq]
          have hx' : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
          rcases hx' with hx' | hx' | hx' <;> rw [hx'] <;> norm_num <;> omega
        rw [h4, pow_zero]; exact h1
    have h5 := ih fun u hu => h' u (List.mem_cons_of_mem _ hu)
    rw [eVal_cons, map_add, map_mul, map_intCast, map_add, map_mul, map_intCast,
      LinearMap.add_apply]
    refine add_mem ?_ h5
    have h6 : ((t.2 : Module.End ℤ (MvPolynomial (Fin 10) ℤ)) * gEnd (eFor (eMono t.1))) Q =
        t.2 • gEnd (eFor (eMono t.1)) Q := by
      rw [← zsmul_eq_mul]; rfl
    rw [h6]; exact zsmul_mem (h2 Q hQ) _

theorem gE_contr (a b : Fin 3) :
    gE (X 9 * (gVarS a * gVarS b) + gVarC a b) ∈ eIdl [0, 1, 2] := by
  have hU : ∀ v, gInU v 1 = -gSv v := fun v => by rw [gInU, gFst_apply]; simp
  have h1 : gE (gVarS a * gVarS b) = gVarS a * gVarS b - gVarC a b := by
    rw [gE_mul, gE_apply, gEnd_gVarS, gEnd_gVarS, hU, map_neg, gInU, gFst_apply, gDU_gSv, gSv_bas,
      gSv_bas, gCv_bas]; ring
  have h2 : gE (gVarC a b) = X 9 * gVarC a b - gVarS a * gVarS b := by
    rw [gE_apply, gEnd_gVarC, gInQ, gFst_apply, gSv_bas, gSv_bas, gCv_bas]; simp
  have h3 : gVarS a ∈ eIdl [0, 1, 2] := Ideal.subset_span ⟨![0, 1, 2] a, by
    fin_cases a <;> simp, rfl⟩
  rw [map_add, gE_mul, gEnd_d, h1, h2]
  have h4 : X 9 * (gVarS a * gVarS b - gVarC a b) + (X 9 * gVarC a b - gVarS a * gVarS b) =
      (X 9 * gVarS b - gVarS b) * gVarS a := by ring
  rw [h4]; exact Ideal.mul_mem_left _ _ h3

/-- `d` times the Gaussian mean of a polynomial which passes `eContr` is in the ideal of the
means. -/
theorem eContr_sound {R : DomPoly} (h : eContr R = true) :
    X 9 * gE (eFor (eVal R)) ∈ eIdl [0, 1, 2] := by
  simp only [eContr, List.all_cons, List.all_nil, Bool.and_eq_true, and_true,
    List.zipWith_cons_cons, List.zipWith_nil_left] at h
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩, ⟨g1, g2⟩⟩,
    ⟨z1, z2, z3⟩, h⟩ := h
  have h0 := congrArg (fun l => eFor (eVal l)) (List.isEmpty_iff.1 h)
  have sm : ∀ k < 11, domSmall (domVar k) = true := domVar_small
  simp only [eVal_tree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    eShift_exact (sm 9 (by norm_num)) (eSmall_spec a1),
    eShift_exact (sm 3 (by norm_num)) (eSmall_spec b1),
    eShift_exact (sm 4 (by norm_num)) (eSmall_spec c1),
    eShift_exact (sm 5 (by norm_num)) (eSmall_spec d1),
    eShift_exact (sm 6 (by norm_num)) (eSmall_spec e1),
    eShift_exact (sm 7 (by norm_num)) (eSmall_spec f1),
    eShift_exact (sm 8 (by norm_num)) (eSmall_spec g1), eVal_nil, map_zero] at h0
  have v : ∀ x : Fin 10, eFor (eMono (domVar x.val)) = X x := fun x =>
    (congrArg eFor (eMono_var x.castSucc)).trans (eFor_X x)
  have v3 := v 3
  have v4 := v 4
  have v5 := v 5
  have v6 := v 6
  have v7 := v 7
  have v8 := v 8
  have v9 := v 9
  have s0 : ∀ l, eFor (eVal l) = eFor (eVal (eRestP 0 l)) + X 0 * eFor (eVal (ePeelP 0 l)) :=
    fun l => by
      rw [← eFor_X, ← map_mul, ← map_add]; exact congrArg eFor (eVal_splitP (by norm_num) l)
  have s1 : ∀ l, eFor (eVal l) = eFor (eVal (eRestP 1 l)) + X 1 * eFor (eVal (ePeelP 1 l)) :=
    fun l => by
      rw [← eFor_X, ← map_mul, ← map_add]; exact congrArg eFor (eVal_splitP (by norm_num) l)
  have s2 : ∀ l, eFor (eVal l) = eFor (eVal (eRestP 2 l)) + X 2 * eFor (eVal (ePeelP 2 l)) :=
    fun l => by
      rw [← eFor_X, ← map_mul, ← map_add]; exact congrArg eFor (eVal_splitP (by norm_num) l)
  have ez : ∀ l : DomPoly, l.isEmpty = true → eFor (eVal l) = 0 := fun l hl => by
    rw [List.isEmpty_iff.1 hl, eVal_nil, map_zero]
  replace z1 := ez _ z1
  replace z2 := ez _ z2
  replace z3 := ez _ z3
  have r1 := s2 R
  have r2 := s1 (eRestP 2 R)
  have r3 := s0 (eRestP 1 (eRestP 2 R))
  have r4 := s0 (ePeelP 0 (eRestP 1 (eRestP 2 R)))
  have r5 := s1 (ePeelP 1 (eRestP 2 R))
  have r6 := s0 (eRestP 1 (ePeelP 1 (eRestP 2 R)))
  have r7 := s2 (ePeelP 2 R)
  have r8 := s1 (eRestP 2 (ePeelP 2 R))
  have r9 := s0 (eRestP 1 (eRestP 2 (ePeelP 2 R)))
  simp only [map_add, map_mul, map_intCast] at h0
  erw [v3, v4, v5, v6, v7, v8, v9] at h0
  push_cast at h0
  rw [map_zero] at h0
  have key : ∀ (a b : Fin 3) (l : DomPoly), eFreeU l = true →
      gE (eFor (eVal l) * (X 9 * (gVarS a * gVarS b) + gVarC a b)) ∈ eIdl [0, 1, 2] :=
    fun a b l hl => by rw [gE_mul]; exact gEnd_free hl (gE_contr a b)
  have k1 := add_mem (add_mem (add_mem (add_mem (add_mem (key 0 0 _ b2) (key 0 1 _ c2))
    (key 0 2 _ d2)) (key 1 1 _ e2)) (key 1 2 _ f2)) (key 2 2 _ g2)
  have hd : X 9 * gE (eFor (eVal R)) = gE (X 9 * eFor (eVal R)) := by rw [gE_mul, gEnd_d]
  rw [hd]
  simp only [← map_add] at k1
  convert k1 using 2
  simp only [gVarS, gVarC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination X 9 * r1 + X 9 * r2 + X 9 * r3 + X 9 * X 0 * r4 + X 9 * X 1 * r5 +
    X 9 * X 1 * r6 + X 9 * X 2 * r7 + X 9 * X 2 * r8 + X 9 * X 2 * r9 + X 9 * X 0 * z1 +
    X 9 * X 1 * z2 + X 9 * X 2 * z3 + h0

/-- **The degree in the covariances.** The total weight of the Gaussian mean is at most `14`, and
every monomial of weight `14` contains one of the means. -/
theorem eSeven_sound {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {sg : List ℤ → ℤ} {ν : List ℤ}
    {T : LinComb} {vs : List (ℕ × ℕ)} (h : eSeven L e sg ν T vs = true) :
    ∀ m ∈ (gE (gScal L e sg (gPow ν) T)).support,
      Finsupp.weight (gWt fun _ => 1) m < 14 ∨
        Finsupp.weight (gWt fun _ => 1) m = 14 ∧ (m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0) := by
  classical
  simp only [eSeven, Bool.and_eq_true] at h
  obtain ⟨hT, hD, h⟩ := h
  split at h
  · cases h
  rename_i R hR
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, hc⟩ := h
  have h1 := mem_eIdl.1 (eContr_sound hc)
  intro m hm
  have h2 : gE (gScal L e sg (gPow ν) T) =
      gE (gScal L e sg (gPow ν) T - eFor (eVal R)) + gE (eFor (eVal R)) := by rw [map_sub]; ring
  rw [h2] at hm
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  · obtain ⟨n, hn, h3⟩ := gE_support _ hm
    rw [h3]; exact Or.inl (eExpand_top (fun _ => by norm_num) hT hD hR hw n hn)
  · obtain ⟨n, hn, h3⟩ := gE_support (fun _ => 1) hm
    refine Or.inr ⟨h3.trans ((eWtOk_spec hw).2 n hn), ?_⟩
    obtain ⟨x, hx, hx0⟩ := h1 (Finsupp.single 9 1 + m) (by
      rw [mem_support_iff, coeff_X_mul]; exact mem_support_iff.1 hm)
    have hx9 : x ≠ 9 := fun h => by rw [h] at hx; simp at hx
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hx9, zero_add] at hx0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx
    · exact Or.inl (by rwa [show x = 0 from Fin.ext hx] at hx0)
    · exact Or.inr (Or.inl (by rwa [show x = 1 from Fin.ext hx] at hx0))
    · exact Or.inr (Or.inr (by rwa [show x = 2 from Fin.ext hx] at hx0))

end QED.ThreeLoopE.SetEGauss
