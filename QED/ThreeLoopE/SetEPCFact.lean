/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussTop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Degree facts for a numerator and their transfer to other loop momenta

This file is independent of the family. A fact `f : PFact` is a bound, from above or from below, for
the degree of a numerator with the weights `f.w` of the loop momenta, after the linear substitution
`f.A` of the loop momenta. Facts come from the kernel checker `eBound` (`PFact.holds_of_eBound`);
`cDeg_of_eSeven` bounds the number of covariances.

The facts are transferred to other loop momenta by `weight_le_of_gPhi`, `le_weight_of_gPhi` and
`cDeg_gPhi`, with `gPhi_comp` for the composition of two substitutions.
-/

public section

namespace QED.ThreeLoopE.SetEPC

open MvPolynomial SetEGauss QED.Algebra.IBPCert

/-- A bound for the degree of a numerator along some loop momenta. -/
structure PFact where
  /-- The substitution `k_a = Σ_b A a b k'_b`. -/
  A : Fin 3 → Fin 3 → ℤ
  /-- The weights of the new loop momenta. -/
  w : Fin 3 → ℕ
  /-- Whether the bound is an upper bound. -/
  up : Bool
  /-- The bound. -/
  N : ℕ

/-- The fact `f` holds for the numerator `P`. -/
@[expose] def PFact.Holds (f : PFact) (P : MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ m ∈ (gPhi f.A P).support,
    if f.up then Finsupp.weight (gWt f.w) m ≤ f.N else f.N ≤ Finsupp.weight (gWt f.w) m

/-- The weight that counts the covariances. -/
@[expose] def pCW : Fin 10 → ℕ := gTen (fun _ => 0) (fun _ _ => 1) 0

/-! ### Facts from the kernel checks -/

section Check

variable {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {sg : List ℤ → ℤ} {ν : List ℤ} {T : LinComb}
  {vs : List (ℕ × ℕ)}

theorem PFact.holds_of_eBound {f : PFact} (hw : ∀ a, f.w a < 8)
    (h : eBound (gAct L f.A) e sg ν T f.w f.up (if f.up then f.N + 1 else f.N) vs = true) :
    f.Holds (gE (gScal L e sg (gPow ν) T)) := by
  intro m hm
  rw [gPhi_gE, gPhi_gScal] at hm
  obtain ⟨n, hn, h1⟩ := gE_support f.w hm
  have h2 := eBound_sound hw h n hn
  rw [h1]
  cases hu : f.up <;> simp only [hu, eDrop, ite_true, ite_false, Bool.false_eq_true] at h2 ⊢
  · simpa using h2
  · exact Nat.lt_succ_iff.1 (by simpa using h2)

theorem weight_pCW (m : Fin 10 →₀ ℕ) :
    Finsupp.weight pCW m = m 3 + m 4 + m 5 + m 6 + m 7 + m 8 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_succ, pCW, gTen]
  ring

theorem weight_one (m : Fin 10 →₀ ℕ) : Finsupp.weight (gWt fun _ => 1) m =
    m 0 + m 1 + m 2 + 2 * Finsupp.weight pCW m := by
  rw [weight_pCW, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_succ, gWt, gTen]
  ring

/-- At most six covariances. -/
theorem cDeg_of_eSeven (h : eSeven L e sg ν T vs = true) :
    ∀ m ∈ (gE (gScal L e sg (gPow ν) T)).support, Finsupp.weight pCW m ≤ 6 := fun m hm => by
  have h1 := eSeven_sound h m hm
  have h2 := weight_one m
  omega

end Check

/-! ### Transfer -/

/-- A lower bound for the weights of all monomials. -/
@[expose] def GeWt (w : Fin 10 → ℕ) (n : ℕ) (P : MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ m ∈ P.support, n ≤ Finsupp.weight w m

section GeWt

variable {w : Fin 10 → ℕ} {n k : ℕ} {P Q : MvPolynomial (Fin 10) ℤ}

theorem GeWt.add (h : GeWt w n P) (h' : GeWt w n Q) : GeWt w n (P + Q) := fun m hm => by
  classical
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  exacts [h m hm, h' m hm]

theorem GeWt.mul (h : GeWt w n P) (h' : GeWt w k Q) : GeWt w (n + k) (P * Q) := fun m hm => by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q hm)
  rw [map_add]
  exact add_le_add (h a ha) (h' b hb)

theorem geWt_zero (w : Fin 10 → ℕ) (P : MvPolynomial (Fin 10) ℤ) : GeWt w 0 P :=
  fun _ _ => Nat.zero_le _

/-- A substitution whose values have at least the weights of the variables does not lower the
weight. -/
theorem aeval_support_ge {w w' : Fin 10 → ℕ} {f : Fin 10 → MvPolynomial (Fin 10) ℤ}
    (h : ∀ x, GeWt w' (w x) (f x)) {P : MvPolynomial (Fin 10) ℤ} {n : Fin 10 →₀ ℕ}
    (hn : n ∈ (aeval f P).support) :
    ∃ m ∈ P.support, Finsupp.weight w m ≤ Finsupp.weight w' n := by
  refine support_of_monomial (aeval f : _ →ₐ[ℤ] _).toRingHom.toAddMonoidHom
    (r := fun n m => Finsupp.weight w m ≤ Finsupp.weight w' n) (fun m c => ?_) hn
  have hp : ∀ x k, GeWt w' (k * w x) (f x ^ k) := fun x k => by
    induction k with
    | zero => rw [zero_mul]; exact geWt_zero _ _
    | succ k ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul (h x)
  have hs : ∀ s : Finset (Fin 10), GeWt w' (∑ x ∈ s, m x * w x) (∏ x ∈ s, f x ^ m x) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact geWt_zero _ _
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha]; exact (hp a _).mul ih
  have h1 : (aeval f (monomial m c) : MvPolynomial (Fin 10) ℤ) = C c * ∏ x, f x ^ m x := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]; rfl
  have h2 : Finsupp.weight w m = ∑ x, m x * w x := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  intro n hn
  rw [h2]
  have h3 := ((geWt_zero w' (C c)).mul (hs Finset.univ)) n (by rw [← h1]; exact hn)
  rwa [zero_add] at h3

end GeWt

/-- The product of two substitutions: first `A`, then `C`. -/
@[expose] def pMul (A C : Fin 3 → Fin 3 → ℤ) : Fin 3 → Fin 3 → ℤ := fun a => gActV (A a) C

theorem gPhi_comp (A C : Fin 3 → Fin 3 → ℤ) (P : MvPolynomial (Fin 10) ℤ) :
    gPhi C (gPhi A P) = gPhi (pMul A C) P := by
  have h : (gPhi C).comp (gPhi A) = gPhi (pMul A C) := by
    refine algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, gPhi_X, gPhi_X]
    refine (gTen_forall (p := fun x y => gPhi C y =
      gTen (fun a => gSv (pMul A C a)) (fun a b => gCv (pMul A C a) (pMul A C b)) (X 9) x)).2 ?_ x
    simp [gTen, gPhi_gSv, gPhi_gCv, gPhi_d, pMul]
  rw [← h]; rfl

private theorem weight_X (w : Fin 10 → ℕ) (x : Fin 10) :
    LeWt w (w x) (X x) ∧ GeWt w (w x) (X x) := by
  classical
  refine ⟨leWt_X x, fun m hm => ?_⟩
  rw [mem_support_iff, coeff_X] at hm
  have : Finsupp.single x 1 = m := by by_contra h0; exact hm (ite_eq_right h0)
  simp [← this, Finsupp.weight_single]

private theorem hom_S (v : Fin 3 → ℕ) (a : Fin 3) :
    LeWt (gWt v) (v a) (gVarS a) ∧ GeWt (gWt v) (v a) (gVarS a) := by
  have := weight_X (gWt v) (![0, 1, 2] a)
  revert this; fin_cases a <;> exact id

private theorem hom_C (v : Fin 3 → ℕ) (a b : Fin 3) :
    LeWt (gWt v) (v a + v b) (gVarC a b) ∧ GeWt (gWt v) (v a + v b) (gVarC a b) := by
  have := weight_X (gWt v)
    ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) a b)
  revert this; fin_cases a <;> fin_cases b <;> first | exact id | (rw [add_comm]; exact id)

private theorem leWt_sum {ι : Type*} {w : Fin 10 → ℕ} {n : ℕ} {f : ι → MvPolynomial (Fin 10) ℤ}
    {s : Finset ι} (h : ∀ i ∈ s, LeWt w n (f i)) : LeWt w n (∑ i ∈ s, f i) := fun m hm => by
  classical
  obtain ⟨i, hi, h'⟩ := Finset.mem_biUnion.1 (support_sum hm)
  exact h i hi m h'

private theorem geWt_sum {ι : Type*} {w : Fin 10 → ℕ} {n : ℕ} {f : ι → MvPolynomial (Fin 10) ℤ}
    {s : Finset ι} (h : ∀ i ∈ s, GeWt w n (f i)) : GeWt w n (∑ i ∈ s, f i) := fun m hm => by
  classical
  obtain ⟨i, hi, h'⟩ := Finset.mem_biUnion.1 (support_sum hm)
  exact h i hi m h'

private theorem leWt_scal {w : Fin 10 → ℕ} {n k : ℕ} {c : ℤ} {P : MvPolynomial (Fin 10) ℤ}
    (hP : LeWt w k P) (h : c = 0 ∨ k ≤ n) : LeWt w n (C c * P) := by
  rcases h with rfl | h
  · intro m hm; simp at hm
  · exact ((leWt_C c).mul hP).mono (by omega)

private theorem geWt_scal {w : Fin 10 → ℕ} {n k : ℕ} {c : ℤ} {P : MvPolynomial (Fin 10) ℤ}
    (hP : GeWt w k P) (h : c = 0 ∨ n ≤ k) : GeWt w n (C c * P) := by
  rcases h with rfl | h
  · intro m hm; simp at hm
  · intro m hm
    have := ((geWt_zero w (C c)).mul hP) m hm
    omega

private theorem gTen_rel {M N : Type*} {R : M → N → Prop} {s : Fin 3 → M} {s' : Fin 3 → N}
    {c : Fin 3 → Fin 3 → M} {c' : Fin 3 → Fin 3 → N} {z : M} {z' : N} (hs : ∀ a, R (s a) (s' a))
    (hc : ∀ a b, R (c a b) (c' a b)) (hz : R z z') (x : Fin 10) :
    R (gTen s c z x) (gTen s' c' z' x) := by
  fin_cases x
  exacts [hs 0, hs 1, hs 2, hc 0 0, hc 0 1, hc 0 2, hc 1 1, hc 1 2, hc 2 2, hz]

private theorem leWt_d (v : Fin 3 → ℕ) : LeWt (gWt v) 0 (X 9) := leWt_X 9

private theorem leWt_d' : LeWt pCW 0 (X 9) := leWt_X 9

section Transfer

variable {C' : Fin 3 → Fin 3 → ℤ} {v w : Fin 3 → ℕ}

private theorem coef_le (h : ∀ a r, C' a r = 0 ∨ v r ≤ w a) (a b r s : Fin 3) :
    C' a r * C' b s = 0 ∨ v r + v s ≤ w a + w b := by
  rcases h a r with h1 | h1
  · left; rw [h1, zero_mul]
  rcases h b s with h2 | h2
  · left; rw [h2, mul_zero]
  · right; omega

private theorem coef_ge (h : ∀ a r, C' a r = 0 ∨ w a ≤ v r) (a b r s : Fin 3) :
    C' a r * C' b s = 0 ∨ w a + w b ≤ v r + v s := by
  rcases h a r with h1 | h1
  · left; rw [h1, zero_mul]
  rcases h b s with h2 | h2
  · left; rw [h2, mul_zero]
  · right; omega

/-- **Upper bounds after a substitution.** -/
theorem weight_le_of_gPhi (h : ∀ a r, C' a r = 0 ∨ v r ≤ w a) {P : MvPolynomial (Fin 10) ℤ} {N : ℕ}
    (hP : ∀ m ∈ P.support, Finsupp.weight (gWt w) m ≤ N) :
    ∀ m ∈ (gPhi C' P).support, Finsupp.weight (gWt v) m ≤ N := fun m hm => by
  have hS : ∀ a, LeWt (gWt v) (w a) (gSv (C' a)) := fun a =>
    leWt_sum fun r _ => leWt_scal (hom_S v r).1 (h a r)
  have hC : ∀ a b, LeWt (gWt v) (w a + w b) (gCv (C' a) (C' b)) := fun a b =>
    leWt_sum fun r _ => leWt_sum fun s _ => by
      rw [← C_mul]; exact leWt_scal (hom_C v r s).1 (coef_le h a b r s)
  obtain ⟨n, hn, h1⟩ := aeval_support (w := gWt w) (w' := gWt v)
    (gTen_rel (R := fun k y => LeWt (gWt v) k y) hS hC (leWt_d v)) hm
  exact h1.trans (hP n hn)

/-- **Lower bounds after a substitution.** -/
theorem le_weight_of_gPhi (h : ∀ a r, C' a r = 0 ∨ w a ≤ v r) {P : MvPolynomial (Fin 10) ℤ} {N : ℕ}
    (hP : ∀ m ∈ P.support, N ≤ Finsupp.weight (gWt w) m) :
    ∀ m ∈ (gPhi C' P).support, N ≤ Finsupp.weight (gWt v) m := fun m hm => by
  have hS : ∀ a, GeWt (gWt v) (w a) (gSv (C' a)) := fun a =>
    geWt_sum fun r _ => geWt_scal (hom_S v r).2 (h a r)
  have hC : ∀ a b, GeWt (gWt v) (w a + w b) (gCv (C' a) (C' b)) := fun a b =>
    geWt_sum fun r _ => geWt_sum fun s _ => by
      rw [← C_mul]; exact geWt_scal (hom_C v r s).2 (coef_ge h a b r s)
  obtain ⟨n, hn, h1⟩ := aeval_support_ge (w := gWt w) (w' := gWt v)
    (gTen_rel (R := fun k y => GeWt (gWt v) k y) hS hC (geWt_zero _ _)) hm
  exact (hP n hn).trans h1

/-- The number of covariances does not change. -/
theorem cDeg_gPhi {P : MvPolynomial (Fin 10) ℤ} {N : ℕ}
    (hP : ∀ m ∈ P.support, Finsupp.weight pCW m ≤ N) :
    ∀ m ∈ (gPhi C' P).support, Finsupp.weight pCW m ≤ N := fun m hm => by
  have hS : ∀ a, LeWt pCW 0 (gSv (C' a)) := fun a => leWt_sum fun r _ =>
    leWt_scal (k := 0) (by have := leWt_X (w := pCW) (![0, 1, 2] r)
                           revert this; fin_cases r <;> exact id) (Or.inr le_rfl)
  have hC : ∀ a b, LeWt pCW 1 (gCv (C' a) (C' b)) := fun a b =>
    leWt_sum fun r _ => leWt_sum fun s _ => by
      rw [← C_mul]
      refine leWt_scal (k := 1) ?_ (Or.inr le_rfl)
      have := leWt_X (w := pCW)
        ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) r s)
      revert this; fin_cases r <;> fin_cases s <;> exact id
  obtain ⟨n, hn, h1⟩ := aeval_support (w := pCW) (w' := pCW)
    (gTen_rel (R := fun k y => LeWt pCW k y) hS hC leWt_d') hm
  exact h1.trans (hP n hn)

/-- The weight that counts the covariances inside the group `J` of loop momenta. -/
@[expose] def pBW (J : Fin 3 → Bool) : Fin 10 → ℕ :=
  gTen (fun _ => 0) (fun a b => if J a && J b then 1 else 0) 0

private theorem hom_B (I : Fin 3 → Bool) (r s : Fin 3) :
    LeWt (pBW I) (if I r && I s then 1 else 0) (gVarC r s) ∧
      GeWt (pBW I) (if I r && I s then 1 else 0) (gVarC r s) := by
  have := weight_X (pBW I)
    ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) r s)
  revert this
  fin_cases r <;> fin_cases s <;> first | exact id | (rw [Bool.and_comm]; exact id)

/-- **Leading parts after a substitution** which respects the group of loop momenta. -/
theorem component_gPhi {J I : Fin 3 → Bool} (h : ∀ a r, C' a r = 0 ∨ J a = I r)
    (n : ℕ) (P : MvPolynomial (Fin 10) ℤ) :
    weightedHomogeneousComponent (pBW I) n (gPhi C' P) =
      gPhi C' (weightedHomogeneousComponent (pBW J) n P) := by
  classical
  have hS : ∀ a, LeWt (pBW I) 0 (gSv (C' a)) := fun a => leWt_sum fun r _ =>
    leWt_scal (k := 0) (by have := leWt_X (w := pBW I) (![0, 1, 2] r)
                           revert this; fin_cases r <;> exact id) (Or.inr le_rfl)
  have hab : ∀ a b r s, C' a r * C' b s = 0 ∨
      (if I r && I s then 1 else 0) = if J a && J b then 1 else 0 := fun a b r s => by
    rcases h a r with h1 | h1
    · left; rw [h1, zero_mul]
    rcases h b s with h2 | h2
    · left; rw [h2, mul_zero]
    · right; rw [h1, h2]
  have hC : ∀ a b, LeWt (pBW I) (if J a && J b then 1 else 0) (gCv (C' a) (C' b)) := fun a b =>
    leWt_sum fun r _ => leWt_sum fun s _ => by
      rw [← C_mul]; exact leWt_scal (hom_B I r s).1 ((hab a b r s).imp_right le_of_eq)
  have hC' : ∀ a b, GeWt (pBW I) (if J a && J b then 1 else 0) (gCv (C' a) (C' b)) := fun a b =>
    geWt_sum fun r _ => geWt_sum fun s _ => by
      rw [← C_mul]; exact geWt_scal (hom_B I r s).2 ((hab a b r s).imp_right ge_of_eq)
  have key : ∀ (Q : MvPolynomial (Fin 10) ℤ), ∀ m ∈ (gPhi C' Q).support,
      (∃ q ∈ Q.support, Finsupp.weight (pBW I) m ≤ Finsupp.weight (pBW J) q) ∧
        ∃ q ∈ Q.support, Finsupp.weight (pBW J) q ≤ Finsupp.weight (pBW I) m := fun Q m hm =>
    ⟨aeval_support (w := pBW J) (w' := pBW I)
      (gTen_rel (R := fun k y => LeWt (pBW I) k y) hS hC (leWt_X 9)) hm,
      aeval_support_ge (w := pBW J) (w' := pBW I)
      (gTen_rel (R := fun k y => GeWt (pBW I) k y) (fun _ => geWt_zero _ _) hC'
        (geWt_zero _ _)) hm⟩
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial u a =>
    have hu : ∀ m ∈ (gPhi C' (monomial u a)).support,
        Finsupp.weight (pBW I) m = Finsupp.weight (pBW J) u := fun m hm => by
      obtain ⟨⟨q, hq, h1⟩, q', hq', h2⟩ := key _ m hm
      rw [Finset.mem_singleton.1 (support_monomial_subset hq)] at h1
      rw [Finset.mem_singleton.1 (support_monomial_subset hq')] at h2
      omega
    have e1 : weightedHomogeneousComponent (pBW J) n (monomial u a) =
        if Finsupp.weight (pBW J) u = n then monomial u a else 0 := by
      ext m
      rw [coeff_weightedHomogeneousComponent,
        apply_ite (fun q : MvPolynomial (Fin 10) ℤ => q.coeff m), coeff_monomial]
      by_cases hm : u = m
      · simp [← hm]
      · simp [hm]
    rw [e1]
    ext m
    rw [coeff_weightedHomogeneousComponent, apply_ite (gPhi C'), map_zero,
      apply_ite (fun q : MvPolynomial (Fin 10) ℤ => q.coeff m)]
    by_cases hm : m ∈ (gPhi C' (monomial u a)).support
    · rw [hu m hm]; simp
    · rw [notMem_support_iff.1 hm]; simp

end Transfer

/-- An upper fact in the momenta `f.A * C'`. -/
theorem PFact.le_of_holds {f : PFact} {P : MvPolynomial (Fin 10) ℤ} (hf : f.Holds P)
    (hu : f.up = true) {C' : Fin 3 → Fin 3 → ℤ} {v : Fin 3 → ℕ}
    (h : ∀ a r, C' a r = 0 ∨ v r ≤ f.w a) :
    ∀ m ∈ (gPhi (pMul f.A C') P).support, Finsupp.weight (gWt v) m ≤ f.N := by
  rw [← gPhi_comp]
  exact weight_le_of_gPhi h fun m hm => by simpa [hu] using hf m hm

/-- A lower fact in the momenta `f.A * C'`. -/
theorem PFact.ge_of_holds {f : PFact} {P : MvPolynomial (Fin 10) ℤ} (hf : f.Holds P)
    (hu : f.up = false) {C' : Fin 3 → Fin 3 → ℤ} {v : Fin 3 → ℕ}
    (h : ∀ a r, C' a r = 0 ∨ f.w a ≤ v r) :
    ∀ m ∈ (gPhi (pMul f.A C') P).support, f.N ≤ Finsupp.weight (gWt v) m := by
  rw [← gPhi_comp]
  exact le_weight_of_gPhi h fun m hm => by simpa [hu] using hf m hm

end QED.ThreeLoopE.SetEPC
