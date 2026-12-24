/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussRunSound
import QED.ChainProof.SetDDomPolySound
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The expansion of the integrand in the scalar products

The checks `eBound` and the first half of the checks `eTop`, `eSeven` of `SetEGaussRun.lean` give
bounds for the weights of the integrand `gScal`, and the part of the top weight. This file is
independent of the family.
-/

public section

namespace QED.ThreeLoopE.SetEGauss

open MvPolynomial QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ChainProof.SetDModel

/-! ### Recording the weight -/

/-- A variable multiplied by the recorded weight. -/
@[expose] noncomputable def eRec (ω : Fin 3 → ℕ) : MvPolynomial (Fin 10) ℤ →ₐ[ℤ] ERing :=
  aeval fun x => X x.castSucc * X 10 ^ gWt ω x

/-- Forget the recorded weight. -/
@[expose] noncomputable def eFor : ERing →ₐ[ℤ] MvPolynomial (Fin 10) ℤ :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin 10) ℤ) X 1)

/-- The exponents of a monomial with its weight. -/
noncomputable def eEmb (ω : Fin 3 → ℕ) (m : Fin 10 →₀ ℕ) : Fin 11 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ => ℕ) m (Finsupp.weight (gWt ω) m))

theorem eEmb_castSucc (ω : Fin 3 → ℕ) (m : Fin 10 →₀ ℕ) (x : Fin 10) :
    eEmb ω m x.castSucc = m x := by simp [eEmb]

theorem eEmb_last (ω : Fin 3 → ℕ) (m : Fin 10 →₀ ℕ) :
    eEmb ω m 10 = Finsupp.weight (gWt ω) m := by
  rw [show (10 : Fin 11) = Fin.last 10 from rfl]
  exact Fin.snoc_last (α := fun _ => ℕ) (Finsupp.weight (gWt ω) m) (fun x => m x)

theorem weight_eq (ω : Fin 3 → ℕ) (m : Fin 10 →₀ ℕ) :
    Finsupp.weight (gWt ω) m = ∑ x, m x * gWt ω x := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; rfl

theorem eRec_monomial (ω : Fin 3 → ℕ) (m : Fin 10 →₀ ℕ) (c : ℤ) :
    eRec ω (monomial m c) = monomial (eEmb ω m) c := by
  rw [eRec, aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_castSucc (n := 10)]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    eEmb_castSucc]
  rw [show (Fin.last 10) = (10 : Fin 11) from rfl, eEmb_last, weight_eq]
  simp only [mul_comm (gWt ω _)]
  rfl

theorem eEmb_injective (ω : Fin 3 → ℕ) : Function.Injective (eEmb ω) := fun m n h => by
  ext x; rw [← eEmb_castSucc ω m, h, eEmb_castSucc]

theorem coeff_eRec (ω : Fin 3 → ℕ) (P : MvPolynomial (Fin 10) ℤ) (m : Fin 10 →₀ ℕ) :
    (eRec ω P).coeff (eEmb ω m) = P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [eRec_monomial, coeff_monomial, coeff_monomial]; simp only [(eEmb_injective ω).eq_iff]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq]

/-! ### The packed integrand -/

theorem eVal_eOne (m : ℕ) (c : ℤ) : eVal (eOne m c) = (c : ERing) * eMono m := by
  unfold eOne
  cases h : intIsZero c
  · simp
  · rw [eq_zero_of_intIsZero h]; simp

private theorem digit_top : ∀ w < 16, ∀ j < 11, domDigit j (w * domVar 10) =
    if j = 10 then w else 0 := by decide +kernel

private theorem small_top : ∀ w < 16, domSmall (w * domVar 10) = true := by decide +kernel

theorem eMono_var (k : Fin 11) : eMono (domVar k) = X k := domMono_var k

theorem eMono_eVar (x : Fin 11) {w : ℕ} (hw : w < 16) : eMono (eVar x w) = X x * X 10 ^ w := by
  have h : eMono (w * domVar 10) = X 10 ^ w := by
    rw [eMono, Finset.prod_eq_single 10]
    · rw [digit_top w hw _ (by decide)]; simp
    · intro j _ hj
      rw [digit_top w hw _ j.2]
      have h : (j : ℕ) ≠ 10 := fun h => hj (Fin.ext h)
      simp [h]
    · simp
  exact (eMono_add (domVar_small x x.2) (small_top w hw)).trans (by rw [h, eMono_var])

theorem domSum_eVal (n : ℕ) (l : List DomPoly) : eVal (domSum n l) = (l.map eVal).sum := by
  have h : ∀ p, eVal p = domToPoly p := fun p => by
    induction p with
    | nil => rfl
    | cons s p ih => rw [eVal_cons, domToPoly_cons, ih]; rfl
  rw [h, domToPoly_sum]; exact congrArg List.sum (List.map_congr_left fun p _ => (h p).symm)

/-- The packed form of `Dᵢ`. -/
theorem eVal_eDen (v : Fin 3 → ℤ) (e : ℤ) {ω : Fin 3 → ℕ} (hω : ∀ a, ω a < 8) :
    eVal (eDen v e ω) = eRec ω (gCv v v - 2 * C e * gSv v) := by
  have h2 : ∀ a b, ω a + ω b < 16 := fun a b => by have := hω a; have := hω b; omega
  have h1 : ∀ a, ω a < 16 := fun a => by have := hω a; omega
  have hC : ∀ n : ℤ, eRec ω (C n) = (n : ERing) := fun n => (eRec ω).commutes n
  have hX : ∀ x : Fin 10, eRec ω (X x) = X x.castSucc * X 10 ^ gWt ω x := fun x => aeval_X _ _
  have m0 := eMono_eVar 0 (h1 0)
  have m1 := eMono_eVar 1 (h1 1)
  have m2 := eMono_eVar 2 (h1 2)
  have m3 := eMono_eVar 3 (h2 0 0)
  have m4 := eMono_eVar 4 (h2 0 1)
  have m5 := eMono_eVar 5 (h2 0 2)
  have m6 := eMono_eVar 6 (h2 1 1)
  have m7 := eMono_eVar 7 (h2 1 2)
  have m8 := eMono_eVar 8 (h2 2 2)
  have x0 := hX 0
  have x1 := hX 1
  have x2 := hX 2
  have x3 := hX 3
  have x4 := hX 4
  have x5 := hX 5
  have x6 := hX 6
  have x7 := hX 7
  have x8 := hX 8
  rw [eDen, domSum_eVal]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eVal_eOne]
  erw [m0, m1, m2, m3, m4, m5, m6, m7, m8]
  simp only [gCv, gSv, gVarC, gVarS, Fin.sum_univ_three, map_sub, map_mul, map_add, hC]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_ofNat]
  erw [x0, x1, x2, x3, x4, x5, x6, x7, x8]
  simp only [gWt, gTen]
  push_cast
  ring

/-! ### The labels -/

/-- A polynomial in `d`. -/
@[expose] noncomputable def eDimP (p : Poly) : ERing := p.foldr (fun a q => (a : ERing) + X 9 * q) 0

theorem eRec_gDim (ω : Fin 3 → ℕ) (p : Poly) : eRec ω (gDim p) = eDimP p := by
  induction p with
  | nil => exact map_zero _
  | cons a p ih =>
    have h : gDim (a :: p) = C a + X 9 * gDim p := rfl
    have hC : eRec ω (C a) = (a : ERing) := (eRec ω).commutes a
    have hX : eRec ω (X 9) = X (Fin.castSucc 9) * X 10 ^ gWt ω 9 := aeval_X _ _
    rw [h, map_add, map_mul, hC, hX, ih, show gWt ω 9 = 0 from rfl, pow_zero, mul_one]; rfl

theorem digit_d : ∀ j < 32, ∀ k < 11, domDigit k (j * domVar 9) =
    if k = 9 then j else 0 := by decide +kernel

theorem eMono_d {j : ℕ} (hj : j < 32) : eMono (j * domVar 9) = X 9 ^ j := by
  rw [eMono, Finset.prod_eq_single 9]
  · rw [digit_d j hj _ (by decide)]; simp
  · intro k _ hk
    rw [digit_d j hj _ k.2]
    have h : (k : ℕ) ≠ 9 := fun h => hk (Fin.ext h)
    simp [h]
  · simp

theorem small_d : ∀ j < 16, domSmall (j * domVar 9) = true := by decide +kernel

theorem eCo_mem {sg : ℤ} : ∀ {p : Poly} {j : ℕ}, j + p.length ≤ 16 →
    ∀ t ∈ eCo sg (j * domVar 9) p, ∃ i < 16, t.1 = i * domVar 9
  | [], _, _ => by simp [eCo]
  | a :: p, j, h => by
    rw [List.length_cons] at h
    have h1 : Nat.add (j * domVar 9) (domVar 9) = (j + 1) * domVar 9 := (Nat.succ_mul _ _).symm
    intro t ht
    have ih := eCo_mem (sg := sg) (p := p) (j := j + 1) (by omega) t
    rw [eCo, h1] at ht
    cases ha : intIsZero a <;> rw [ha] at ht
    · rcases List.mem_cons.1 ht with rfl | ht
      exacts [⟨j, by omega, rfl⟩, ih ht]
    · exact ih ht

theorem eVal_eCo {sg : ℤ} : ∀ {p : Poly} {j : ℕ}, j + p.length ≤ 16 →
    eVal (eCo sg (j * domVar 9) p) = (sg : ERing) * X 9 ^ j * eDimP p
  | [], _, _ => by simp [eCo, eDimP]
  | a :: p, j, h => by
    rw [List.length_cons] at h
    have h1 : Nat.add (j * domVar 9) (domVar 9) = (j + 1) * domVar 9 := (Nat.succ_mul _ _).symm
    have ih := eVal_eCo (sg := sg) (p := p) (j := j + 1) (by omega)
    have h2 : eDimP (a :: p) = (a : ERing) + X 9 * eDimP p := rfl
    rw [eCo, h1, h2]
    cases ha : intIsZero a
    · have hc : ((Int.mul sg a : ℤ) : ERing) = sg * a := Int.cast_mul _ _
      rw [Bool.cond_false, eVal_cons, ih, eMono_d (by omega), hc]; ring
    · rw [Bool.cond_true, ih, eq_zero_of_intIsZero ha]; push_cast; ring

theorem eKey_digit : ∀ {l : ℕ} {ν t : List ℤ}, eKeyOk l ν t = true → ∀ k,
    domDigit k (eKey ν t) = if k < l then (ν.getD k 0 - t.getD k 0).toNat else 0
  | 0, [], [], _, k => by simp [eKey, domDigit_eq]
  | 0, [], _ :: _, h, _ => by simp [eKeyOk] at h
  | 0, _ :: _, [], h, _ => by simp [eKeyOk] at h
  | 0, _ :: _, _ :: _, h, _ => by simp [eKeyOk] at h
  | _ + 1, [], [], h, _ => by simp [eKeyOk] at h
  | _ + 1, [], _ :: _, h, _ => by simp [eKeyOk] at h
  | _ + 1, _ :: _, [], h, _ => by simp [eKeyOk] at h
  | l + 1, n :: ν, t :: ts, h, k => by
    rw [eKeyOk, Bool.and_eq_true] at h
    have h1 : (n - t).toNat < 32 := Nat.le_of_ble_eq_true h.1
    have h2 : eKey (n :: ν) (t :: ts) = (n - t).toNat + 32 * eKey ν ts := rfl
    rw [h2]
    cases k with
    | zero => rw [domDigit_zero]; simp; omega
    | succ k =>
      rw [domDigit_succ, show ((n - t).toNat + 32 * eKey ν ts) / 32 = eKey ν ts by omega,
        eKey_digit h.2 k]
      simp

/-- The substitution of the packed `Dᵢ` for the first nine letters. -/
noncomputable def eSub (D : List DomPoly) : ERing →ₐ[ℤ] ERing :=
  aeval fun k => if k.val < 9 then eVal (D.getD k []) else X k

theorem eDens_getD (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) {ω : Fin 3 → ℕ} (hω : ∀ a, ω a < 8)
    (i : Fin 9) : eVal ((eDens L e ω).getD i []) = eRec ω (gDen L e i) := by
  have h : (eDens L e ω).getD i [] = eDen (L i) (e i) ω := by simp [eDens]
  rw [h, eVal_eDen _ _ hω, gDen]

theorem eSub_label (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) {ω : Fin 3 → ℕ} (hω : ∀ a, ω a < 8)
    {ν t : List ℤ} (h : eKeyOk 9 ν t = true) :
    eSub (eDens L e ω) (eMono (eKey ν t)) = eRec ω (gDenPow L e (gPow ν t)) := by
  have h9 : domDigit 9 (eKey ν t) = 0 := by rw [eKey_digit h]; simp
  have h10 : domDigit 10 (eKey ν t) = 0 := by rw [eKey_digit h]; simp
  rw [eMono, map_prod, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, gDenPow, map_prod]
  have h1 : ∀ i : Fin 9, eSub (eDens L e ω) (X i.castSucc.castSucc ^
      domDigit i.castSucc.castSucc (eKey ν t)) = eRec ω (gDen L e i ^ gPow ν t i) := fun i => by
    have hi : ((i.castSucc.castSucc : Fin 11) : ℕ) = i := rfl
    rw [map_pow, map_pow, eSub, aeval_X, hi, ite_eq_left i.2, eDens_getD L e hω, eKey_digit h,
      ite_eq_left i.2]; rfl
  rw [Finset.prod_congr rfl fun i _ => h1 i]
  change _ * eSub _ (X 9 ^ domDigit 9 (eKey ν t)) * eSub _ (X 10 ^ domDigit 10 (eKey ν t)) = _
  rw [h9, h10]; simp

theorem eSub_dimP (D : List DomPoly) (p : Poly) : eSub D (eDimP p) = eDimP p := by
  induction p with
  | nil => exact map_zero _
  | cons a p ih =>
    have h : eDimP (a :: p) = (a : ERing) + X 9 * eDimP p := rfl
    have hX : eSub D (X 9) = X 9 := by rw [eSub, aeval_X]; rfl
    rw [h, map_add, map_mul, ih, hX, map_intCast]

theorem eMatOk_spec {ν : List ℤ} {T : LinComb} (h : eMatOk ν T = true) :
    ∀ t ∈ T, eKeyOk 9 ν t.1 = true ∧ t.2.length < 16 := fun t ht => by
  have := List.all_eq_true.1 h t ht
  rw [Bool.and_eq_true] at this
  exact ⟨this.1, Nat.le_of_ble_eq_true this.2⟩

/-- **The labels.** -/
theorem eSub_eMat (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) {ω : Fin 3 → ℕ} (hω : ∀ a, ω a < 8)
    (sg : List ℤ → ℤ) {ν : List ℤ} {T : LinComb} (h : eMatOk ν T = true) :
    eSub (eDens L e ω) (eMVal (eMat sg ν T)) = eRec ω (gScal L e sg (gPow ν) T) := by
  have h' := eMatOk_spec h
  rw [eMVal, gScal, eMat, List.map_map, map_list_sum, map_list_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have h1 := eVal_eCo (sg := sg t.1) (p := t.2) (j := 0) (by have := (h' t ht).2; omega)
  rw [zero_mul] at h1
  have hC : eRec ω (C (sg t.1)) = (sg t.1 : ERing) := (eRec ω).commutes _
  simp only [Function.comp_apply, map_mul]
  rw [eSub_label L e hω (h' t ht).1, h1, map_mul, map_mul, eSub_dimP, hC, eRec_gDim, map_intCast,
    pow_zero, map_one]
  ring

/-! ### The dropped terms -/

/-- The polynomials all of whose monomials have a dropped weight. -/
def eLowS (up : Bool) (T rem : ℕ) : AddSubgroup ERing where
  carrier := {P | ∀ m ∈ P.support, eDrop up T rem (m 10) = true}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb m hm => by
    classical
    rcases Finset.mem_union.1 (support_add hm) with hm | hm
    exacts [ha m hm, hb m hm]
  neg_mem' := fun {a} ha m hm => ha m (by rwa [support_neg] at hm)

theorem eDrop_add {up : Bool} {T rem r a b : ℕ} (h : eDrop up T (rem + r) a = true) (hb : b ≤ r) :
    eDrop up T rem (a + b) = true := by
  cases up
  · have h1 : T ≤ a := Nat.le_of_ble_eq_true h
    exact Nat.ble_eq_true_of_le (h1.trans (Nat.le_add_right _ _))
  · have h1 : a + (rem + r) < T := Nat.le_of_ble_eq_true h
    exact Nat.ble_eq_true_of_le (show a + b + rem < T by omega)

theorem eLowS_mul {up : Bool} {T rem r : ℕ} {P Q : ERing} (hP : P ∈ eLowS up T (rem + r))
    (hQ : ∀ m ∈ Q.support, m 10 ≤ r) : Q * P ∈ eLowS up T rem := fun m hm => by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul Q P hm)
  rw [Finsupp.add_apply, add_comm]
  exact eDrop_add (hP b hb) (hQ a ha)

/-- The monomials of a packed polynomial are in the list. -/
theorem eVal_support : ∀ {p : DomPoly} {m : Fin 11 →₀ ℕ}, m ∈ (eVal p).support →
    ∃ t ∈ p, m = eExp t.1
  | [], m, h => by simp at h
  | t :: p, m, h => by
    classical
    rw [eVal_cons] at h
    rcases Finset.mem_union.1 (support_add h) with h | h
    · refine ⟨t, List.mem_cons_self, ?_⟩
      rw [eMono_eq, ← map_intCast (C : ℤ →+* ERing), C_mul_monomial, mul_one] at h
      exact Finset.mem_singleton.1 (support_monomial_subset h)
    · obtain ⟨u, hu, h⟩ := eVal_support h
      exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

theorem eMul_val {keep : ℕ → Bool} {S : AddSubgroup ERing}
    (hS : ∀ m (c : ℤ), keep m = false → (c : ERing) * eMono m ∈ S) {D p : DomPoly}
    (hD : ∀ t ∈ D, domSmall t.1 = true) (hp : ∀ t ∈ p, domSmall t.1 = true) :
    eVal D * eVal p - eVal (eMul keep D p) ∈ S := by
  rw [eMul, eVal_tree, List.map_map]
  induction D with
  | nil => simp
  | cons t D ih =>
    have h1 := S.add_mem (eShift_val hS (c := t.2) (hD t List.mem_cons_self) hp)
      (ih fun u hu => hD u (List.mem_cons_of_mem _ hu))
    rw [eVal_cons, List.map_cons, List.sum_cons]
    convert h1 using 1
    simp only [Function.comp_apply]; ring

theorem eKeep_low {up : Bool} {T rem m : ℕ} (c : ℤ) (h : eKeep up T rem m = false) :
    (c : ERing) * eMono m ∈ eLowS up T rem := fun n hn => by
  rw [eMono_eq, ← map_intCast (C : ℤ →+* ERing), C_mul_monomial, mul_one] at hn
  rw [Finset.mem_singleton.1 (support_monomial_subset hn), eExp_apply]
  unfold eKeep at h
  cases h1 : eDrop up T rem (domDigit 10 m)
  · rw [h1] at h; cases h
  · exact h1

/-- **The expansion of the integrand**, up to monomials of a dropped weight. -/
theorem eExpand_sound (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) {ω : Fin 3 → ℕ}
    (hω : ∀ a, ω a < 8) (sg : List ℤ → ℤ) {ν : List ℤ} {T : LinComb} (hT : eMatOk ν T = true)
    {vs : List (ℕ × ℕ)} (hD : eDensOk (eDens L e ω) vs = true) {up : Bool} {N : ℕ} {R : DomPoly}
    (h : eExpand (eDens L e ω) up N vs (eMat sg ν T) = some R) :
    eRec ω (gScal L e sg (gPow ν) T) - eVal R ∈ eLowS up N 0 := by
  rw [eDensOk, Bool.and_eq_true] at hD
  obtain ⟨hD1, hD2⟩ := hD
  have hvs : ∀ p ∈ vs, p.1 < 9 ∧ ∀ t ∈ (eDens L e ω).getD p.1 [], domDigit 10 t.1 ≤ p.2 :=
    fun p hp => by
      have := List.all_eq_true.1 hD2 p hp
      rw [Bool.and_eq_true] at this
      exact ⟨Nat.le_of_ble_eq_true this.1, fun t ht =>
        Nat.le_of_ble_eq_true (List.all_eq_true.1 this.2 t ht)⟩
  have hsm : ∀ v, ∀ t ∈ (eDens L e ω).getD v [], domSmall t.1 = true := fun v t ht => by
    by_cases hv : v < (eDens L e ω).length
    · rw [List.getD_eq_getElem _ _ hv] at ht
      exact List.all_eq_true.1 (List.all_eq_true.1 hD1 _ (List.getElem_mem hv)) t ht
    · rw [List.getD_eq_default _ _ (not_lt.1 hv)] at ht; cases ht
  rw [← eSub_eMat L e hω sg hT]
  refine eRun_sound (V := ERing) (val := AddMonoidHom.id _)
    (Ev := (eSub (eDens L e ω)).toRingHom.toAddMonoidHom) (S := eLowS up N)
    (A := fun v => AddMonoidHom.mulLeft (eVal ((eDens L e ω).getD v [])))
    (good := fun c => ∃ sg p, p.length < 16 ∧ c = eCo sg 0 p) ?_ (fun rem m c hk => eKeep_low c hk)
    300 vs 0 _ R ?_ ?_ ?_ ?_ h
  · rintro _ ⟨sg, p, hp, rfl⟩
    have h1 := eVal_eCo (sg := sg) (p := p) (j := 0) (by omega)
    have h2 := eCo_mem (sg := sg) (p := p) (j := 0) (by omega)
    rw [zero_mul] at h1 h2
    refine ⟨?_, fun t ht => ?_⟩
    · change eSub _ _ = eVal _
      rw [h1, map_mul, eSub_dimP, map_mul, map_intCast, pow_zero, map_one]
    · obtain ⟨i, hi, h⟩ := h2 t ht
      rw [h]; exact small_d i hi
  · intro p _ rem b hb
    exact eMul_val (fun m c => eKeep_low c) (hsm p.1) (eSmall_spec hb)
  · intro p hp rem y hy
    refine eLowS_mul hy fun m hm => ?_
    obtain ⟨t, ht, rfl⟩ := eVal_support hm
    exact (hvs p hp).2 t ht
  · intro p hp
    have h9 := (hvs p hp).1
    refine ⟨by omega, fun P => ?_⟩
    change eSub _ (_ * P) = eVal _ * eSub _ P
    rw [map_mul, eSub, aeval_X, ite_eq_left h9]
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨sg u.1, u.2, (eMatOk_spec hT u hu).2, rfl⟩

/-- **Bounds for the weights of the integrand.** -/
theorem eBound_sound {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {ω : Fin 3 → ℕ}
    (hω : ∀ a, ω a < 8) {sg : List ℤ → ℤ} {ν : List ℤ} {T : LinComb} {vs : List (ℕ × ℕ)}
    {up : Bool} {N : ℕ} (h : eBound L e sg ν T ω up N vs = true) :
    ∀ m ∈ (gScal L e sg (gPow ν) T).support,
      eDrop up N 0 (Finsupp.weight (gWt ω) m) = true := by
  simp only [eBound, Bool.and_eq_true] at h
  obtain ⟨hT, hD, h⟩ := h
  split at h
  · rename_i hR
    have h1 := eExpand_sound L e hω sg hT hD hR
    rw [eVal_nil, sub_zero] at h1
    intro m hm
    rw [← eEmb_last]
    refine h1 _ ?_
    rw [mem_support_iff, coeff_eRec]; exact mem_support_iff.1 hm
  · cases h

/-! ### The part of the top weight -/

/-- The exponents of a packed monomial without the recorded weight. -/
@[expose] noncomputable def eExpF (n : ℕ) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => domDigit x n

theorem eExpF_apply (n : ℕ) (x : Fin 10) : eExpF n x = domDigit x n := rfl

theorem eFor_eMono (n : ℕ) : eFor (eMono n) = monomial (eExpF n) 1 := by
  rw [eMono, map_prod, Fin.prod_univ_castSucc (n := 10), monomial_eq,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, C_1, one_mul]
  have h1 : eFor (X (Fin.last 10) ^ domDigit (Fin.last 10 : Fin 11) n) = 1 := by
    rw [map_pow, eFor, aeval_X, Fin.snoc_last, one_pow]
  have h2 : ∀ x : Fin 10, eFor (X x.castSucc ^ domDigit (x.castSucc : Fin 11) n) =
      X x ^ eExpF n x := fun x => by
    rw [map_pow, eFor, aeval_X, Fin.snoc_castSucc]; rfl
  rw [h1, mul_one]
  exact Finset.prod_congr rfl fun x _ => h2 x

theorem eFor_support : ∀ {p : DomPoly} {m : Fin 10 →₀ ℕ}, m ∈ (eFor (eVal p)).support →
    ∃ t ∈ p, m = eExpF t.1
  | [], m, h => by simp at h
  | t :: p, m, h => by
    classical
    rw [eVal_cons, map_add, map_mul, map_intCast, eFor_eMono] at h
    rcases Finset.mem_union.1 (support_add h) with h | h
    · refine ⟨t, List.mem_cons_self, ?_⟩
      rw [← map_intCast (C : ℤ →+* MvPolynomial (Fin 10) ℤ), C_mul_monomial, mul_one] at h
      exact Finset.mem_singleton.1 (support_monomial_subset h)
    · obtain ⟨u, hu, h⟩ := eFor_support h
      exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

theorem eExpF_weight {ω : Fin 3 → ℕ} {N : ℕ} {R : DomPoly} (h : eWtOk ω N R = true) :
    ∀ t ∈ R, domDigit 10 t.1 = N ∧ Finsupp.weight (gWt ω) (eExpF t.1) = N := fun t ht => by
  have h1 := List.all_eq_true.1 h t ht
  rw [Bool.and_eq_true] at h1
  refine ⟨Nat.eq_of_beq_eq_true h1.1, ?_⟩
  rw [weight_eq]
  refine Eq.trans ?_ (Nat.eq_of_beq_eq_true h1.2).symm
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, gWt, gTen, eExpF]
  simp
  ring

/-- A packed polynomial with correct recorded weights. -/
theorem eWtOk_spec {ω : Fin 3 → ℕ} {N : ℕ} {R : DomPoly} (h : eWtOk ω N R = true) :
    eRec ω (eFor (eVal R)) = eVal R ∧
      ∀ m ∈ (eFor (eVal R)).support, Finsupp.weight (gWt ω) m = N := by
  have hw := eExpF_weight h
  refine ⟨?_, fun m hm => ?_⟩
  · clear h
    induction R with
    | nil => simp
    | cons t R ih =>
      have he : eEmb ω (eExpF t.1) = eExp t.1 := by
        obtain ⟨h1, h2⟩ := hw t List.mem_cons_self
        ext x
        refine Fin.lastCases ?_ (fun x => ?_) x
        · exact (eEmb_last ω _).trans (h2.trans h1.symm)
        · rw [eEmb_castSucc]; rfl
      rw [eVal_cons, map_add, map_add, ih fun u hu => hw u (List.mem_cons_of_mem _ hu), map_mul,
        map_mul, map_intCast, map_intCast, eFor_eMono, eRec_monomial, he, ← eMono_eq]
  · obtain ⟨t, ht, rfl⟩ := eFor_support hm
    exact (hw t ht).2

/-- The integrand is the part of weight `N` in the list, up to monomials of smaller weight. -/
theorem eExpand_top {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {ω : Fin 3 → ℕ}
    (hω : ∀ a, ω a < 8) {sg : List ℤ → ℤ} {ν : List ℤ} {T : LinComb} (hT : eMatOk ν T = true)
    {vs : List (ℕ × ℕ)} (hD : eDensOk (eDens L e ω) vs = true) {N : ℕ} {R : DomPoly}
    (h : eExpand (eDens L e ω) true N vs (eMat sg ν T) = some R) (hR : eWtOk ω N R = true) :
    ∀ m ∈ (gScal L e sg (gPow ν) T - eFor (eVal R)).support, Finsupp.weight (gWt ω) m < N := by
  intro m hm
  have h1 := eExpand_sound L e hω sg hT hD h
  rw [← (eWtOk_spec hR).1, ← map_sub] at h1
  have h2 := h1 (eEmb ω m) (by rw [mem_support_iff, coeff_eRec]; exact mem_support_iff.1 hm)
  rw [eEmb_last] at h2
  exact Nat.le_of_ble_eq_true h2

end QED.ThreeLoopE.SetEGauss
