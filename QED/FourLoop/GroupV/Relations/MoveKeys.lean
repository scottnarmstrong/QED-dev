/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveFormProducts

/-!
# Move Keys

Connects packed keys with variable indices and monomials in fourteen variables.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations.MoveTestProof

open MoveRowProof (pack digit digit_pack)

/-- Packs the multiplicities of variable indices into the bytes of a monomial key. -/
def powerKey (l : List ℕ) : ℕ := (l.map (fun a => 256 ^ a)).sum

/-- Asserts that the key comes from at most the given number of variable indices. -/
def SmallKey (r k : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ r ∧ (∀ a ∈ l, a < 14) ∧ powerKey l = k

/-- The key of a list of variables is the packing in bytes of the numbers of their occurrences. -/
theorem powerKey_pack {l : List ℕ} (hl : ∀ a ∈ l, a < 14) :
    powerKey l = pack 8 14 l.count := by
  have h (a : ℕ) : (256 : ℕ) ^ a = 2 ^ (8 * a) := by rw [pow_mul]; rfl
  simpa only [powerKey, h] using sum_powers_count 8 14 l hl

/-- For at most six variables, the byte `a` of the key is the number of occurrences of `a`. -/
theorem powerKey_digit {l : List ℕ} (hl : ∀ a ∈ l, a < 14) (hr : l.length ≤ 6)
    {a : ℕ} (ha : a < 14) : digit 8 (powerKey l) a = l.count a := by
  rw [powerKey_pack hl, digit_pack 8 14 l.count (fun _ _ =>
    List.count_le_length.trans_lt (hr.trans_lt (by decide))), ite_eq_left ha]

/-- Gives the constant key at zero and the key of variable `i - 1` at a positive index. -/
def unitKey (i : ℕ) : ℕ := if i = 0 then 0 else 256 ^ (i - 1)

/-- The key `keyI i` is the key `unitKey i` shifted by 64 bits. -/
theorem keyI_eq (i : ℕ) : keyI i = unitKey i * 18446744073709551616 := by
  cases i <;> simp [keyI, unitKey]

private theorem unitKey_inj : Function.Injective unitKey := by
  intro i j h
  cases i <;> cases j
  · rfl
  · simp only [unitKey, Nat.succ_ne_zero, ite_false, ite_true, Nat.succ_sub_one] at h
    exact (Nat.ne_of_gt (pow_pos (by decide : 0 < (256 : ℕ)) _) h.symm).elim
  · simp only [unitKey, Nat.succ_ne_zero, ite_false, ite_true, Nat.succ_sub_one] at h
    exact (Nat.ne_of_gt (pow_pos (by decide : 0 < (256 : ℕ)) _) h).elim
  · simp only [unitKey, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one] at h
    exact congrArg Nat.succ ((pow_right_injective₀ (by decide : 0 < (256 : ℕ)) (by decide)) h)

/-- The keys `keyI i` are different for different `i`. -/
theorem keyI_inj : Function.Injective keyI := by
  intro i j h
  rw [keyI_eq, keyI_eq] at h
  exact unitKey_inj (by omega)

/-- A term with the key `keyI i` has the monomial key `unitKey i` and is aligned. -/
theorem step_aligned {u : Ft} {i : ℕ} (h : u.kc.1 = keyI i) :
    stepKey u = unitKey i ∧ Aligned u := by
  have he : stepKey u = unitKey i := by rw [stepKey, h, keyI_eq]; omega
  exact ⟨he, by rw [Aligned, he, ← keyI_eq, h]⟩

/-- Adding the key of one more index to a small key gives a small key for one more factor. -/
theorem smallKey_step {r k i : ℕ} (hk : SmallKey r k) (hi : i < 15) :
    SmallKey (r + 1) (k + unitKey i) := by
  obtain ⟨l, hn, hl, rfl⟩ := hk
  cases i with
  | zero => exact ⟨l, by omega, hl, by simp [unitKey]⟩
  | succ a =>
    refine ⟨a :: l, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨by omega, hl⟩
    · simp [powerKey, unitKey, Nat.add_comm]

/-- Decodes a key into a finitely supported vector of exponents. -/
noncomputable def exponents (k : ℕ) : Fin 14 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a : Fin 14 => digit 8 k a)

/-- Interprets a key as a monomial with coefficient one. -/
noncomputable def keyPoly (k : ℕ) : MvPolynomial (Fin 14) ℝ :=
  MvPolynomial.monomial (exponents k) 1

/-- The exponent of the variable `a` in a key is its byte `a`. -/
theorem exponents_apply (k : ℕ) (a : Fin 14) :
    exponents k a = digit 8 k a := by
  simp [exponents]

private theorem exponents_zero : exponents 0 = 0 := by
  ext a
  simp [exponents_apply, MoveRowProof.digit]

/-- The key `0` is the monomial `1`. -/
theorem keyPoly_zero : keyPoly 0 = 1 := by simp [keyPoly, exponents_zero]

private theorem exponents_step {r k i : ℕ} (hr : r < 6) (hk : SmallKey r k) (hi : i < 15) :
    exponents (k + unitKey i) = exponents k + exponents (unitKey i) := by
  obtain ⟨l, hn, hl, rfl⟩ := hk
  cases i with
  | zero =>
    simp [unitKey, exponents_zero]
  | succ b =>
    have hb : b < 14 := by omega
    have he : powerKey l + unitKey (b + 1) = powerKey (b :: l) := by
      simp [powerKey, unitKey, Nat.add_comm]
    have he' : unitKey (b + 1) = powerKey [b] := by simp [powerKey, unitKey]
    rw [he, he']
    ext a
    rw [Finsupp.add_apply, exponents_apply, exponents_apply, exponents_apply,
      powerKey_digit (List.forall_mem_cons.mpr ⟨hb, hl⟩) (by simp only [List.length_cons]; omega)
        a.isLt,
      powerKey_digit hl (by omega) a.isLt,
      powerKey_digit (List.forall_mem_cons.mpr ⟨hb, by simp⟩) (by simp) a.isLt]
    rw [List.count_cons]
    by_cases h : b = (a : ℕ)
    · subst b
      simp
    · simp [h]

/-- Adding the key of an index to a small key multiplies the monomials. -/
theorem keyPoly_step {r k i : ℕ} (hr : r < 6) (hk : SmallKey r k) (hi : i < 15) :
    keyPoly (k + unitKey i) = keyPoly (unitKey i) * keyPoly k := by
  rw [keyPoly, exponents_step hr hk hi, add_comm, keyPoly, keyPoly,
    MvPolynomial.monomial_mul_monomial, one_mul]

/-- The key of the index `b + 1` is the monomial of the variable `b`. -/
theorem keyPoly_var {b : ℕ} (hb : b < 14) :
    keyPoly (unitKey (b + 1)) = MvPolynomial.X (⟨b, hb⟩ : Fin 14) := by
  rw [keyPoly, MvPolynomial.X]
  apply congrArg (fun e => MvPolynomial.monomial e (1 : ℝ))
  ext a
  have he : unitKey (b + 1) = powerKey [b] := by simp [powerKey, unitKey]
  rw [he, exponents_apply, powerKey_digit (List.forall_mem_cons.mpr ⟨hb, by simp⟩)
    (by simp) a.isLt, Finsupp.single_apply]
  by_cases h : b = (a : ℕ)
  · simp [h]
  · have hh : (⟨b, hb⟩ : Fin 14) ≠ a := fun he => h (congrArg Fin.val he)
    simp [hh, h]

end QED.FourLoop.GroupV.Relations.MoveTestProof
