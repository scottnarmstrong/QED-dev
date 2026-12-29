/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.CofactorValues

/-!
# The common factor of the limits of a row

The limits of the products of a row with the new columns are divided by all powers of factors that
they have in common. This common factor at `e = 0` is stored as a list of codes. The kernel computes
its value at an integer with the sign apart (`zeroProduct_eq`), and its powers as one packed number
(`zeroPolynomial_eq_powersProduct`).
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset Polynomial
open QED.Algebra.RowCert (Pol2 px py)

/-- A test of all numbers below `n`. -/
theorem forall_of_rec {Q : ℕ → Prop} {f : ℕ → Bool → Bool}
    (hf : ∀ p s, f p s = true → s = true ∧ Q p) :
    ∀ {n : ℕ}, (Nat.rec true f n : Bool) = true → ∀ p < n, Q p
  | 0, _, p, hp => absurd hp p.not_lt_zero
  | n + 1, h, p, hp => by
    obtain ⟨h1, h2⟩ := hf n _ h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
    · exact forall_of_rec hf h1 p hp
    · exact h2

/-- The codes of powers in the number `C`, with eleven bits for each of them. -/
def powerCodes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, C => if C % 2048 = 0 then [] else C % 2048 :: powerCodes n (C >>> 11)

/-- **The product of powers of the factors at `e = 0`** with the codes in `C`. -/
noncomputable def zeroPolynomial (Fs : ℕ → Factor) (C : ℕ) : ℤ[X] :=
  codeProduct (fun i => (Fs i).pol.coeff 0) (powerCodes 64 C)

/-! ### Its value at an integer -/

/-- The value at `e = 0` of a polynomial with coefficients without signs. -/
private theorem zeroValue_cast (x : ℕ) : ∀ l : ShortPoly,
    ((zeroValue x l : ℕ) : ℤ) = (l.pol.coeff 0).eval (x : ℤ)
  | .z => by simp [zeroValue, ShortPoly.pol]
  | .c r i 0 l => by
    have h : zeroValue x (.c r i 0 l) = r * x ^ i + zeroValue x l := rfl
    have h1 : ((r : Pol2) * (px ^ i * py ^ 0)).coeff 0 = (r : ℤ[X]) * X ^ i := by
      rw [pow_zero, mul_one, px, ← C_pow, ← map_natCast (Polynomial.C : ℤ[X] →+* Pol2), ← C_mul,
        coeff_C_zero]
    rw [h, Nat.cast_add, zeroValue_cast x l, ShortPoly.pol, coeff_add, h1]
    simp
  | .c r i (j + 1) l => by
    have h : zeroValue x (.c r i (j + 1) l) = 0 + zeroValue x l := rfl
    have h1 : ((r : Pol2) * (px ^ i * py ^ (j + 1))).coeff 0 = 0 := by
      rw [pow_succ, ← mul_assoc, ← mul_assoc, py, coeff_mul_X_zero]
    rw [h, Nat.zero_add, zeroValue_cast x l, ShortPoly.pol, coeff_add, h1, zero_add]

/-- The value of a factor at `e = 0`: absolute value and sign. -/
private theorem zeroAbs_cast (Fs : ℕ → Factor) (x f k q : ℕ) :
    (-1) ^ (Bool.rec q (q + k) (zeroNeg Fs x f) : ℕ) * ((zeroAbs Fs x f : ℕ) : ℤ) ^ k =
      (-1) ^ q * ((Fs f).pol.coeff 0).eval (x : ℤ) ^ k := by
  have h1 : zeroAbs Fs x f = (zeroValue x (Fs f).p - zeroValue x (Fs f).n) +
      (zeroValue x (Fs f).n - zeroValue x (Fs f).p) := rfl
  have h2 : zeroNeg Fs x f = Nat.ble (zeroValue x (Fs f).p) (zeroValue x (Fs f).n) := rfl
  rw [Factor.pol, coeff_sub, eval_sub, ← zeroValue_cast, ← zeroValue_cast, h1]
  rcases h3 : zeroNeg Fs x f with _ | _
  · have h4 : zeroValue x (Fs f).n ≤ zeroValue x (Fs f).p := Nat.le_of_not_le fun h4 => by
      rw [h2, Nat.ble_eq_true_of_le h4] at h3
      exact Bool.noConfusion h3
    rw [Nat.sub_eq_zero_of_le h4, Nat.add_zero, Nat.cast_sub h4]
  · have h4 : zeroValue x (Fs f).p ≤ zeroValue x (Fs f).n := Nat.le_of_ble_eq_true (h2 ▸ h3)
    rw [Nat.sub_eq_zero_of_le h4, Nat.zero_add, Nat.cast_sub h4]
    change (-1) ^ (q + k) * _ = _
    rw [pow_add, mul_assoc, ← mul_pow]
    ring

/-- The first `n` steps of the product. -/
private noncomputable def zeroLoop (Fs : ℕ → Factor) (x : ℕ) (c : ℕ → ℕ → Bool) (n : ℕ) :
    ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ s q => c s q) (fun _ ih C s q =>
    Nat.rec (c s q) (fun d _ => evalFirst (Nat.succ d) fun d => evalFirst (Nat.mul s
      (Nat.pow (zeroAbs Fs x (Nat.div d (nat_lit 32))) (Nat.mod d (nat_lit 32)))) fun s =>
        evalFirst (Nat.shiftRight C (nat_lit 11)) fun C => ih C s (Bool.rec q
          (Nat.add q (Nat.mod d (nat_lit 32))) (zeroNeg Fs x (Nat.div d (nat_lit 32)))))
            (Nat.mod C (nat_lit 2048))) n

/-- One more step of the product. -/
private theorem zeroLoop_succ (Fs : ℕ → Factor) (x : ℕ) (c : ℕ → ℕ → Bool) (n C s q : ℕ) :
    zeroLoop Fs x c (n + 1) C s q = Nat.rec (motive := fun _ => Bool) (c s q)
      (fun d _ => zeroLoop Fs x c n (C >>> 11) (s * zeroAbs Fs x ((d + 1) / 32) ^ ((d + 1) % 32))
        (Bool.rec q (q + (d + 1) % 32) (zeroNeg Fs x ((d + 1) / 32)))) (C % 2048) := by
  simp only [zeroLoop, evalFirst_eq]
  rfl

/-- **The value of the common factor**, with its sign apart. -/
theorem zeroProduct_eq (Fs : ℕ → Factor) (x C g : ℕ) : ∃ s q : ℕ,
    (∀ c, zeroProduct Fs x C g c = c s q) ∧
      (-1) ^ q * (s : ℤ) = g * (zeroPolynomial Fs C).eval (x : ℤ) := by
  have h (n) : ∀ C s q : ℕ, ∃ s' q' : ℕ, (∀ c, zeroLoop Fs x c n C s q = c s' q') ∧
      (-1) ^ q' * (s' : ℤ) = (-1) ^ q * s *
        (codeProduct (fun i => (Fs i).pol.coeff 0) (powerCodes n C)).eval (x : ℤ) := by
    induction n with
    | zero => exact fun C s q => ⟨s, q, fun _ => rfl, by simp [powerCodes, codeProduct]⟩
    | succ n ih =>
      intro C s q
      simp only [zeroLoop_succ]
      rw [powerCodes]
      rcases C % 2048 with _ | d
      · exact ⟨s, q, fun _ => rfl, by simp [codeProduct]⟩
      · obtain ⟨s', q', h2, h3⟩ := ih (C >>> 11) (s * zeroAbs Fs x ((d + 1) / 32) ^ ((d + 1) % 32))
          (Bool.rec q (q + (d + 1) % 32) (zeroNeg Fs x ((d + 1) / 32)))
        refine ⟨s', q', h2, ?_⟩
        rw [h3, ite_eq_right (Nat.succ_ne_zero d), codeProduct_cons, eval_mul, eval_pow]
        have h4 := zeroAbs_cast Fs x ((d + 1) / 32) ((d + 1) % 32) q
        rw [Nat.cast_mul, Nat.cast_pow]
        linear_combination (s : ℤ) * (codeProduct (fun i => (Fs i).pol.coeff 0)
          (powerCodes n (C >>> 11))).eval (x : ℤ) * h4
  obtain ⟨s, q, h1, h2⟩ := h (nat_lit 64) C g (nat_lit 0)
  refine ⟨s, q, fun c => ?_, by simpa only [zeroPolynomial, pow_zero, one_mul] using h2⟩
  have h3 := h1 c
  unfold zeroLoop at h3
  unfold zeroProduct
  exact h3

/-! ### Its powers -/

/-- The packed powers in the first `n` codes of the number `C`, or a number that is too large. -/
noncomputable def codePowers (n : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat)
  (fun _ => nat_lit 0) (fun _ ih C => Nat.rec (nat_lit 0)
    (fun d _ => evalFirst (ih (Nat.shiftRight C (nat_lit 11))) (addPower (Nat.succ d)))
    (Nat.mod C (nat_lit 2048))) n

/-- One more code. -/
private theorem codePowers_succ (n C : ℕ) :
    codePowers (n + 1) C = Nat.rec (motive := fun _ => ℕ) 0
      (fun d _ => addPower (d + 1) (codePowers n (C >>> 11))) (C % 2048) := by
  simp only [codePowers, evalFirst_eq]
  rfl

/-- The product of the codes from the packed powers. -/
private theorem codeProduct_powerCodes {M : Type*} [CommMonoid M] (φ : ℕ → M) (n : ℕ) :
    ∀ C : ℕ, codePowers n C < twoPow 320 →
      codeProduct φ (powerCodes n C) = powersProduct φ (codePowers n C) := by
  have h0 : powersProduct φ 0 = 1 := by simp [powersProduct, factorPower]
  induction n with
  | zero => exact fun C _ => h0.symm
  | succ n ih =>
    intro C
    rw [codePowers_succ, powerCodes]
    rcases C % 2048 with _ | d
    · exact fun _ => h0.symm
    · intro h3
      obtain ⟨h4, -, h5⟩ := powersProduct_addPower φ h3
      rw [ite_eq_right (Nat.succ_ne_zero d), codeProduct_cons, ih (C >>> 11) h4]
      exact h5.symm

/-- **The common factor from its packed powers.** -/
theorem zeroPolynomial_eq_powersProduct {C : ℕ} (h : codePowers 64 C < twoPow 320)
    (Fs : ℕ → Factor) :
    zeroPolynomial Fs C = powersProduct (fun i => (Fs i).pol.coeff 0) (codePowers 64 C) :=
  codeProduct_powerCodes _ 64 C h

end QED.Algebra.RatCert.Replay

end
