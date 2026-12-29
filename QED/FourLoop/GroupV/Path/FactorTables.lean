/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LongLimit
public import QED.FourLoop.GroupV.Path.Change
public import QED.FourLoop.GroupV.Path.SectorSound
public import QED.FourLoop.Passage.RowEndTest

/-!
# Tables of factors

The denominators along the path are products of powers of the factors of a table with 64 places.
Two tables are in use, one for the values of the labels and one for the rows.

* `val_eq_of_table`: a stored value is the same over two tables that agree on the factors
  that occur in it.
* `coeff_zero_ne_zero_of_check`: a finite test that only one factor, `d - 4`, vanishes at `d = 4`.
* `denominatorPoly`: the other factors of a denominator at `d = 4`, as a polynomial in `z`, and
  `lead_eq_of_check`: a finite test for an identity between such products. With `t = 1 - z` the
  polynomials are lists of integers.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

noncomputable section

open Polynomial QED.FourLoop.Passage.Leg
open QED.Algebra.RowCert (Pol2 ev)
open QED.Algebra.RatCert.Replay

/-! ### Two tables -/

/-- Powers that avoid the places of a mask have no factor there. -/
theorem factorPower_eq_zero_of_land {E mask i : ℕ} (h : E &&& mask = 0)
    (hi : factorPower mask i = 31) : factorPower E i = 0 := by
  have h1 : factorPower (E &&& mask) i = factorPower E i &&& factorPower mask i := by
    have h32 : 32 ^ i = 2 ^ (5 * i) := by rw [pow_mul]; norm_num
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [factorPower, factorPower, factorPower, h32, show 32 = 2 ^ 5 by norm_num]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
    cases decide (j < 5) <;> simp
  rw [h, hi, show 31 = 2 ^ 5 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod] at h1
  have h2 : factorPower E i < 2 ^ 5 := Nat.mod_lt _ (by norm_num)
  rw [Nat.mod_eq_of_lt h2] at h1
  rw [← h1, factorPower, Nat.zero_div, Nat.zero_mod]

/-- **A stored value is the same over two tables that agree on its factors.** The tables `F` and
`F'` may differ at the places where the mask has the digit 31, and the powers in the value avoid
these places. -/
theorem val_eq_of_table {F F' : ℕ → Factor} {mask : ℕ}
    (h : ∀ i < 64, factorPower mask i = 31 ∨ F i = F' i) {V : StoredValue}
    (hV : ∀ a < V.n, ∀ i < 64, factorPower mask i = 31 →
      factorPower (columnAndPowers V.x a / 2 ^ 64) i = 0) (J : ℕ → ℂ) (x y : ℂ) :
    V.val F J x y = V.val F' J x y := by
  rw [StoredValue.val, StoredValue.val]
  refine Finset.sum_congr rfl fun a ha => ?_
  congr 2
  refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
  rcases h i (Finset.mem_range.1 hi) with h1 | h1
  · have h2 := hV a (Finset.mem_range.1 ha) i (Finset.mem_range.1 hi) h1
    rw [factorPower] at h2
    rw [h2, pow_zero, pow_zero]
  · rw [h1]

/-! ### The factors at `d = 4` -/

/-- The value of a polynomial with natural coefficients at `z = 2 ^ 17` and `d = 4`. -/
def valueAtFour (p : ShortPoly) : ℕ :=
  ShortPoly.rec 0 (fun r i j _ s =>
    Nat.rec (Nat.add (Nat.shiftLeft r (17 * i)) s) (fun _ _ => s) j) p

/-- The factors below the number `n`, except the factor `i₀`, are not zero at `d = 4` and at one
point `z`. -/
def checkFactorsAtFour (F : ℕ → Factor) (i₀ n : ℕ) : Bool :=
  Nat.rec true (fun i s => lazyAnd (Bool.or (Nat.beq i i₀)
    (Bool.not (Nat.beq (valueAtFour (F i).p) (valueAtFour (F i).n)))) s) n

/-- The number `valueAtFour` is the value of the coefficient of the order zero in `d - 4`. -/
private theorem valueAtFour_cast : ∀ p : ShortPoly,
    ((valueAtFour p : ℕ) : ℤ) = ev (2 ^ 17) 0 p.pol
  | .z => by simp [valueAtFour, ShortPoly.pol]
  | .c r i 0 l => by
    have h : valueAtFour (.c r i 0 l) = r <<< (17 * i) + valueAtFour l := rfl
    rw [h, Nat.shiftLeft_eq, Nat.cast_add, valueAtFour_cast l, ShortPoly.pol, map_add]
    simp only [map_mul, map_pow, map_natCast, QED.Algebra.RowCert.ev_px, pow_zero, mul_one]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  | .c r i (j + 1) l => by
    have h : valueAtFour (.c r i (j + 1) l) = valueAtFour l := rfl
    rw [h, valueAtFour_cast l, ShortPoly.pol, map_add]
    simp [QED.Algebra.RowCert.ev_py]

/-- **Only the factor `i₀` of an accepted table can vanish at `d = 4`.** -/
theorem coeff_zero_ne_zero_of_check {F : ℕ → Factor} {i₀ : ℕ} :
    ∀ {n : ℕ}, checkFactorsAtFour F i₀ n = true → ∀ i < n, i ≠ i₀ → (F i).pol.coeff 0 ≠ 0
  | 0, _ => fun i hi => absurd hi i.not_lt_zero
  | n + 1, h => by
    have h1 : lazyAnd (Bool.or (Nat.beq n i₀) (Bool.not (Nat.beq (valueAtFour (F n).p)
      (valueAtFour (F n).n)))) (checkFactorsAtFour F i₀ n) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true, Bool.or_eq_true] at h1
    intro i hi hi0
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact coeff_zero_ne_zero_of_check h1.2 i hi hi0
    · have h2 := h1.1.resolve_left fun h2 => hi0 (Nat.eq_of_beq_eq_true h2)
      rw [Bool.not_eq_true'] at h2
      intro h3
      refine Nat.ne_of_beq_eq_false h2 ?_
      have h4 : ev (2 ^ 17 : ℤ) 0 (F i).pol = 0 := by
        have h5 : ev (2 ^ 17 : ℤ) 0 (F i).pol = ((F i).pol.coeff 0).eval (2 ^ 17) := by
          rw [ev, coe_eval₂RingHom, eval₂_at_zero, coe_eval₂RingHom, eval₂_eq_eval_map]
          simp
        rw [h5, h3, eval_zero]
      rw [Factor.pol, map_sub, ← valueAtFour_cast, ← valueAtFour_cast, sub_eq_zero] at h4
      exact_mod_cast h4

/-- The product of an integer and the powers of the factors other than `i₀`, at `d = 4`, as a
polynomial in `z`. -/
def denominatorPoly (F : ℕ → Factor) (i₀ k E : ℕ) : ℤ[X] :=
  k * ∏ i ∈ (Finset.range 64).erase i₀, (F i).pol.coeff 0 ^ factorPower E i

/-- The value at `d = 4` is the value of the coefficient of the order zero in `d - 4`. -/
theorem ev_zero (x : ℂ) (p : Pol2) : ev x 0 p = (p.coeff 0).aeval x := evh_zero x p

/-- The value of `denominatorPoly`. -/
theorem aeval_denominatorPoly (F : ℕ → Factor) (i₀ k E : ℕ) (x : ℂ) :
    (denominatorPoly F i₀ k E).aeval x = denominatorAtZero F i₀ x k E := by
  simp only [denominatorPoly, denominatorAtZero, map_mul, map_natCast, map_prod, map_pow, ev_zero]

/-- The denominator is not zero at `d = 4`. -/
theorem denominatorPoly_ne_zero {F : ℕ → Factor} {i₀ : ℕ}
    (hF : ∀ i < 64, i ≠ i₀ → (F i).pol.coeff 0 ≠ 0) {k : ℕ} (hk : k ≠ 0) (E : ℕ) :
    denominatorPoly F i₀ k E ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast hk) (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
  exact pow_ne_zero _ (hF i (Finset.mem_range.1 h2) h1)

/-! ### Products of factors as lists -/

/-- The product of `s` and the power `k` of the list `g`. -/
def mulPowL (g s : List ℤ) (k : ℕ) : List ℤ := Nat.rec s (fun _ u => mulL g u) k

/-- The coefficient of the order zero in `d - 4` as a polynomial in `t = 1 - z`. -/
def shortPolyAtFour (p : ShortPoly) : List ℤ :=
  ShortPoly.rec [] (fun r i j _ s =>
    Nat.rec (addL (mulPowL [1, -1] [Int.ofNat r] i) s) (fun _ _ => s) j) p

/-- A factor at `d = 4` as a polynomial in `t = 1 - z`. -/
def factorAtFour (f : Factor) : List ℤ :=
  addL (shortPolyAtFour f.p) (smulL (-1) (shortPolyAtFour f.n))

/-- The product of the powers `k i` of the factors below the number `n` other than `i₀`, at `d = 4`,
as a polynomial in `t = 1 - z`. -/
def productAtFour (F : ℕ → Factor) (i₀ : ℕ) (k : ℕ → ℕ) (n : ℕ) : List ℤ :=
  Nat.rec [1] (fun i s => Bool.rec (mulPowL (factorAtFour (F i)) s (k i)) s (Nat.beq i i₀)) n

/-- The test that all numbers of a list are zero. -/
def isZeroL (l : List ℤ) : Bool := List.rec true (fun c _ s => lazyAnd (Int.beq' c 0) s) l

/-- **The test of a leading polynomial.** With `v` for the integer `c` and the powers `v`, and `w`
for the powers `w`: `lead * v = s * (K, E) * w` at `d = 4`. The powers that stand on both sides are
cancelled first. -/
def checkLead (F : ℕ → Factor) (i₀ : ℕ) (lead : List ℤ) (s : ℤ) (c v K E w : ℕ) : Bool :=
  isZeroL (addL
    (smulL (Int.ofNat c) (mulL lead (productAtFour F i₀ (fun i =>
      Nat.sub (factorPower v i) (Nat.add (factorPower E i) (factorPower w i))) 64)))
    (smulL (Int.neg (Int.mul s (Int.ofNat K))) (productAtFour F i₀ (fun i =>
      Nat.sub (Nat.add (factorPower E i) (factorPower w i)) (factorPower v i)) 64)))

/-- The value of `mulPowL`. -/
private theorem polL_mulPowL (g s : List ℤ) : ∀ k, polL (mulPowL g s k) = polL g ^ k * polL s
  | 0 => by simp [mulPowL]
  | k + 1 => by
    have h : mulPowL g s (k + 1) = mulL g (mulPowL g s k) := rfl
    rw [h, polL_mulL, polL_mulPowL g s k, pow_succ']
    ring

/-- The value of `shortPolyAtFour`. -/
private theorem polL_shortPolyAtFour : ∀ p : ShortPoly,
    polL (shortPolyAtFour p) = (p.pol.coeff 0).comp (1 - X)
  | .z => by simp [shortPolyAtFour, ShortPoly.pol]
  | .c r i 0 l => by
    have h : shortPolyAtFour (.c r i 0 l) =
      addL (mulPowL [1, -1] [Int.ofNat r] i) (shortPolyAtFour l) := rfl
    rw [h, polL_addL, polL_mulPowL, polL_shortPolyAtFour l, ShortPoly.pol, coeff_add, add_comp]
    congr 1
    have h1 : ((r : Pol2) * (QED.Algebra.RowCert.px ^ i * QED.Algebra.RowCert.py ^ 0)).coeff 0 =
        (r : ℤ[X]) * X ^ i := by
      rw [pow_zero, mul_one, QED.Algebra.RowCert.px, ← C_pow, ← map_natCast (C : ℤ[X] →+* Pol2),
        ← C_mul, coeff_C_zero]
    rw [h1]
    simp [sub_eq_add_neg, mul_comm]
  | .c r i (j + 1) l => by
    have h : shortPolyAtFour (.c r i (j + 1) l) = shortPolyAtFour l := rfl
    rw [h, polL_shortPolyAtFour l, ShortPoly.pol, coeff_add]
    have h1 : ((r : Pol2) * (QED.Algebra.RowCert.px ^ i *
        QED.Algebra.RowCert.py ^ (j + 1))).coeff 0 = 0 := by
      rw [pow_succ, ← mul_assoc, ← mul_assoc, QED.Algebra.RowCert.py, coeff_mul_X_zero]
    rw [h1, zero_add]

/-- The value of `factorAtFour`. -/
private theorem polL_factorAtFour (f : Factor) :
    polL (factorAtFour f) = (f.pol.coeff 0).comp (1 - X) := by
  rw [factorAtFour, polL_addL, polL_smulL, polL_shortPolyAtFour, polL_shortPolyAtFour, Factor.pol,
    coeff_sub, sub_comp]
  simp [sub_eq_add_neg]

/-- The value of `productAtFour`. -/
private theorem polL_productAtFour (F : ℕ → Factor) (i₀ : ℕ) (k : ℕ → ℕ) : ∀ n,
    polL (productAtFour F i₀ k n) =
      ∏ i ∈ (Finset.range n).erase i₀, ((F i).pol.coeff 0).comp (1 - X) ^ k i
  | 0 => by simp [productAtFour]
  | n + 1 => by
    have h : productAtFour F i₀ k (n + 1) =
      Bool.rec (mulPowL (factorAtFour (F n)) (productAtFour F i₀ k n) (k n))
        (productAtFour F i₀ k n) (Nat.beq n i₀) := rfl
    rw [h, Finset.range_add_one]
    by_cases h1 : n = i₀
    · subst h1
      rw [Nat.beq_refl, polL_productAtFour F n k n, Finset.erase_insert_eq_erase]
    · rw [show Nat.beq n i₀ = false from Bool.eq_false_iff.2 fun h2 =>
        h1 (Nat.eq_of_beq_eq_true h2), Finset.erase_insert_of_ne h1,
        Finset.prod_insert (by simp), ← polL_productAtFour F i₀ k n]
      exact (polL_mulPowL _ _ _).trans (by rw [polL_factorAtFour])

/-- The polynomial of an accepted list is zero. -/
private theorem polL_eq_zero : ∀ {l : List ℤ}, isZeroL l = true → polL l = 0
  | [], _ => rfl
  | c :: l, h => by
    have h1 : lazyAnd (Int.beq' c 0) (isZeroL l) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    rw [polL_cons, polL_eq_zero h1.2, (Int.beq'_eq c 0).mp h1.1, C_0, mul_zero, zero_add]

/-- **An accepted leading polynomial**, as an identity of polynomials in `z`. -/
theorem lead_eq_of_check {F : ℕ → Factor} {i₀ : ℕ} {lead : List ℤ} {s : ℤ} {c v K E w : ℕ}
    (h : checkLead F i₀ lead s c v K E w = true) :
    (polL lead).comp (1 - X) * denominatorPoly F i₀ c v =
      (s : ℤ[X]) * (denominatorPoly F i₀ K E * denominatorPoly F i₀ 1 w) := by
  have h1 := polL_eq_zero h
  rw [polL_addL, polL_smulL, polL_smulL, polL_mulL, polL_productAtFour, polL_productAtFour] at h1
  have h2 := congrArg (fun p : ℤ[X] => p.comp (1 - X)) h1
  have h3 (p : ℤ[X]) : (p.comp (1 - X)).comp (1 - X) = p := by
    rw [comp_assoc]
    simp
  have h4 : (Int.neg (Int.mul s (Int.ofNat K))) = -(s * K) := rfl
  have h5 : (Int.ofNat c) = (c : ℤ) := rfl
  simp only [add_comp, mul_comp, C_comp, zero_comp, prod_comp, pow_comp, h3, h4, h5] at h2
  set S := (Finset.range 64).erase i₀
  set g : ℕ → ℤ[X] := fun i => (F i).pol.coeff 0
  have h6 (a b : ℕ → ℕ) : ∏ i ∈ S, g i ^ a i =
      (∏ i ∈ S, g i ^ (a i - b i)) * ∏ i ∈ S, g i ^ min (a i) (b i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_add]; congr 1; omega
  have h7 : denominatorPoly F i₀ K E * denominatorPoly F i₀ 1 w =
      K * ∏ i ∈ S, g i ^ (factorPower E i + factorPower w i) := by
    simp only [denominatorPoly, pow_add, Finset.prod_mul_distrib, Nat.cast_one, one_mul, S, g]
    ring
  rw [h7, h6 (fun i => factorPower E i + factorPower w i) (factorPower v), denominatorPoly,
    h6 (factorPower v) fun i => factorPower E i + factorPower w i]
  simp only [min_comm (factorPower v _)]
  simp only [map_neg, map_mul, map_natCast, eq_intCast] at h2
  linear_combination (∏ i ∈ S, g i ^ min (factorPower E i + factorPower w i) (factorPower v i)) * h2

end

end QED.FourLoop.GroupV.Path

end
