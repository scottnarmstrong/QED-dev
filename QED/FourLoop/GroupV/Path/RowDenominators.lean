/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.ColumnSums
public import QED.Algebra.RatCert.CommonFactor
public import QED.FourLoop.GroupV.Path.LimitOfProduct

/-!
# The denominators of a row and of its limits

The product of a stored row with a new column is an identity of polynomials, if the entries of the
row have a common denominator. The tests in this file compare integers and packed powers only, there
is no value of a polynomial in them.

* `checkCofactors`: the cofactors belong to the common denominator of the row.
* `checkLimitDenominator`: the common denominator at `e = 0` is the denominator of the limits times
  the common factor of the limits.
* `ProductIdentity.of_sum`: `ProductIdentity` from an identity of polynomials in `z` and `e`.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset Polynomial
open QED.Algebra.RowCert (Pol2 ev)

/-- The sum of `A` and `B` is `E`, a number with 64 places, and no power in `A` and `B` is large. -/
noncomputable def checkAdd (A B E : Nat) : Bool := lazyAnd (Nat.beq (Nat.add A B) E)
  (lazyAnd (Nat.ble (Nat.succ E) (twoPow (nat_lit 320)))
    (lazyAnd (Nat.beq (Nat.land A largePowers) (nat_lit 0))
      (Nat.beq (Nat.land B largePowers) (nat_lit 0))))

/-- The powers in an accepted sum. -/
theorem factorPower_of_checkAdd {A B E : ℕ} (h : checkAdd A B E = true) :
    A < twoPow 320 ∧ B < twoPow 320 ∧
      ∀ i < 64, factorPower E i = factorPower A i + factorPower B i := by
  simp only [checkAdd, lazyAnd_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 : A + B = E := Nat.eq_of_beq_eq_true h1
  have h2 : E + 1 ≤ twoPow 320 := Nat.le_of_ble_eq_true h2
  refine ⟨by omega, by omega, fun i hi => ?_⟩
  rw [← h1, factorPower_add]
  intro j hj
  have h5 := factorPower_lt_of_land (Nat.eq_of_beq_eq_true h3) (hj.trans_lt hi)
  have h6 := factorPower_lt_of_land (Nat.eq_of_beq_eq_true h4) (hj.trans_lt hi)
  omega

/-- The powers of the cofactor of the entry `p`. -/
noncomputable def ProductRow.powers (R : ProductRow) (p : Nat) : Nat :=
  nodePowers R.T (R.depth p) (R.node p)

/-- **The test of the cofactors**: each entry has the common denominator `K`, `E`. -/
noncomputable def checkCofactors (R : ProductRow) : Bool :=
  lazyAnd (Nat.ble (nat_lit 1) R.K) (Nat.rec true (fun p s => lazyAnd
    (evalFirst (functionInteger R.V.x p) fun k => lazyAnd (Nat.beq (Nat.mul (Nat.div R.K k) k) R.K)
      (checkAdd (R.powers p) (Nat.shiftRight (columnAndPowers R.V.x p) (nat_lit 64)) R.E)) s) R.V.n)

/-- The meaning of the test of the cofactors, without polynomials. -/
private theorem parts_of_checkCofactors {R : ProductRow} (h : checkCofactors R = true) : R.K ≠ 0 ∧
    ∀ p < R.V.n, R.K / functionInteger R.V.x p * functionInteger R.V.x p = R.K ∧
      R.powers p < twoPow 320 ∧ ∀ i < 64, factorPower R.E i =
        factorPower (R.powers p) i + factorPower (columnAndPowers R.V.x p / 2 ^ 64) i := by
  rw [checkCofactors, lazyAnd_eq, Bool.and_eq_true] at h
  refine ⟨Nat.one_le_iff_ne_zero.1 (Nat.le_of_ble_eq_true h.1),
    forall_of_rec (fun p s h1 => ?_) h.2⟩
  rw [lazyAnd_eq, Bool.and_eq_true, evalFirst_eq, lazyAnd_eq, Bool.and_eq_true] at h1
  obtain ⟨h4, -, h5⟩ := factorPower_of_checkAdd h1.1.2
  rw [show Nat.shiftRight (columnAndPowers R.V.x p) 64 = columnAndPowers R.V.x p / 2 ^ 64 from
    Nat.shiftRight_eq_div_pow _ _] at h5
  exact ⟨h1.2, Nat.eq_of_beq_eq_true h1.1.1, h4, h5⟩

/-- The codes of a cofactor belong to factors of the table. -/
theorem codes_lt_of_checkCofactors {R : ProductRow} (h : checkCofactors R = true) :
    ∀ p < R.V.n, ∀ d ∈ nodeCodes R.T (R.depth p) (R.node p), d / 32 < 64 := fun p hp =>
  (codeProduct_node (fun _ => 1) R.T ((parts_of_checkCofactors h).2 p hp).2.1).1

/-- **The cofactors belong to the common denominator**, and its powers are the largest ones. -/
theorem cofactor_of_check {R : ProductRow} (h : checkCofactors R = true) : R.K ≠ 0 ∧
    ∀ p < R.V.n, (∀ i < 64, factorPower (columnAndPowers R.V.x p / 2 ^ 64) i ≤ factorPower R.E i) ∧
      ∀ (Fs : ℕ → Factor) (x y : ℂ), ev x y (R.cofactor Fs p) *
        denominator Fs x y (functionInteger R.V.x p) (columnAndPowers R.V.x p / 2 ^ 64) =
          denominator Fs x y R.K R.E := by
  refine ⟨(parts_of_checkCofactors h).1, fun p hp => ?_⟩
  obtain ⟨h3, h4, h5⟩ := (parts_of_checkCofactors h).2 p hp
  refine ⟨fun i hi => (h5 i hi).symm ▸ Nat.le_add_left _ _, fun Fs x y => ?_⟩
  have h6 (k E : ℕ) : denominator Fs x y k E =
      k * powersProduct (fun i => ev x y (Fs i).pol) E := rfl
  have h7 : ev x y (codeProduct (fun i => (Fs i).pol) (nodeCodes R.T (R.depth p) (R.node p))) =
      powersProduct (fun i => ev x y (Fs i).pol) (R.powers p) := by
    rw [(codeProduct_node _ _ h4).2, powersProduct, map_prod]
    exact Finset.prod_congr rfl fun i _ => map_pow _ _ _
  have h8 : ((R.K / functionInteger R.V.x p : ℕ) : ℂ) * (functionInteger R.V.x p : ℕ) = R.K := by
    exact_mod_cast h3
  have h9 : powersProduct (fun i => ev x y (Fs i).pol) (R.powers p) *
      powersProduct (fun i => ev x y (Fs i).pol) (columnAndPowers R.V.x p / 2 ^ 64) =
        powersProduct (fun i => ev x y (Fs i).pol) R.E := by
    rw [powersProduct, powersProduct, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => by rw [h5 i (mem_range.1 hi), pow_add]
  rw [ProductRow.cofactor, map_mul, map_natCast, h7, h6, h6, ← h8, ← h9]
  ring

/-- Without its power at the place `f` a packed number has the other powers. -/
private theorem factorPower_sub (E f i : ℕ) :
    factorPower (E - factorPower E f * 32 ^ f) i = if i = f then 0 else factorPower E i := by
  have h1 : E = E % 32 ^ f + 32 ^ f * (factorPower E f + 32 * (E / 32 ^ (f + 1))) := by
    rw [factorPower, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_add_div, Nat.mod_add_div]
  set n := factorPower E f
  set u := E / 32 ^ (f + 1)
  set a := E % 32 ^ f
  have ha : a < 32 ^ f := Nat.mod_lt _ (by positivity)
  have hn : n < 32 := Nat.mod_lt _ (by norm_num)
  have h2 : E - n * 32 ^ f = a + 32 ^ f * (32 * u) := by
    rw [Nat.mul_add, Nat.mul_comm (32 ^ f) n] at h1
    omega
  -- the digits above and below the place
  have h3 (m) (hm : m < 32) : factorPower (a + 32 ^ f * (m + 32 * u)) i =
      if i < f then factorPower a i else if i = f then m else u / 32 ^ (i - f - 1) % 32 := by
    rw [factorPower]
    rcases Nat.lt_trichotomy i f with h | rfl | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [ite_eq_left h, factorPower, show 32 ^ (i + k + 1) * (m + 32 * u) =
        32 ^ i * (32 * (32 ^ k * (m + 32 * u))) by ring, Nat.add_mul_div_left _ _ (by positivity),
        Nat.add_mul_mod_self_left]
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt ha, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [ite_eq_right h.not_gt, ite_eq_right h.ne', show 32 ^ (f + k + 1) = 32 ^ f * (32 * 32 ^ k)
        by ring, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt ha, Nat.zero_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hm, Nat.zero_add,
        show f + k + 1 - f - 1 = k by omega]
  have h4 := h3 0 (by norm_num)
  rw [Nat.zero_add] at h4
  rw [h2, h4]
  conv_rhs => rw [h1, h3 n hn]
  split_ifs <;> first | rfl | omega

/-- **The test of the denominator of the limits.** The row has the common denominator `K`, `E` with
the power `n` of the factor `i₀`, it is divided by the powers `w`, and the limits have the common
factor `g` with the codes `C` and the denominator `K'`, `E'`. -/
noncomputable def checkLimitDenominator (i₀ K E n w g C K' E' : Nat) : Bool :=
  lazyAnd (Nat.beq (Nat.mod (Nat.div E (Nat.pow (nat_lit 32) i₀)) (nat_lit 32)) n)
  (lazyAnd (Nat.beq (Nat.mod (Nat.div w (Nat.pow (nat_lit 32) i₀)) (nat_lit 32)) (nat_lit 0))
  (lazyAnd (Nat.beq (Nat.mul g K') K)
  (evalFirst (Nat.sub E (Nat.mul n (Nat.pow (nat_lit 32) i₀))) fun E₀ =>
    lazyAnd (checkAdd E₀ w (Nat.add E₀ w))
      (checkAdd E' (codePowers (nat_lit 64) C) (Nat.add E₀ w)))))

end QED.Algebra.RatCert.Replay

namespace QED.FourLoop.GroupV.Path

open Finset Polynomial
open QED.Algebra.RowCert (Pol2 ev py ev_py)
open QED.Algebra.RatCert.Replay

/-- **The denominator of the limits**, from the test. -/
theorem denominatorPoly_of_check {i₀ K E n w g C K' E' : ℕ} (h0 : i₀ < 64)
    (h : checkLimitDenominator i₀ K E n w g C K' E' = true) :
    factorPower E i₀ = n ∧ factorPower w i₀ = 0 ∧ ∀ Fs : ℕ → Factor,
      (g : ℤ[X]) * zeroPolynomial Fs C * denominatorPoly Fs i₀ K' E' =
        denominatorPoly Fs i₀ K E * denominatorPoly Fs i₀ 1 w := by
  have h1 {α : Type} (a : ℕ) (g : ℕ → α) : evalFirst a g = g a := by cases a <;> rfl
  simp only [checkLimitDenominator, lazyAnd_eq, Bool.and_eq_true, h1] at h
  obtain ⟨h2, h3, h4, h5, h6⟩ := h
  have h2 : factorPower E i₀ = n := Nat.eq_of_beq_eq_true h2
  have h3 : factorPower w i₀ = 0 := Nat.eq_of_beq_eq_true h3
  have h4 : g * K' = K := Nat.eq_of_beq_eq_true h4
  obtain ⟨-, -, h7⟩ := factorPower_of_checkAdd h5
  obtain ⟨-, h8, h9⟩ := factorPower_of_checkAdd h6
  subst h2
  have h10 (i) (hi : i < 64) : factorPower E' i + factorPower (codePowers 64 C) i =
      (if i = i₀ then 0 else factorPower E i) + factorPower w i := by
    rw [← factorPower_sub E i₀ i]
    exact (h9 i hi).symm.trans (h7 i hi)
  refine ⟨rfl, h3, fun Fs => ?_⟩
  have h11 : factorPower (codePowers 64 C) i₀ = 0 := by
    have h12 := h10 i₀ h0
    rw [ite_eq_left rfl, h3] at h12
    omega
  rw [zeroPolynomial_eq_powersProduct h8, powersProduct,
    ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 h0), h11, pow_zero, one_mul]
  simp only [denominatorPoly, ← h4, Nat.cast_mul, Nat.cast_one, one_mul]
  rw [mul_mul_mul_comm, mul_assoc ((g : ℤ[X]) * _), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨h12, h13⟩ := Finset.mem_erase.1 hi
  have h14 := h10 i (Finset.mem_range.1 h13)
  rw [ite_eq_right h12] at h14
  rw [← pow_add, ← pow_add, Nat.add_comm, h14]

/-- **`ProductIdentity` from an identity of polynomials in `z` and `e`.** The numerators of the row
over the common denominator are multiplied by the entries `v` of the column. The lowest term is the
product of the common factor and the numerator `r` of the limit. -/
theorem ProductIdentity.of_sum {Fs : ℕ → Factor} {i₀ : ℕ} (h0 : i₀ < 64) {R : ProductRow}
    {w g C K' E' : ℕ} (hR : checkCofactors R = true)
    (hd : checkLimitDenominator i₀ R.K R.E R.m w g C K' E' = true) {v : ℕ → Pol2} {s : ℕ}
    {r : ℤ[X]} (h : ∃ q : Pol2, ∑ a ∈ range R.V.n,
      R.numerator Fs a * v (R.label a) =
      X ^ (R.m + s) * Polynomial.C ((g : ℤ[X]) * zeroPolynomial Fs C * r) +
        X ^ (R.m + s + 1) * q) :
    ProductIdentity Fs i₀ R.V w v s R.K R.E (fun a x y => ev x y (R.cofactor Fs a))
      ((g : ℤ[X]) * zeroPolynomial Fs C) r (denominatorPoly Fs i₀ K' E') := by
  obtain ⟨h1, h2, h3⟩ := denominatorPoly_of_check h0 hd
  obtain ⟨h4, h5⟩ := cofactor_of_check hR
  obtain ⟨q, hq⟩ := h
  refine ⟨h4, h2, fun a ha => (h5 a ha).2 Fs, fun a ha => (h5 a ha).1, ⟨q, fun x y => ?_⟩, h3 Fs⟩
  have h6 := congrArg (ev x y) hq
  have h7 (p : ℤ[X]) : ev x y (Polynomial.C p) = p.aeval x := by
    rw [ev, coe_eval₂RingHom, eval₂_C]
    rfl
  have h8 : ev x y (X : Pol2) = y := ev_py x y
  rw [map_sum, map_add, map_mul (ev x y) (X ^ _), map_mul (ev x y) (X ^ _), map_pow, map_pow, h7,
    h8, map_mul (aeval x)] at h6
  rw [h1, ← h6]
  exact Finset.sum_congr rfl fun a _ => by rw [ProductRow.numerator, map_mul, map_mul]; rfl

end QED.FourLoop.GroupV.Path

end
