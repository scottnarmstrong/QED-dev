/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Core
public import QED.Algebra.CompactCert.Arith
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certificates by rows: soundness of the arithmetic

A residue is a polynomial in `x` and `y` with integer coefficients, an element of `Pol2`.
`IsNum P a f` says that the number `a = 2^64 v + t` stands for `f`: the value of `f` at the large
point is `v` modulo the value of `y^E`, the tag `t` bounds the coefficients of `f`, and the powers
of `x` in `f` are below `x^S`.

* `IsNum.zero`, `IsNum.add`, `IsNum.mod`: sums and residues.
* `IsNum.mulc`: the product of a coefficient `a + b x + c y` and the polynomial read off from any
  number `g`.
* `IsNum.mulk`: the same for a coefficient `n x^k`.
* `IsNum.of_isZ`: if the test `Cfg.isZ` accepts, then `y^E` divides the polynomial.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open Finset Polynomial
open QED.Algebra.CompactCert (rep force_eq rec_eq rep_eq rep_mul_lt land_split land_rep boxSum
  eq_zero_of_dvd)

/-! ### Polynomials in two variables -/

/-- Polynomials in `x` and `y` with integer coefficients, as polynomials in `y`. -/
abbrev Pol2 : Type := Polynomial (Polynomial ℤ)

/-- The coefficient of `x^i y^j`. -/
noncomputable def co (f : Pol2) (i j : ℕ) : ℤ := (f.coeff j).coeff i

/-- The value at the point `(x, y)`. -/
noncomputable def ev {K : Type*} [CommRing K] (x y : K) : Pol2 →+* K :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom K) x) y

/-- The variable `x`. -/
noncomputable def px : Pol2 := C X

/-- The variable `y`. -/
noncomputable def py : Pol2 := X

section

variable {K : Type*} [CommRing K] (x y : K)

@[simp] theorem ev_px : ev x y px = x := by simp [ev, px]

@[simp] theorem ev_py : ev x y py = y := by simp [ev, py]

theorem ev_monomial (j : ℕ) (c : Polynomial ℤ) :
    ev x y (monomial j c) = eval₂ (Int.castRingHom K) x c * y ^ j := by
  simp [ev, eval₂_monomial]

theorem co_add (f g : Pol2) (i j : ℕ) : co (f + g) i j = co f i j + co g i j := by simp [co]

theorem co_neg (f : Pol2) (i j : ℕ) : co (-f) i j = -co f i j := by simp [co]

theorem co_zero (i j : ℕ) : co 0 i j = 0 := by simp [co]

theorem co_intCast_mul (n : ℤ) (f : Pol2) (i j : ℕ) : co (n * f) i j = n * co f i j := by
  rw [co, co, ← zsmul_eq_mul, coeff_smul, coeff_smul, zsmul_eq_mul, Int.cast_id]

theorem co_px_mul (f : Pol2) (i j : ℕ) : co (px * f) i j = if i = 0 then 0 else co f (i - 1) j := by
  rcases i with _ | i <;> simp [co, px]

theorem co_py_mul (f : Pol2) (i j : ℕ) : co (py * f) i j = if j = 0 then 0 else co f i (j - 1) := by
  rcases j with _ | j <;> simp [co, py]

/-- Multiplication by `u` enlarges the coefficients by a factor of at most `q`, and the degree in
`x` by at most `k`. -/
structure Op (u : Pol2) (q k : ℕ) : Prop where
  /-- The bound of the coefficients. -/
  bound : ∀ (f : Pol2) (B : ℤ), (∀ i j, |co f i j| ≤ B) →
    ∀ i j, |co (u * f) i j| ≤ q * B
  /-- The bound of the degree in `x`. -/
  supp : ∀ (f : Pol2) (n : ℕ), (∀ i j, n ≤ i → co f i j = 0) →
    ∀ i j, n + k ≤ i → co (u * f) i j = 0

theorem Op.intCast (n : ℤ) (k : ℕ) : Op (n : Pol2) n.natAbs k where
  bound f B h i j := by
    rw [co_intCast_mul, abs_mul, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg n)
  supp f n h i j hi := by rw [co_intCast_mul, h i j (by omega), mul_zero]

theorem Op.px : Op px 1 1 where
  bound f B h i j := by
    rw [co_px_mul, Nat.cast_one, one_mul]
    split_ifs
    · exact abs_zero.le.trans ((abs_nonneg _).trans (h 0 0))
    · exact h _ _
  supp f n h i j hi := by
    rw [co_px_mul]
    split_ifs
    · rfl
    · exact h _ _ (by omega)

theorem Op.py (k : ℕ) : Op py 1 k where
  bound f B h i j := by
    rw [co_py_mul, Nat.cast_one, one_mul]
    split_ifs
    · exact abs_zero.le.trans ((abs_nonneg _).trans (h 0 0))
    · exact h _ _
  supp f n h i j hi := by
    rw [co_py_mul]
    split_ifs
    · rfl
    · exact h _ _ (by omega)

theorem Op.add {u v : Pol2} {q q' k : ℕ} (hu : Op u q k) (hv : Op v q' k) :
    Op (u + v) (q + q') k where
  bound f B h i j := by
    rw [add_mul, co_add, Nat.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hu.bound f B h i j) (hv.bound f B h i j))
  supp f n h i j hi := by
    rw [add_mul, co_add, hu.supp f n h i j hi, hv.supp f n h i j hi, add_zero]

theorem Op.mul {u v : Pol2} {q q' k k' : ℕ} (hu : Op u q k) (hv : Op v q' k') :
    Op (u * v) (q * q') (k + k') where
  bound f B h i j := by
    rw [mul_assoc, Nat.cast_mul, mul_assoc]
    exact hu.bound _ _ (hv.bound f B h) i j
  supp f n h i j hi := by
    rw [mul_assoc]
    exact hu.supp _ _ (hv.supp f n h) i j (by omega)

theorem Op.mono {u : Pol2} {q q' k k' : ℕ} (hu : Op u q k) (hq : q ≤ q') (hk : k ≤ k') :
    Op u q' k' where
  bound f B h i j := (hu.bound f B h i j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) ((abs_nonneg _).trans (h 0 0)))
  supp f n h i j hi := hu.supp f n h i j (by omega)

/-- The value of a polynomial with powers of `x` below `x^S`, modulo `y^E`. -/
theorem dvd_ev_sub {S : ℕ} {f : Pol2} (h : ∀ i j, S ≤ i → co f i j = 0) (E : ℕ) :
    y ^ E ∣ ev x y f - ∑ j ∈ range E, (∑ i ∈ range S, (co f i j : K) * x ^ i) * y ^ j := by
  have h1 : (X : Pol2) ^ E ∣ f - ∑ j ∈ range E, monomial j (f.coeff j) := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [sum_ite_eq' (range E) d, ite_eq_left (mem_range.2 hd), sub_self]
  have h2 := map_dvd (ev x y) h1
  have h3 : ev x y ((X : Pol2) ^ E) = y ^ E := by rw [map_pow]; exact congrArg (· ^ E) (ev_py x y)
  rw [h3, map_sub, map_sum] at h2
  have h4 : ∀ j, ev x y (monomial j (f.coeff j)) =
      (∑ i ∈ range S, (co f i j : K) * x ^ i) * y ^ j := fun j => by
      have e : f.coeff j = ∑ i ∈ range S, monomial i ((f.coeff j).coeff i) := by
        ext d
        rw [finsetSum_coeff]
        simp only [coeff_monomial]
        rw [sum_ite_eq' (range S) d]
        split_ifs with hd
        · rfl
        · exact h d j (not_lt.1 fun h => hd (mem_range.2 h))
      have e2 : eval₂ (Int.castRingHom K) x (f.coeff j) =
          ∑ i ∈ range S, (co f i j : K) * x ^ i := by
        conv_lhs => rw [e]
        rw [eval₂_finsetSum]
        refine sum_congr rfl fun i _ => ?_
        rw [eval₂_monomial]; rfl
      rw [ev_monomial, e2]
  simpa only [h4] using h2

end

/-! ### Numbers with tags -/

theorem T64_eq : T64 = 18446744073709551616 := rfl

/-- The modulus: the value of `y^E`. -/
def Box.md (P : Box) : ℕ := 2 ^ (P.W * P.S * P.E)

/-- The value at the large point `(2^W, 2^(W S))`. -/
noncomputable def Box.large (P : Box) : Pol2 →+* ℤ := ev ((2 : ℤ) ^ P.W) (2 ^ (P.W * P.S))

/-- The number `a` stands for the polynomial `f`: the value `a / 2^64` is that of `f` at the large
point modulo the value of `y^E`, the tag `a % 2^64` bounds the coefficients, and the powers of `x`
are below `x^S`. -/
structure IsNum (P : Box) (a : ℕ) (f : Pol2) : Prop where
  /-- The value at the large point. -/
  val : ((a / T64 : ℕ) : ℤ) ≡ P.large f [ZMOD P.md]
  /-- The bound of the coefficients. -/
  bound : ∀ i j, 2 ^ 25 * |co f i j| ≤ ((a % T64 : ℕ) : ℤ) * 2 ^ (P.H - 1)
  /-- The bound of the degree in `x`. -/
  supp : ∀ i j, P.S ≤ i → co f i j = 0

section

variable {P : Box} {a b : ℕ} {f g : Pol2}

theorem IsNum.zero (P : Box) : IsNum P 0 0 where
  val := by rw [map_zero, Nat.zero_div]; exact Int.ModEq.refl 0
  bound i j := by simp [co_zero]
  supp i j _ := co_zero i j

/-- The tags of a sum add, if the sum of the tags is below `2^64`. -/
theorem tag_add (h : a % T64 + b % T64 < T64) : (a + b) % T64 = a % T64 + b % T64 := by
  rw [T64_eq] at *
  omega

theorem IsNum.add (ha : IsNum P a f) (hb : IsNum P b g) (h : a % T64 + b % T64 < T64) :
    IsNum P (a + b) (f + g) where
  val := by
    have e : (a + b) / T64 = a / T64 + b / T64 := by
      rw [T64_eq] at *
      omega
    rw [e, Nat.cast_add, map_add]
    exact ha.val.add hb.val
  bound i j := by
    rw [tag_add h, Nat.cast_add, add_mul, co_add]
    have h1 := ha.bound i j
    have h2 := hb.bound i j
    have h3 := abs_add_le (co f i j) (co g i j)
    linarith
  supp i j hi := by rw [co_add, ha.supp i j hi, hb.supp i j hi, add_zero]

theorem Box.cfg_M (P : Box) : P.cfg.M = T64 * P.md := by
  change T64 * (1 <<< (P.W * P.S * P.E)) = _
  rw [Nat.one_shiftLeft]; rfl

/-- The tag does not change under the remainder modulo the modulus. -/
theorem tag_mod (P : Box) (a : ℕ) : a % P.cfg.M % T64 = a % T64 := by
  rw [Box.cfg_M]
  exact Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)

theorem IsNum.mod (ha : IsNum P a f) : IsNum P (a % P.cfg.M) f where
  val := by
    refine Int.ModEq.trans ?_ ha.val
    rw [Box.cfg_M, Nat.mod_mul_right_div_self, Int.natCast_mod]
    exact Int.mod_modEq _ _
  bound := by rw [tag_mod]; exact ha.bound
  supp := ha.supp

/-- The number `v'` of a state, compared with the remainder of a residue `a`. -/
theorem IsNum.of_mod_eq (ha : IsNum P a f) {v' : ℕ} (h : a % P.cfg.M = v') : IsNum P v' f :=
  h ▸ ha.mod

/-! ### The multipliers -/

theorem Box.dims (h : P.ok = true) :
    1 ≤ P.H ∧ P.H < P.W ∧ P.W < P.H + 39 ∧ 1 ≤ P.D ∧ P.D ≤ P.S ∧ 1 ≤ P.E := by
  simp only [Box.ok, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
  exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3,
    Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6⟩

/-- The coefficient of `x^i y^j` in the polynomial read off from `g`. -/
def Box.digit (P : Box) (g i j : ℕ) : ℤ :=
  ((g / T64 / 2 ^ (P.W * i + P.W * P.S * j) % 2 ^ P.H : ℕ) : ℤ) - 2 ^ (P.H - 1)

/-- The polynomial read off from `g`. -/
noncomputable def Box.pol (P : Box) (g : ℕ) : Pol2 :=
  ∑ j ∈ range P.E, monomial j (∑ i ∈ range P.D, monomial i (P.digit g i j))

theorem Box.co_pol (P : Box) (g i j : ℕ) :
    co (P.pol g) i j = if i < P.D ∧ j < P.E then P.digit g i j else 0 := by
  rw [co, Box.pol, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [sum_ite_eq' (range P.E) j]
  by_cases hj : j < P.E
  · rw [ite_eq_left (mem_range.2 hj), finsetSum_coeff]
    simp only [coeff_monomial]
    rw [sum_ite_eq' (range P.D) i]
    simp [hj]
  · rw [ite_eq_right fun h => hj (mem_range.1 h), ite_eq_right fun h => hj h.2, coeff_zero]

theorem Box.abs_digit_le (h : P.ok = true) (g i j : ℕ) : |P.digit g i j| ≤ 2 ^ (P.H - 1) := by
  obtain ⟨hH, -⟩ := Box.dims h
  have h1 : g / T64 / 2 ^ (P.W * i + P.W * P.S * j) % 2 ^ P.H < 2 ^ P.H :=
    Nat.mod_lt _ (pow_pos two_pos _)
  have h2 : (2 : ℕ) ^ P.H = 2 * 2 ^ (P.H - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : (2 : ℤ) ^ (P.H - 1) = ((2 ^ (P.H - 1) : ℕ) : ℤ) := by push_cast; rfl
  unfold Box.digit
  rw [h3, abs_le]
  constructor <;> omega

/-- The number `y` belongs to a multiplier with the polynomial `f`: the value is positive
and below twice the modulus, the tag is between `2^25` and `2^25 + 2^24`, the coefficients have `H`
bits, and the powers of `x` are below `x^D`. -/
structure IsMul (P : Box) (y : ℕ) (f : Pol2) : Prop where
  /-- The value is positive. -/
  pos : 1 ≤ y / T64
  /-- The value is below twice the modulus. -/
  lt : y / T64 < 2 * P.md
  /-- The lower bound of the tag. -/
  tag : 33554432 ≤ y % T64
  /-- The upper bound of the tag. -/
  tag_le : y % T64 ≤ 50331648
  /-- The value at the large point. -/
  val : ((y / T64 : ℕ) : ℤ) ≡ P.large f [ZMOD P.md]
  /-- The bound of the coefficients. -/
  bound : ∀ i j, |co f i j| ≤ 2 ^ (P.H - 1)
  /-- The bound of the degree in `x`. -/
  supp : ∀ i j, P.D ≤ i → co f i j = 0

/-- A number `J < 2^W` in every slot of the box is smaller than the modulus. -/
theorem Box.ones_lt (h : P.ok = true) {J : ℕ} (hJ : J < 2 ^ P.W) :
    rep P.W P.D * J < 2 ^ (P.W * P.S) ∧ J * P.ones < P.md := by
  obtain ⟨hH, hHW, -, hD, hDS, -⟩ := Box.dims h
  have hW : 0 < P.W := by omega
  have h1 : rep P.W P.D * J < 2 ^ (P.W * P.S) :=
    (rep_mul_lt hW hJ P.D).trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hDS))
  refine ⟨h1, lt_of_eq_of_lt ?_ (rep_mul_lt (Nat.mul_pos hW (by omega)) h1 P.E)⟩
  change J * (rep P.W P.D * rep (P.W * P.S) P.E) = _
  ring

/-- The value at the large point of the polynomial read off from `g`. -/
theorem Box.large_pol (h : P.ok = true) (g : ℕ) : P.large (P.pol g) =
    ((((2 ^ P.H - 1) * P.ones) &&& (g / T64) : ℕ) : ℤ) - ((2 ^ (P.H - 1) * P.ones : ℕ) : ℤ) := by
  obtain ⟨hH, hHW, -, hD, hDS, -⟩ := Box.dims h
  have hW : 0 < P.W := by omega
  have hWS : 0 < P.W * P.S := Nat.mul_pos hW (by omega)
  have hJ : 2 ^ P.H - 1 < 2 ^ P.W := lt_of_lt_of_le (Nat.sub_lt (pow_pos two_pos _) one_pos)
    (Nat.pow_le_pow_right two_pos (by omega))
  have e1 : ((2 ^ P.H - 1) * P.ones) &&& (g / T64) = ∑ j ∈ range P.E, ∑ i ∈ range P.D,
      (g / T64 / 2 ^ (P.W * i + P.W * P.S * j) % 2 ^ P.H) * 2 ^ (P.W * i + P.W * P.S * j) := by
    have e : (2 ^ P.H - 1) * P.ones = rep (P.W * P.S) P.E * (rep P.W P.D * (2 ^ P.H - 1)) := by
      change _ * (rep P.W P.D * rep (P.W * P.S) P.E) = _
      ring
    rw [e, land_rep hWS (Box.ones_lt h hJ).1]
    refine sum_congr rfl fun j _ => ?_
    rw [land_rep hW hJ, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.div_div_eq_div_mul, pow_add,
      mul_comm (2 ^ (P.W * P.S * j))]
    ring
  have e2 : 2 ^ (P.H - 1) * P.ones = ∑ j ∈ range P.E, ∑ i ∈ range P.D,
      2 ^ (P.H - 1) * 2 ^ (P.W * i + P.W * P.S * j) := by
    change _ * (rep P.W P.D * rep (P.W * P.S) P.E) = _
    rw [rep_eq hW, rep_eq hWS, sum_mul_sum, mul_sum, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_add]
  rw [e1, e2, Box.pol, Box.large, map_sum]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e3 : ev ((2 : ℤ) ^ P.W) (2 ^ (P.W * P.S)) (monomial j (∑ i ∈ range P.D,
      monomial i (P.digit g i j))) = (∑ i ∈ range P.D, P.digit g i j * (2 ^ P.W) ^ i) *
        (2 ^ (P.W * P.S)) ^ j := by
    rw [ev_monomial, eval₂_finsetSum]
    refine congrArg (· * _) (sum_congr rfl fun i _ => ?_)
    rw [eval₂_monomial]; rfl
  rw [e3, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Box.digit, ← pow_mul, ← pow_mul, pow_add]
  push_cast
  ring_nf

/-- **Every number gives a multiplier.** -/
theorem IsMul.norm (h : P.ok = true) (g : ℕ) : IsMul P (P.cfg.norm g) (P.pol g) := by
  obtain ⟨hH, hHW, -, hD, hDS, -⟩ := Box.dims h
  have hb : 2 ^ (P.H - 1) * P.ones < P.md := (Box.ones_lt h
    (Nat.pow_lt_pow_right one_lt_two (by omega))).2
  have e : P.cfg.norm g = T64 * ((((2 ^ P.H - 1) * P.ones) &&& (g / T64)) +
      (P.md - 2 ^ (P.H - 1) * P.ones)) + (33554432 + g % 16777216) := by
    have h1 := land_split (p := 64) (a := 2 ^ 24 - 1) (by norm_num) ((2 ^ P.H - 1) * P.ones) g
    have h2 : (2 ^ 24 - 1) &&& g = g % 2 ^ 24 := by
      rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
    rw [h2] at h1
    have h3 : P.cfg.norm g = ((T64 * ((1 <<< P.H).pred * P.ones) + 16777215) &&& g) +
      (T64 * (1 <<< (P.W * P.S * P.E) - (1 <<< P.H.pred) * P.ones) + 33554432) := rfl
    rw [h3, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pred_eq_sub_one,
      Nat.pred_eq_sub_one, add_comm (T64 * _) 16777215]
    norm_num at h1
    rw [T64_eq, h1, Box.md]
    ring
  have e1 : P.cfg.norm g / T64 = (((2 ^ P.H - 1) * P.ones) &&& (g / T64)) +
      (P.md - 2 ^ (P.H - 1) * P.ones) := by
    rw [e]; simp only [T64_eq]; omega
  have e2 : P.cfg.norm g % T64 = 33554432 + g % 16777216 := by
    rw [e]; simp only [T64_eq]; omega
  have hl : ((2 ^ P.H - 1) * P.ones) &&& (g / T64) < P.md := lt_of_le_of_lt Nat.and_le_left
    (Box.ones_lt h (lt_of_lt_of_le (Nat.sub_lt (pow_pos two_pos _) one_pos)
      (Nat.pow_le_pow_right two_pos (by omega)))).2
  refine ⟨by rw [e1]; omega, by rw [e1]; omega, by rw [e2]; omega, by rw [e2]; omega, ?_,
    fun i j => ?_,
    fun i j hi => by rw [Box.co_pol, ite_eq_right (by omega)]⟩
  · rw [e1, Box.large_pol h, Nat.cast_add, Nat.cast_sub hb.le]
    exact Int.modEq_iff_dvd.2 ⟨-1, by ring⟩
  · rw [Box.co_pol]
    split_ifs
    · exact Box.abs_digit_le h g i j
    · rw [abs_zero]; positivity

/-- The number for the negative of a multiplier. -/
theorem IsMul.neg {y : ℕ} (hy : IsMul P y f) : IsMul P (P.cfg.M2 - y) (-f) := by
  have h1 := hy.pos
  have h2 := hy.lt
  have h3 := hy.tag
  have h4 := hy.tag_le
  have e : P.cfg.M2 = T64 * (2 * P.md) + 83886080 := by
    change 2 * T64 * (1 <<< (P.W * P.S * P.E)) + 83886080 = _
    rw [Nat.one_shiftLeft, Box.md]; ring
  have e1 : (P.cfg.M2 - y) / T64 = 2 * P.md - y / T64 := by
    rw [e]; simp only [T64_eq] at *; omega
  have e2 : (P.cfg.M2 - y) % T64 = 83886080 - y % T64 := by
    rw [e]; simp only [T64_eq] at *; omega
  refine ⟨by rw [e1]; omega, by rw [e1]; omega, by rw [e2]; omega, by rw [e2]; omega, ?_,
    fun i j => by rw [co_neg, abs_neg]; exact hy.bound i j,
    fun i j hi => by rw [co_neg, hy.supp i j hi, neg_zero]⟩
  rw [e1, Nat.cast_sub h2.le, map_neg]
  have h5 : ((2 * P.md : ℕ) : ℤ) ≡ 0 [ZMOD P.md] :=
    Int.modEq_zero_iff_dvd.2 ⟨2, by push_cast; ring⟩
  have h6 := h5.sub hy.val
  rwa [zero_sub] at h6

/-- A multiple of a multiplier by a number. -/
theorem IsMul.nsmul (hDS : P.D ≤ P.S) {y : ℕ} (hy : IsMul P y f) {n : ℕ} (hn : n ≤ 2 ^ 36) :
    IsNum P (n * y) ((n : ℤ) * f) ∧ (n * y) % T64 ≤ n * 50331648 := by
  have h3 := hy.tag
  have h4 := Nat.mul_le_mul_left n hy.tag_le
  have h5 := Nat.mul_le_mul_left n h3
  have e : n * y = T64 * (n * (y / T64)) + n * (y % T64) := by
    conv_lhs => rw [← Nat.div_add_mod y T64]
    ring
  have h6 : n * (y % T64) < T64 := by rw [T64_eq] at *; omega
  have e1 : n * y / T64 = n * (y / T64) := by
    rw [e, Nat.mul_add_div (by rw [T64_eq]; norm_num), Nat.div_eq_of_lt h6, add_zero]
  have e2 : n * y % T64 = n * (y % T64) := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt h6]
  refine ⟨⟨?_, fun i j => ?_, fun i j hi => ?_⟩, by rw [e2]; exact h4⟩
  · rw [e1, Nat.cast_mul, map_mul, map_intCast]
    exact hy.val.mul_left _
  · rw [e2, co_intCast_mul, abs_mul, Nat.abs_cast]
    have h7 : (2 : ℤ) ^ 25 ≤ ((y % T64 : ℕ) : ℤ) := by exact_mod_cast h3
    have h8 := mul_le_mul h7 (hy.bound i j) (abs_nonneg _) (by positivity)
    calc (2 : ℤ) ^ 25 * (n * |co f i j|) = n * (2 ^ 25 * |co f i j|) := by ring
      _ ≤ n * (((y % T64 : ℕ) : ℤ) * 2 ^ (P.H - 1)) :=
        mul_le_mul_of_nonneg_left h8 (Int.natCast_nonneg n)
      _ = _ := by rw [Nat.cast_mul]; ring
  · rw [co_intCast_mul, hy.supp i j (by omega), mul_zero]

/-- **The product of a multiplier with a polynomial `u`**, whose value at the large point is `p`,
and which enlarges coefficients by a factor of at most `q`. -/
theorem IsMul.mulp {y : ℕ} (hy : IsMul P y f) {u : Pol2} {p q k : ℕ} (hu : Op u q k)
    (hk : P.D + k ≤ P.S) (hq : q ≤ 2 ^ 36) (hp : (p : ℤ) ≡ P.large u [ZMOD P.md])
    (hp0 : p = 0 → u = 0) :
    IsNum P (mulp p q y) (u * f) ∧ mulp p q y % T64 ≤ q * 50331648 := by
  unfold RowCert.mulp
  rw [rec_eq, force_eq]
  split_ifs with h0
  · rw [hp0 (Nat.eq_of_beq_eq_true h0), zero_mul]
    exact ⟨IsNum.zero P, Nat.zero_le _⟩
  have h1 := hy.pos
  have h3 := hy.tag
  have h4 := Nat.mul_le_mul_left q hy.tag_le
  have h6 : q * (y % T64) < T64 := by rw [T64_eq] at *; omega
  have e : (p + 1) * y - ((y + (p + 1) * (y % T64)) - (q + 1) * (y % T64)) =
      T64 * (p * (y / T64)) + q * (y % T64) := by
    have e0 : (p + 1) * y = T64 * (p * (y / T64)) + p * (y % T64) + y := by
      conv_lhs => rw [← Nat.div_add_mod y T64]
      conv_rhs => rw [← Nat.div_add_mod y T64]
      rw [Nat.mul_add_mod, Nat.mod_mod, Nat.mul_add_div (by rw [T64_eq]; norm_num),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by rw [T64_eq]; norm_num)), add_zero]
      ring
    have h7 : T64 ≤ y := by rw [T64_eq] at *; omega
    rw [e0, add_mul p, add_mul q, one_mul]
    omega
  change IsNum P ((p + 1) * y - ((y + (p + 1) * (y % T64)) - (q + 1) * (y % T64))) _ ∧
    ((p + 1) * y - ((y + (p + 1) * (y % T64)) - (q + 1) * (y % T64))) % T64 ≤ _
  rw [e]
  have e1 : (T64 * (p * (y / T64)) + q * (y % T64)) / T64 = p * (y / T64) := by
    rw [Nat.mul_add_div (by rw [T64_eq]; norm_num), Nat.div_eq_of_lt h6, add_zero]
  have e2 : (T64 * (p * (y / T64)) + q * (y % T64)) % T64 = q * (y % T64) := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h6]
  refine ⟨⟨?_, fun i j => ?_, fun i j hi => ?_⟩, by rw [e2]; exact h4⟩
  · rw [e1, Nat.cast_mul, map_mul]
    exact hp.mul hy.val
  · rw [e2]
    have h7 : (2 : ℤ) ^ 25 ≤ ((y % T64 : ℕ) : ℤ) := by exact_mod_cast h3
    have h8 := hu.bound f _ hy.bound i j
    calc (2 : ℤ) ^ 25 * |co (u * f) i j| ≤ 2 ^ 25 * (q * 2 ^ (P.H - 1)) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
      _ ≤ ((y % T64 : ℕ) : ℤ) * (q * 2 ^ (P.H - 1)) := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := by rw [Nat.cast_mul]; ring
  · exact hu.supp f P.D hy.supp i j (by omega)

/-! ### Coefficients of the form `a + b x + c y` -/

/-- The coefficient with the word `a`. -/
noncomputable def wordPol (a : ℕ) : Pol2 := (((dig1 a : ℤ) - 2 ^ 30 : ℤ) : Pol2) +
  ((((digX a : ℤ) - 2 ^ 15 : ℤ) : Pol2) * px + (((digY a : ℤ) - 2 ^ 15 : ℤ) : Pol2) * py)

theorem ev_wordPol {K : Type*} [CommRing K] (a : ℕ) (x y : K) : ev x y (wordPol a) =
    (((dig1 a : ℤ) - 2 ^ 30 : ℤ) : K) + ((((digX a : ℤ) - 2 ^ 15 : ℤ) : K) * x +
      (((digY a : ℤ) - 2 ^ 15 : ℤ) : K) * y) := by
  rw [wordPol, map_add, map_add, map_mul, map_mul, map_intCast, map_intCast, map_intCast, ev_px,
    ev_py]

/-- The polynomial `a + b x + c y`, for numbers `a`, `b`, `c`. -/
noncomputable def linPol (a b c : ℕ) : Pol2 :=
  ((a : ℤ) : Pol2) + (((b : ℤ) : Pol2) * px + ((c : ℤ) : Pol2) * py)

theorem large_linPol (P : Box) (a b c : ℕ) : P.large (linPol a b c) =
    ((a + (b * 2 ^ P.W + c * 2 ^ (P.W * P.S)) : ℕ) : ℤ) := by
  rw [linPol, Box.large, map_add, map_add, map_mul, map_mul, map_intCast, map_intCast, map_intCast,
    ev_px, ev_py]
  push_cast
  simp

theorem Op.linPol (a b c : ℕ) {k : ℕ} (h : b = 0 ∨ 1 ≤ k) :
    Op (linPol a b c) (a + (b + c)) k := by
  have h1 := Op.intCast (a : ℤ) k
  have h3 := ((Op.intCast (c : ℤ) 0).mul (Op.py k)).mono le_rfl (by omega : 0 + k ≤ k)
  have h2 : Op (((b : ℤ) : Pol2) * RowCert.px) (b * 1) k := by
    rcases h with rfl | h
    · have h4 := Op.intCast 0 k
      rw [Nat.cast_zero, Int.cast_zero, zero_mul]
      simpa using h4
    · exact ((Op.intCast (b : ℤ) 0).mul Op.px).mono (by simp) (by omega)
  simpa [RowCert.linPol] using h1.add (h2.add h3)

theorem linPol_eq_zero {P : Box} {a b c : ℕ}
    (h : a + (b * 2 ^ P.W + c * 2 ^ (P.W * P.S)) = 0) : linPol a b c = 0 := by
  have h1 : 0 < 2 ^ P.W := pow_pos two_pos _
  have h2 : 0 < 2 ^ (P.W * P.S) := pow_pos two_pos _
  have ha : a = 0 := by omega
  have hb : b = 0 := by
    have : b * 2 ^ P.W = 0 := by omega
    exact (Nat.mul_eq_zero.1 this).resolve_right h1.ne'
  have hc : c = 0 := by
    have : c * 2 ^ (P.W * P.S) = 0 := by omega
    exact (Nat.mul_eq_zero.1 this).resolve_right h2.ne'
  simp [linPol, ha, hb, hc]

theorem cast_sub_eq (m n : ℕ) : (((n : ℤ) - m : ℤ) : Pol2) =
    (((n - m : ℕ) : ℤ) : Pol2) - (((m - n : ℕ) : ℤ) : Pol2) := by
  rw [← Int.cast_sub]
  exact congrArg (Int.cast : ℤ → Pol2) (by omega)

/-- **The product of a coefficient `a + b x + c y` with a multiplier.** -/
theorem IsMul.mulc (hDS : P.D ≤ P.S) {y : ℕ} (hy : IsMul P y f) {a : ℕ} (hw : wordOk a = true)
    (hx : digX a = 32768 ∨ P.D + 1 ≤ P.S) :
    IsNum P (P.cfg.mulc a y (P.cfg.M2 - y)) (wordPol a * f) ∧
      P.cfg.mulc a y (P.cfg.M2 - y) % T64 ≤ 2 ^ 12 * 50331648 := by
  have hcap : capP a + capN a ≤ 4096 := Nat.le_of_ble_eq_true hw
  have cP : capP a = (dig1 a - 1073741824) + ((digX a - 32768) + (digY a - 32768)) := rfl
  have cN : capN a = (1073741824 - dig1 a) + ((32768 - digX a) + (32768 - digY a)) := rfl
  unfold Cfg.mulc
  rw [rec_eq, rec_eq]
  split_ifs with h1 h2
  · have h3 : a % 4294967296 = 2147516416 := Nat.eq_of_beq_eq_true h1
    have hX : digX a = 32768 := by change a % 65536 = _; omega
    have hY : digY a = 32768 := by
      change (a >>> 16) % 65536 = _
      rw [Nat.shiftRight_eq_div_pow]; omega
    have h2' : 1073741824 ≤ dig1 a := Nat.le_of_ble_eq_true h2
    have e : wordPol a = (((dig1 a - 1073741824 : ℕ) : ℤ) : Pol2) := by
      rw [wordPol, hX, hY, Nat.cast_sub h2']; norm_num
    obtain ⟨r1, r2⟩ := hy.nsmul hDS (n := dig1 a - 1073741824) (by omega)
    rw [e]
    exact ⟨r1, r2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · have h3 : a % 4294967296 = 2147516416 := Nat.eq_of_beq_eq_true h1
    have hX : digX a = 32768 := by change a % 65536 = _; omega
    have hY : digY a = 32768 := by
      change (a >>> 16) % 65536 = _
      rw [Nat.shiftRight_eq_div_pow]; omega
    have h2' : dig1 a ≤ 1073741824 := by
      by_contra h
      exact h2 (Nat.ble_eq_true_of_le (by omega))
    have e : wordPol a * f = (((1073741824 - dig1 a : ℕ) : ℤ) : Pol2) * -f := by
      rw [wordPol, hX, hY, Nat.cast_sub h2']; push_cast; ring
    obtain ⟨r1, r2⟩ := hy.neg.nsmul hDS (n := 1073741824 - dig1 a) (by omega)
    rw [e]
    exact ⟨r1, r2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · have x1 : P.cfg.X = 2 ^ P.W := Nat.one_shiftLeft _
    have y1 : P.cfg.Y = 2 ^ (P.W * P.S) := Nat.one_shiftLeft _
    have hp : P.cfg.pos a = (dig1 a - 1073741824) + ((digX a - 32768) * 2 ^ P.W +
        (digY a - 32768) * 2 ^ (P.W * P.S)) := by rw [← x1, ← y1]; rfl
    have hn : P.cfg.neg a = (1073741824 - dig1 a) + ((32768 - digX a) * 2 ^ P.W +
        (32768 - digY a) * 2 ^ (P.W * P.S)) := by rw [← x1, ← y1]; rfl
    obtain ⟨k, hk, hkX⟩ : ∃ k, P.D + k ≤ P.S ∧ (digX a = 32768 ∨ 1 ≤ k) := by
      rcases hx with hx | hx
      · exact ⟨0, by omega, Or.inl hx⟩
      · exact ⟨1, hx, Or.inr le_rfl⟩
    obtain ⟨r1, r2⟩ := hy.mulp (p := P.cfg.pos a) (Op.linPol (dig1 a - 1073741824)
      (digX a - 32768) (digY a - 32768) (k := k) (by omega)) hk (by omega)
      (by rw [large_linPol, hp]) (fun h => linPol_eq_zero (P := P) (hp.symm.trans h))
    obtain ⟨s1, s2⟩ := hy.neg.mulp (p := P.cfg.neg a) (Op.linPol (1073741824 - dig1 a)
      (32768 - digX a) (32768 - digY a) (k := k) (by omega)) hk (by omega)
      (by rw [large_linPol, hn]) (fun h => linPol_eq_zero (P := P) (hn.symm.trans h))
    rw [← cP] at r1 r2
    rw [← cN] at s1 s2
    have hs : RowCert.mulp (P.cfg.pos a) (capP a) y % T64 +
        RowCert.mulp (P.cfg.neg a) (capN a) (P.cfg.M2 - y) % T64 ≤ 2 ^ 12 * 50331648 := by omega
    have hs' : RowCert.mulp (P.cfg.pos a) (capP a) y % T64 +
        RowCert.mulp (P.cfg.neg a) (capN a) (P.cfg.M2 - y) % T64 < T64 :=
      hs.trans_lt (by rw [T64_eq]; norm_num)
    have e : wordPol a * f = linPol (dig1 a - 1073741824) (digX a - 32768) (digY a - 32768) * f +
        linPol (1073741824 - dig1 a) (32768 - digX a) (32768 - digY a) * -f := by
      have d1 := cast_sub_eq 1073741824 (dig1 a)
      have d2 := cast_sub_eq 32768 (digX a)
      have d3 := cast_sub_eq 32768 (digY a)
      norm_num only [wordPol] at d1 d2 d3 ⊢
      rw [d1, d2, d3, linPol, linPol]
      ring
    rw [e]
    exact ⟨r1.add s1 hs', (tag_add hs').trans_le hs⟩

/-- **The product of the coefficient with the word `a` and the polynomial read off from `g`**, as
the kernel computes it. The tag is at most `2^12 (2^25 + 2^24)`. -/
theorem IsNum.mulc (h : P.ok = true) (g : ℕ) {a : ℕ} (hw : wordOk a = true)
    (hx : digX a = 32768 ∨ P.D + 1 ≤ P.S) :
    IsNum P (P.cfg.mulc a (P.cfg.norm g) (P.cfg.M2 - P.cfg.norm g)) (wordPol a * P.pol g) ∧
      P.cfg.mulc a (P.cfg.norm g) (P.cfg.M2 - P.cfg.norm g) % T64 ≤ 2 ^ 12 * 50331648 :=
  (IsMul.norm h g).mulc (Box.dims h).2.2.2.2.1 hw hx

/-! ### Coefficients of the form `(a - 2^30) x^k` -/

/-- The coefficient `(a - 2^30) x^k`. -/
noncomputable def powPol (a k : ℕ) : Pol2 := (((a : ℤ) - 2 ^ 30 : ℤ) : Pol2) * px ^ k

theorem ev_powPol {K : Type*} [CommRing K] (a k : ℕ) (x y : K) :
    ev x y (powPol a k) = (((a : ℤ) - 2 ^ 30 : ℤ) : K) * x ^ k := by
  rw [powPol, map_mul, map_pow, map_intCast, ev_px]

theorem Op.px_pow (k : ℕ) : Op (RowCert.px ^ k) 1 k := by
  induction k with
  | zero => simpa using Op.intCast 1 0
  | succ k ih => rw [pow_succ]; exact ih.mul Op.px

/-- **The product of a coefficient `(a - 2^30) x^k` with a multiplier.** -/
theorem IsMul.mulk {y : ℕ} (hy : IsMul P y f) {a k : ℕ}
    (ha : (a - 2 ^ 30) + (2 ^ 30 - a) ≤ 2 ^ 12) (hk : P.D + k ≤ P.S) :
    IsNum P (RowCert.mulp ((a - 2 ^ 30) * P.cfg.X ^ k) (a - 2 ^ 30) y +
        RowCert.mulp ((2 ^ 30 - a) * P.cfg.X ^ k) (2 ^ 30 - a) (P.cfg.M2 - y)) (powPol a k * f) ∧
      (RowCert.mulp ((a - 2 ^ 30) * P.cfg.X ^ k) (a - 2 ^ 30) y +
        RowCert.mulp ((2 ^ 30 - a) * P.cfg.X ^ k) (2 ^ 30 - a) (P.cfg.M2 - y)) % T64 ≤
          2 ^ 12 * 50331648 := by
  have x1 : P.cfg.X = 2 ^ P.W := Nat.one_shiftLeft _
  have hu : ∀ n : ℕ, Op (((n : ℤ) : Pol2) * RowCert.px ^ k) n k := fun n =>
    ((Op.intCast (n : ℤ) 0).mul (Op.px_pow k)).mono (by simp) (by omega)
  have hp : ∀ n : ℕ, ((n * P.cfg.X ^ k : ℕ) : ℤ) ≡ P.large (((n : ℤ) : Pol2) * RowCert.px ^ k)
      [ZMOD P.md] := fun n => by
    rw [x1, Box.large, map_mul, map_pow, map_intCast, ev_px]
    push_cast
    exact Int.ModEq.refl _
  have h0 : ∀ n : ℕ, n * P.cfg.X ^ k = 0 → ((n : ℤ) : Pol2) * RowCert.px ^ k = 0 := fun n h => by
    rw [x1] at h
    have h1 : n = 0 := (Nat.mul_eq_zero.1 h).resolve_right (pow_pos (pow_pos two_pos _) _).ne'
    rw [h1, Nat.cast_zero, Int.cast_zero, zero_mul]
  obtain ⟨r1, r2⟩ := hy.mulp (hu (a - 2 ^ 30)) hk (by omega) (hp _) (h0 _)
  obtain ⟨s1, s2⟩ := hy.neg.mulp (hu (2 ^ 30 - a)) hk (by omega) (hp _) (h0 _)
  have hs := (add_le_add r2 s2).trans
    ((add_mul _ _ _).symm.trans_le (Nat.mul_le_mul_right 50331648 ha))
  have hs' := hs.trans_lt (show 2 ^ 12 * 50331648 < T64 by rw [T64_eq]; norm_num)
  have e : powPol a k * f = ((a - 2 ^ 30 : ℕ) : ℤ) * RowCert.px ^ k * f +
      ((2 ^ 30 - a : ℕ) : ℤ) * RowCert.px ^ k * -f := by
    have d := cast_sub_eq (2 ^ 30) a
    rw [Nat.cast_pow, Nat.cast_ofNat] at d
    rw [powPol, d]
    ring
  rw [e]
  exact ⟨r1.add s1 hs', (tag_add hs').trans_le hs⟩

/-- **The product of the coefficient `(a - 2^30) x^k` and the polynomial read off from `g`**, as the
kernel computes it. The tag is at most `2^12 (2^25 + 2^24)`. -/
theorem IsNum.mulk (h : P.ok = true) (g : ℕ) {a k : ℕ} (ha : powOk a = true) (hk : P.D + k ≤ P.S) :
    IsNum P (P.cfg.mulk a k (P.cfg.norm g) (P.cfg.M2 - P.cfg.norm g)) (powPol a k * P.pol g) ∧
      P.cfg.mulk a k (P.cfg.norm g) (P.cfg.M2 - P.cfg.norm g) % T64 ≤ 2 ^ 12 * 50331648 := by
  have h1 : 1073737728 ≤ a ∧ a ≤ 1073745920 := by simpa [powOk] using ha
  unfold Cfg.mulk
  rw [force_eq, force_eq, force_eq]
  exact (IsMul.norm h g).mulk (by omega) hk

/-! ### The zero test -/

/-- **The zero test.** If `Cfg.isZ` accepts the number of a polynomial, then `y^E` divides the
polynomial. -/
theorem IsNum.of_isZ (h : P.ok = true) (ha : IsNum P a f) (hz : P.cfg.isZ a = true) :
    py ^ P.E ∣ f := by
  obtain ⟨hH, hHW, hW, hD, hDS, hE⟩ := Box.dims h
  have h1 : a % P.cfg.M < 2 ^ (25 + P.W - P.H) := by
    have h2 : a % P.cfg.M < 1 <<< (25 + P.W - P.H) := Nat.le_of_ble_eq_true hz
    rwa [Nat.one_shiftLeft] at h2
  have h2 : (2 : ℕ) ^ (25 + P.W - P.H) ≤ T64 :=
    (Nat.pow_le_pow_right two_pos (show 25 + P.W - P.H ≤ 64 by omega)).trans
      (by rw [T64_eq]; norm_num)
  have h3 := ha.mod.val
  have h4 := ha.mod.bound
  rw [Nat.div_eq_of_lt (h1.trans_le h2)] at h3
  rw [Nat.mod_eq_of_lt (h1.trans_le h2)] at h4
  have hmd : (P.md : ℤ) = ((2 : ℤ) ^ (P.W * P.S)) ^ P.E := by
    rw [← pow_mul, Box.md]; push_cast; rfl
  have h5 : (P.md : ℤ) ∣ ∑ j ∈ range P.E, (∑ i ∈ range P.S, ((co f i j : ℤ) : ℤ) *
      ((2 : ℤ) ^ P.W) ^ i) * ((2 : ℤ) ^ (P.W * P.S)) ^ j := by
    have h6 := Int.modEq_zero_iff_dvd.1 h3.symm
    have h7 := dvd_ev_sub ((2 : ℤ) ^ P.W) (2 ^ (P.W * P.S)) ha.supp P.E
    rw [← hmd] at h7
    exact (dvd_sub_right h6).1 h7
  have hsmall : ∀ i j, 2 * |co f i j| < 2 ^ P.W := fun i j => by
    have b1 := h4 i j
    have hp : (0 : ℤ) < 2 ^ (P.H - 1) := by positivity
    have b2 : ((a % P.cfg.M : ℕ) : ℤ) < 2 ^ (25 + P.W - P.H) := by exact_mod_cast h1
    have b3 := mul_lt_mul_of_pos_right b2 hp
    have b4 : (2 : ℤ) ^ (25 + P.W - P.H) * 2 ^ (P.H - 1) * 2 = 2 ^ 25 * 2 ^ P.W := by
      rw [← pow_add, ← pow_succ, ← pow_add]
      congr 1; omega
    have b5 : (2 : ℤ) ^ 25 * (2 * |co f i j|) < 2 ^ 25 * 2 ^ P.W := by linarith
    exact lt_of_mul_lt_mul_left b5 (by positivity)
  have h6 : (2 : ℤ) ^ (P.W * P.S * P.E * 1) ∣ boxSum P.S P.E 1 (fun i j _ => co f i j)
      ((2 : ℤ) ^ P.W) (2 ^ (P.W * P.S)) (2 ^ (P.W * P.S * P.E)) := by
    rw [mul_one, pow_mul, ← hmd]
    simpa [boxSum] using h5
  have h7 := eq_zero_of_dvd (fun i _ j _ k _ => hsmall i j) h6
  rw [py, X_pow_dvd_iff]
  intro j hj
  ext i
  rw [coeff_zero]
  by_cases hi : i < P.S
  · exact h7 i hi j hj 0 one_pos
  · exact ha.supp i j (not_lt.1 hi)

/-- The conclusion of the zero test for the values in a commutative ring. -/
theorem IsNum.ev_of_isZ (h : P.ok = true) (ha : IsNum P a f) (hz : P.cfg.isZ a = true) :
    ∃ r : Pol2, ∀ {K : Type*} [CommRing K] (x y : K), ev x y f = y ^ P.E * ev x y r := by
  obtain ⟨r, rfl⟩ := ha.of_isZ h hz
  exact ⟨r, fun x y => by rw [map_mul, map_pow, ev_py]⟩

end

end QED.Algebra.RowCert
