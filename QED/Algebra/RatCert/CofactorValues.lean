/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.CoefficientSize
public import QED.Algebra.RatCert.LongLimit
public import QED.Algebra.RatCert.NumberLanes
public import QED.Algebra.RatCert.RowProducts
public import Mathlib.Data.Int.ModEq

/-!
# Products of powers of the factors

The cofactors of a row are products of powers of the factors. They are the nodes of a tree: a node
is its parent times one power. `nodeValue_modEq` says that the number of a node is the value of this
product, `nodePowers` computes the powers of a node as one packed number, and `nodeSize` is a bound
of the coefficients.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset Polynomial
open QED.Algebra.RowCert (Pol2 ev px py ev_px ev_py)

/-! ### Powers of the factors in a packed number -/

/-- **The sum of two packed numbers of powers**, if no power gets too large. -/
theorem factorPower_add {i : ℕ} : ∀ {A B : ℕ},
    (∀ j ≤ i, factorPower A j + factorPower B j < 32) →
      factorPower (A + B) i = factorPower A i + factorPower B i := by
  have h0 (A : ℕ) : factorPower A 0 = A % 32 := by rw [factorPower, pow_zero, Nat.div_one]
  have h1 (A j : ℕ) : factorPower A (j + 1) = factorPower (A / 32) j := by
    rw [factorPower, factorPower, pow_succ', Nat.div_div_eq_div_mul]
  induction i with
  | zero =>
    intro A B h
    have h2 := h 0 le_rfl
    simp only [h0] at h2 ⊢
    omega
  | succ i ih =>
    intro A B h
    have h2 := h 0 (Nat.zero_le _)
    simp only [h0] at h2
    rw [h1, h1, h1, show (A + B) / 32 = A / 32 + B / 32 by omega]
    exact ih fun j hj => by simpa only [h1] using h (j + 1) (Nat.succ_le_succ hj)

/-- One power as a packed number. -/
private theorem factorPower_single {e : ℕ} (he : e < 32) (f i : ℕ) :
    factorPower (e * 32 ^ f) i = if i = f then e else 0 := by
  rw [factorPower]
  rcases Nat.lt_trichotomy i f with h | rfl | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [ite_eq_right h.ne, show 32 ^ (i + k + 1) = 32 ^ i * (32 ^ k * 32) by ring,
      Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by positivity), ← Nat.mul_assoc,
      Nat.mul_mod_left]
  · rw [ite_eq_left rfl, Nat.mul_div_cancel _ (by positivity), Nat.mod_eq_of_lt he]
  · rw [ite_eq_right h.ne', Nat.div_eq_of_lt, Nat.zero_mod]
    calc e * 32 ^ f < 32 * 32 ^ f := Nat.mul_lt_mul_of_pos_right he (by positivity)
      _ = 32 ^ (f + 1) := (pow_succ' _ _).symm
      _ ≤ 32 ^ i := Nat.pow_le_pow_right (by norm_num) h

/-- The bit of the number `16` in each of the 64 places. -/
noncomputable def largePowers : Nat :=
  nat_lit 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210

/-- No power is larger than `15`. -/
theorem factorPower_lt_of_land {N : ℕ} (h : Nat.land N largePowers = 0) {i : ℕ} (hi : i < 64) :
    factorPower N i < 16 := by
  have h1 : ∀ i < 64, largePowers.testBit (5 * i + 4) = true := by decide +kernel
  have h2 : N.testBit (5 * i + 4) = false := by
    have h3 := Nat.testBit_and N largePowers (5 * i + 4)
    rwa [h1 i hi, Bool.and_true, show N &&& largePowers = 0 from h, Nat.zero_testBit,
      eq_comm] at h3
  have h3 : (factorPower N i).testBit 4 = false := by
    rw [factorPower, show 32 ^ i = 2 ^ (5 * i) by rw [pow_mul]; norm_num,
      show 32 = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      Nat.add_comm, h2, Bool.and_false]
  have h4 : factorPower N i < 32 := Nat.mod_lt _ (by norm_num)
  generalize factorPower N i = x at h3 h4
  by_contra h5
  rw [Nat.testBit_eq_decide_div_mod_eq] at h3
  have := of_decide_eq_false h3
  omega

/-! ### Products over codes -/

/-- The product of the powers with the codes `d`: exponent `d % 32`, number of the factor
`d / 32`. -/
def codeProduct {M : Type*} [CommMonoid M] (φ : ℕ → M) (l : List ℕ) : M :=
  (l.map fun d => φ (d / 32) ^ (d % 32)).prod

/-- The product with one more code. -/
theorem codeProduct_cons {M : Type*} [CommMonoid M] (φ : ℕ → M) (d : ℕ) (l : List ℕ) :
    codeProduct φ (d :: l) = φ (d / 32) ^ (d % 32) * codeProduct φ l := by
  rw [codeProduct, List.map_cons, List.prod_cons, codeProduct]

/-- One more power for the packed powers `N`; the result is too large, if the test fails. -/
noncomputable def addPower (d N : Nat) : Nat := Bool.rec (twoPow (nat_lit 320))
  (Nat.add N (Nat.mul (Nat.mod d (nat_lit 32)) (Nat.pow (nat_lit 32) (Nat.div d (nat_lit 32)))))
  (lazyAnd (Nat.ble d (nat_lit 2047)) (lazyAnd (Nat.ble (Nat.mod d (nat_lit 32)) (nat_lit 15))
    (Nat.beq (Nat.land N largePowers) (nat_lit 0))))

/-- The product of all powers in a packed number. -/
def powersProduct {M : Type*} [CommMonoid M] (φ : ℕ → M) (N : ℕ) : M :=
  ∏ i ∈ range 64, φ i ^ factorPower N i

/-- **One more power.** -/
theorem powersProduct_addPower {M : Type*} [CommMonoid M] (φ : ℕ → M) {d N : ℕ}
    (h : addPower d N < twoPow 320) :
    N < twoPow 320 ∧ d / 32 < 64 ∧ powersProduct φ (addPower d N) =
      φ (d / 32) ^ (d % 32) * powersProduct φ N := by
  rcases h1 : lazyAnd (Nat.ble d 2047) (lazyAnd (Nat.ble (Nat.mod d 32) 15)
    (Nat.beq (Nat.land N largePowers) 0)) with _ | _
  · simp only [addPower, h1] at h
    exact absurd h (lt_irrefl _)
  · have h2 : addPower d N = N + d % 32 * 32 ^ (d / 32) := by
      simp only [addPower, h1]
      rfl
    rw [h2] at h ⊢
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1
    have h3 : d ≤ 2047 := Nat.le_of_ble_eq_true h1.1
    have h4 : d % 32 ≤ 15 := Nat.le_of_ble_eq_true h1.2.1
    have h5 := Nat.eq_of_beq_eq_true h1.2.2
    have h6 : d / 32 < 64 := by omega
    refine ⟨(Nat.le_add_right _ _).trans_lt h, h6, ?_⟩
    have h7 (i) (hi : i < 64) : factorPower (N + d % 32 * 32 ^ (d / 32)) i =
        factorPower N i + if i = d / 32 then d % 32 else 0 := by
      rw [factorPower_add, factorPower_single (by omega)]
      intro j hj
      have h8 := factorPower_lt_of_land h5 (hj.trans_lt hi)
      rw [factorPower_single (by omega)]
      split_ifs <;> omega
    rw [powersProduct, Finset.prod_congr rfl fun i hi => by rw [h7 i (mem_range.1 hi), pow_add],
      Finset.prod_mul_distrib, mul_comm]
    congr 1
    rw [Finset.prod_eq_single (d / 32) (fun i _ hi => by rw [ite_eq_right hi, pow_zero])
      fun hi => absurd (mem_range.2 h6) hi, ite_eq_left rfl]

/-! ### The nodes of the tree -/

/-- The codes of the powers on the way from the node `j` in the depth `n` to the root. -/
noncomputable def nodeCodes (T n : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
  (fun _ ih j => nodeField T j / 65536 :: ih (nodeField T j % 65536)) n

/-- The factors have no negative values at `z = x` and `e = 2 ^ F`: the test for all factors. -/
noncomputable def factorsOrdered (Fs : Nat → Factor) (x F : Nat) : Bool := Nat.rec true (fun f s =>
  lazyAnd (Factor.rec (fun p n _ _ => Nat.ble (factorValue x F n) (factorValue x F p)) (Fs f)) s)
  (nat_lit 64)

/-- The value of a polynomial with coefficients without signs. -/
private theorem factorValue_cast (x F : ℕ) : ∀ l : ShortPoly,
    ((factorValue x F l : ℕ) : ℤ) = ev (x : ℤ) (2 ^ F) l.pol
  | .z => by simp [factorValue, ShortPoly.pol]
  | .c r i j l => by
    have h : factorValue x F (.c r i j l) = (r * x ^ i) <<< (F * j) + factorValue x F l := rfl
    rw [h, Nat.shiftLeft_eq, Nat.cast_add, factorValue_cast x F l, ShortPoly.pol, map_add]
    simp only [map_mul, map_pow, map_natCast, ev_px, ev_py]
    push_cast
    ring

/-- The value of a factor. -/
private theorem factorAt_cast {Fs : ℕ → Factor} {x F : ℕ} (h : factorsOrdered Fs x F = true) {f : ℕ}
    (hf : f < 64) : ((factorAt Fs x F f : ℕ) : ℤ) = ev (x : ℤ) (2 ^ F) (Fs f).pol := by
  have h1 : ∀ n f, f < n → (Nat.rec true (fun f s => lazyAnd (Factor.rec (fun p n _ _ =>
      Nat.ble (factorValue x F n) (factorValue x F p)) (Fs f)) s) n : Bool) = true →
        factorValue x F (Fs f).n ≤ factorValue x F (Fs f).p := by
    intro n
    induction n with
    | zero => exact fun f hf => absurd hf f.not_lt_zero
    | succ n ih =>
      intro f hf h
      change lazyAnd _ _ = true at h
      rw [lazyAnd_eq, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hf with hf | rfl
      · exact ih f hf h.2
      · exact Nat.le_of_ble_eq_true h.1
  change ((factorValue x F (Fs f).p - factorValue x F (Fs f).n : ℕ) : ℤ) = _
  rw [Nat.cast_sub (h1 64 f hf h), factorValue_cast, factorValue_cast, Factor.pol, map_sub]

/-- **The value of a node**, modulo `M`, is the value of the product of its powers. -/
theorem nodeValue_modEq {Fs : ℕ → Factor} {x F : ℕ} (h : factorsOrdered Fs x F = true) (M T : ℕ) :
    ∀ {n j : ℕ}, (∀ d ∈ nodeCodes T n j, d / 32 < 64) → (nodeValue Fs x F M T n j : ℤ) ≡
      ev (x : ℤ) (2 ^ F) (codeProduct (fun i => (Fs i).pol) (nodeCodes T n j)) [ZMOD M]
  | 0, j, _ => by simp [nodeValue, nodeCodes, codeProduct]
  | n + 1, j, hd => by
    have h1 : nodeValue Fs x F M T (n + 1) j = (nodeValue Fs x F M T n (nodeField T j % 65536) *
        factorAt Fs x F (nodeField T j / 65536 / 32) ^ (nodeField T j / 65536 % 32)) % M := by
      change evalFirst (nodeField T j) (fun c => evalFirst (c % 65536) fun u =>
        evalFirst (c / 65536) fun d => nodeValue Fs x F M T n u * digitPower Fs x F d % M) = _
      rw [evalFirst_eq, evalFirst_eq, evalFirst_eq]
      rfl
    have h2 : nodeCodes T (n + 1) j =
      nodeField T j / 65536 :: nodeCodes T n (nodeField T j % 65536) := rfl
    rw [h2] at hd ⊢
    rw [h1, codeProduct_cons, map_mul, map_pow, ← factorAt_cast h (hd _ List.mem_cons_self),
      Int.natCast_mod, mul_comm]
    push_cast
    exact (Int.mod_modEq _ _).trans
      ((nodeValue_modEq h M T fun d h => hd d (List.mem_cons_of_mem _ h)).mul_left _)

/-- The packed powers of a node, or a number that is too large. -/
noncomputable def nodePowers (T n : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat)
  (fun _ => nat_lit 0) (fun _ ih j => evalFirst (nodeField T j) fun c =>
    evalFirst (Nat.mod c (nat_lit 65536)) fun u => evalFirst (ih u)
      (addPower (Nat.div c (nat_lit 65536)))) n

/-- **The product of the powers of a node.** -/
theorem codeProduct_node {M : Type*} [CommMonoid M] (φ : ℕ → M) (T : ℕ) : ∀ {n j : ℕ},
    nodePowers T n j < twoPow 320 → (∀ d ∈ nodeCodes T n j, d / 32 < 64) ∧
      codeProduct φ (nodeCodes T n j) = powersProduct φ (nodePowers T n j)
  | 0, j, _ => ⟨by simp [nodeCodes],
      by simp [nodeCodes, codeProduct, nodePowers, powersProduct, factorPower]⟩
  | n + 1, j, h => by
    have h1 : nodePowers T (n + 1) j =
        addPower (nodeField T j / 65536) (nodePowers T n (nodeField T j % 65536)) := by
      change evalFirst (nodeField T j) (fun c => evalFirst (c % 65536) fun u =>
        evalFirst (nodePowers T n u) (addPower (c / 65536))) = _
      rw [evalFirst_eq, evalFirst_eq, evalFirst_eq]
    rw [h1] at h ⊢
    obtain ⟨h2, h3, h4⟩ := powersProduct_addPower φ h
    obtain ⟨h5, h6⟩ := codeProduct_node φ T h2
    refine ⟨List.forall_mem_cons.2 ⟨h3, h5⟩, ?_⟩
    rw [h4, ← h6]
    exact codeProduct_cons φ _ _

/-! ### The size of a product -/

/-- The sum of the values at `x` of all coefficients of the powers of `e`, with absolute values. -/
noncomputable def totalSize (x : ℕ) (P : Pol2) : ℕ := ∑ j ∈ P.support, sizeAt x (P.coeff j) * 1 ^ j

/-- It is a size of the polynomials. -/
theorem isSize_totalSize (x : ℕ) : IsSize (totalSize x) := (isSize_sizeAt x).polynomial 1

/-- The size of a coefficient of a product. -/
theorem sizeAt_coeff_mul_le {x A : ℕ} {P : Pol2} (h : ∀ i, sizeAt x (P.coeff i) ≤ A) (Q : Pol2)
    (j : ℕ) : sizeAt x ((P * Q).coeff j) ≤ A * totalSize x Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => P.coeff a * Q.coeff b]
  refine ((isSize_sizeAt x).sum_le _ _).trans ?_
  calc ∑ i ∈ range (j + 1), sizeAt x (P.coeff i * Q.coeff (j - i))
      ≤ ∑ i ∈ range (j + 1), A * sizeAt x (Q.coeff (j - i)) :=
        Finset.sum_le_sum fun i _ => ((isSize_sizeAt x).mul_le _ _).trans
          (Nat.mul_le_mul_right _ (h i))
    _ = A * ∑ i ∈ range (j + 1), sizeAt x (Q.coeff i) := by
        rw [← Finset.mul_sum]
        exact congrArg _ (Finset.sum_range_reflect (fun i => sizeAt x (Q.coeff i)) (j + 1))
    _ ≤ A * totalSize x Q := by
        refine Nat.mul_le_mul_left _ ?_
        simp only [totalSize, one_pow, Nat.mul_one]
        refine Finset.sum_le_sum_of_ne_zero fun i _ hi => mem_support_iff.2 fun h0 => hi ?_
        rw [h0, (isSize_sizeAt x).zero]

/-- The size of the variable `e`. -/
theorem totalSize_X (x : ℕ) : totalSize x X = 1 := by
  rw [totalSize, support_X, Finset.sum_singleton, coeff_X_one, (isSize_sizeAt x).one, one_pow,
    Nat.mul_one]

/-- The size of a polynomial in `z`. -/
theorem totalSize_C (x : ℕ) (P : ℤ[X]) : totalSize x (Polynomial.C P) = sizeAt x P := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [map_zero, (isSize_totalSize x).zero, (isSize_sizeAt x).zero]
  · rw [totalSize, support_C hP, Finset.sum_singleton, coeff_C_zero, pow_zero, Nat.mul_one]

/-- A bound of the size of a factor. -/
noncomputable def factorSize (Fs : Nat → Factor) (x f : Nat) : Nat := Factor.rec (fun p n _ _ =>
  Nat.add (factorValue x (nat_lit 0) p) (factorValue x (nat_lit 0) n)) (Fs f)

/-- The size of a polynomial with coefficients without signs. -/
private theorem totalSize_shortPoly (x : ℕ) : ∀ l : ShortPoly,
    totalSize x l.pol ≤ factorValue x 0 l
  | .z => by rw [ShortPoly.pol, (isSize_totalSize x).zero]; exact Nat.zero_le _
  | .c r i j l => by
    have hν := isSize_totalSize x
    have h : factorValue x 0 (.c r i j l) = (r * x ^ i) <<< (0 * j) + factorValue x 0 l := rfl
    have h1 : totalSize x (r : Pol2) ≤ r := by
      induction r with
      | zero => rw [Nat.cast_zero, hν.zero]
      | succ r ih =>
        rw [Nat.cast_succ, ← hν.one (R := Pol2)]
        refine (hν.add_le _ _).trans ?_
        rw [hν.one]
        exact Nat.add_le_add_right (ih rfl) _
    have h2 : totalSize x px = x := by
      rw [totalSize, px, support_C X_ne_zero, Finset.sum_singleton, coeff_C_zero, sizeAt,
        support_X, Finset.sum_singleton]
      simp
    have h3 : totalSize x py = 1 := totalSize_X x
    rw [h, Nat.zero_mul, Nat.shiftLeft_zero, ShortPoly.pol]
    refine (hν.add_le _ _).trans (Nat.add_le_add ?_ (totalSize_shortPoly x l))
    refine (hν.mul_le _ _).trans (Nat.mul_le_mul h1 ((hν.mul_le _ _).trans ?_))
    have h4 := hν.pow_le px i
    have h5 := hν.pow_le py j
    rw [h2] at h4
    rw [h3, one_pow] at h5
    exact (Nat.mul_le_mul h4 h5).trans (Nat.mul_one _).le

/-- The size of a factor. -/
theorem totalSize_factor (Fs : ℕ → Factor) (x f : ℕ) :
    totalSize x (Fs f).pol ≤ factorSize Fs x f :=
  ((isSize_totalSize x).sub_le _ _).trans
    (Nat.add_le_add (totalSize_shortPoly x _) (totalSize_shortPoly x _))

/-- A bound of the size of a node. -/
noncomputable def nodeSize (Fs : Nat → Factor) (x T n : Nat) : Nat → Nat := Nat.rec
  (motive := fun _ => Nat → Nat) (fun _ => nat_lit 1) (fun _ ih j => evalFirst (nodeField T j)
    fun c => evalFirst (Nat.mod c (nat_lit 65536)) fun u => evalFirst (Nat.div c (nat_lit 65536))
      fun d => Nat.mul (ih u) (Nat.pow (factorSize Fs x (Nat.div d (nat_lit 32)))
        (Nat.mod d (nat_lit 32)))) n

/-- **The size of the product of the powers of a node.** -/
theorem totalSize_node (Fs : ℕ → Factor) (x T : ℕ) : ∀ n j : ℕ,
    totalSize x (codeProduct (fun i => (Fs i).pol) (nodeCodes T n j)) ≤ nodeSize Fs x T n j
  | 0, j => ((isSize_totalSize x).one).le
  | n + 1, j => by
    have h1 : nodeSize Fs x T (n + 1) j = nodeSize Fs x T n (nodeField T j % 65536) *
        factorSize Fs x (nodeField T j / 65536 / 32) ^ (nodeField T j / 65536 % 32) := by
      change evalFirst (nodeField T j) (fun c => evalFirst (c % 65536) fun u =>
        evalFirst (c / 65536) fun d =>
          nodeSize Fs x T n u * factorSize Fs x (d / 32) ^ (d % 32)) = _
      rw [evalFirst_eq, evalFirst_eq, evalFirst_eq]
    have h2 : nodeCodes T (n + 1) j =
      nodeField T j / 65536 :: nodeCodes T n (nodeField T j % 65536) := rfl
    rw [h1, h2, codeProduct_cons, Nat.mul_comm]
    exact ((isSize_totalSize x).mul_le _ _).trans (Nat.mul_le_mul
      (((isSize_totalSize x).pow_le _ _).trans (Nat.pow_le_pow_left (totalSize_factor Fs x _) _))
      (totalSize_node Fs x T n _))

end QED.Algebra.RatCert.Replay

end
