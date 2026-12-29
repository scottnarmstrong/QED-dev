/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.CoefficientResidue
import all QED.Algebra.RatCert.StoredBlock

/-!
# The product of a row with a column at one point

An entry of a new column is a polynomial in `z` and `e`, and its digits are stored at the places of
`z = 2 ^ B`, one number for each power of `e`. The kernel adds the products of the coefficients of a
row with the entries of the column, all at `z = 2 ^ B` and `e = 2 ^ F` and modulo a power of `e`.
`columnSum_modEq` says that the result is the value of the polynomial that is the product of the row
with the column. The digits have to be small, and `checkColumnPlaces` is the test for this.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset Polynomial
open QED.Algebra.RowCert (Pol2 ev)

/-- The polynomial `p₀ + p₁ e + p₂ e ^ 2 + ⋯`, where the numbers `pᵢ` have `z` digits of `B`
bits. -/
noncomputable def OrderList.pol (B z : ℕ) : OrderList → Pol2
  | .z => 0
  | .c _ y l => l.pol B z * X + Polynomial.C (digitRow B z y 0)

/-- The entry of the column `k` of a group, from the entries that belong to one label: the first
one for this column. -/
noncomputable def ColumnParts.pol (B : ℕ) : ColumnParts → ℕ → Pol2
  | .z, _ => 0
  | .c u o _ d q l, k => if k = u then X ^ o * q.pol B d else l.pol B k

/-- **The entry of a new column**: the column `k` of the group, the label `κ`. It is a polynomial in
`z` and `e`, without the denominator `e ^ s`. -/
noncomputable def ColumnGroup.entry (B : ℕ) (G : ColumnGroup) (k κ : ℕ) : Pol2 :=
  (G.find κ).pol B k

/-- The label of the entry `p` of a row. -/
noncomputable def ProductRow.label (R : ProductRow) (p : ℕ) : ℕ := columnAndPowers R.V.x p % 2 ^ 64

/-- The numbers of a list are small, and the list has the length `a`, counted from `n` on. Here
`P = 2 ^ (B z)`, the number `h` has `z` digits `2 ^ (B - 1) - 2 ^ (b - 1)`, and `m` is the mask of
the bits from `b` on in each digit. The number `i` is added on both sides, so that the terms for
different numbers are different for the kernel already in the lowest bits. -/
noncomputable def checkOrders (P h m a : Nat) (q : OrderList) : Nat → Bool :=
  OrderList.rec (motive := fun _ => Nat → Bool) (fun n => Nat.beq n a) (fun i y _ ih n =>
    lazyAnd (Nat.ble (Nat.add h i) (Nat.add y i))
      (lazyAnd (Nat.ble (Nat.succ (Nat.sub (Nat.add y i) (Nat.add h i))) P)
        (lazyAnd (Nat.beq (Nat.land (Nat.sub (Nat.add y i) (Nat.add h i)) m) (nat_lit 0))
          (ih (Nat.succ n))))) q

/-- The entries of one label have at most `A` powers of `e` and `Z` powers of `z`, and their digits
are small. The numbers `h` and `m` are as in `checkOrders`, with `Z` digits. -/
noncomputable def checkParts (B Z A h m : Nat) (q : ColumnParts) : Bool :=
  ColumnParts.rec true (fun _ _ a z q _ s => lazyAnd (Nat.ble a A) (lazyAnd (Nat.ble z Z)
    (lazyAnd (evalFirst (twoPow (Nat.mul B z)) fun P => evalFirst (Nat.mod h P) fun h =>
      checkOrders P h m a q (nat_lit 0)) s))) q

/-- **The test of a group of columns**: each entry has at most `A` powers of `e` and `Z` powers of
`z`, and its coefficients are at most `2 ^ (b - 1)`. -/
noncomputable def checkColumnPlaces (B Z A b : Nat) (G : ColumnGroup) : Bool :=
  lazyAnd (Nat.ble (nat_lit 1) b) (lazyAnd (Nat.ble b B)
    (evalFirst (copies (Nat.sub (twoPow (Nat.pred B)) (twoPow (Nat.pred b))) B Z) fun h =>
      evalFirst (copies (Nat.sub (twoPow B) (twoPow b)) B Z) fun m =>
        ColumnGroup.rec (fun _ _ _ rows => ColumnRows.rec true (fun _ q _ _ s1 s2 =>
          lazyAnd (checkParts B Z A h m q) (lazyAnd s1 s2)) rows) G))

/-- A bound of the size at `x` of the entries in a group that `checkColumnPlaces` accepts. -/
noncomputable def columnSize (Z A b x : Nat) : Nat :=
  Nat.mul (Nat.mul A (twoPow (Nat.pred b))) (pointSum x Z)

/-! ### The numbers of an entry -/

/-- The number `y` has `z` digits of `B` bits, and without the offset `2 ^ (B - 1)` they are at most
`2 ^ (b - 1)`. -/
private def DigitsFit (B b z y : ℕ) : Prop := y < 2 ^ (B * z) ∧
  ∀ i < z, ((packedLane B y i : ℤ) - 2 ^ (B - 1)).natAbs ≤ 2 ^ (b - 1)

/-- All numbers in a list fit into their places. -/
private def OrdersFit (B b z : ℕ) : OrderList → Prop
  | .z => True
  | .c _ y l => DigitsFit B b z y ∧ OrdersFit B b z l

/-- The length of a list. -/
private def orderCount : OrderList → ℕ
  | .z => 0
  | .c _ _ l => orderCount l + 1

/-- All entries of one label fit into their places. -/
private def PartsFit (B Z A b : ℕ) : ColumnParts → Prop
  | .z => True
  | .c _ _ a z q l => (a ≤ A ∧ z ≤ Z ∧ orderCount q = a ∧ OrdersFit B b z q) ∧ PartsFit B Z A b l

/-- An accepted number has `z` digits of `B` bits, and they are small without the offset. -/
private theorem digits_of_check {B b z Z y : ℕ} (hb0 : 1 ≤ b) (hb : b ≤ B) (hz : z ≤ Z)
    (h1 : copies (2 ^ (B - 1) - 2 ^ (b - 1)) B z ≤ y)
    (h2 : y - copies (2 ^ (B - 1) - 2 ^ (b - 1)) B z < 2 ^ (B * z))
    (h3 : (y - copies (2 ^ (B - 1) - 2 ^ (b - 1)) B z) &&& copies (2 ^ B - 2 ^ b) B Z = 0) :
    DigitsFit B b z y := by
  set u := y - copies (2 ^ (B - 1) - 2 ^ (b - 1)) B z with hu
  have h4 : ∀ i < z, packedLane B u i < 2 ^ b := by
    have h5 : lanesBelow Z B b u = true := by
      rw [lanesBelow, lazyAnd_eq, Bool.and_eq_true]
      exact ⟨Nat.ble_eq_true_of_le (Nat.succ_le_of_lt (h2.trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left B hz)))),
          (congrArg (Nat.beq · 0) h3).trans rfl⟩
    exact fun i hi => (lane_lt_of_lanesBelow hb h5).2 i (hi.trans_le hz)
  have h5 : 2 ^ B = 2 ^ (B - 1) + 2 ^ (B - 1) := by
    rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel (hb0.trans hb)]
  have h6 : 2 ^ b = 2 ^ (b - 1) + 2 ^ (b - 1) := by
    rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel hb0]
  have h7 : 2 ^ (b - 1) ≤ 2 ^ (B - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_right hb 1)
  have h8 := Nat.two_pow_pos (b - 1)
  have h9 (i) (hi : i < z) : packedLane B u i + (2 ^ (B - 1) - 2 ^ (b - 1)) < 2 ^ B := by
    have := h4 i hi
    omega
  have h10 : ∑ i ∈ range z, (packedLane B u i + (2 ^ (B - 1) - 2 ^ (b - 1))) * 2 ^ (B * i) = y := by
    simp only [add_mul, Finset.sum_add_distrib]
    rw [sum_packedLane B z h2, ← repEq _ B z (by omega), hu, Nat.sub_add_cancel h1]
  have h11 : y < 2 ^ (B * z) := by
    rw [← h10]
    exact pack_lt h9
  refine ⟨h11, fun i hi => ?_⟩
  rw [lanes_eq (f := packedLane B y) (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) h9
    ((sum_packedLane B z h11).trans h10.symm) i hi]
  have h12 : ((2 : ℤ) ^ (B - 1)) = ((2 ^ (B - 1) : ℕ) : ℤ) := by push_cast; rfl
  rw [h12]
  have := h4 i hi
  omega

/-- The value of a number with digits at `z = 2 ^ B`. -/
private theorem eval_digitRow {B z y : ℕ} (hy : y < 2 ^ (B * z)) :
    (digitRow B z y 0).eval ((2 ^ B : ℕ) : ℤ) =
      y - ((∑ i ∈ range z, 2 ^ (B - 1) * 2 ^ (B * i) : ℕ) : ℤ) := by
  conv_rhs => rw [← sum_packedLane B z hy]
  push_cast
  rw [← Finset.sum_sub_distrib, digitRow, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, Nat.mul_zero, Nat.zero_add, pow_mul]
  ring

/-- **The number of an entry** is the value of its polynomial at `z = 2 ^ B`, `e = 2 ^ (B nz)`, with
the offsets of all digits. -/
private theorem orderValue_eq {B nz b z : ℕ} (hz : z ≤ nz) (t : ℕ) : ∀ {q : OrderList},
    OrdersFit B b z q → orderValue (B * nz) q t < 2 ^ (B * nz * orderCount q) ∧
      (orderValue (B * nz) q t : ℤ) - ((∑ i ∈ range z, 2 ^ (B - 1) * 2 ^ (B * i) : ℕ) : ℤ) *
        ∑ r ∈ range (orderCount q), 2 ^ (B * nz * r) =
          ev ((2 ^ B : ℕ) : ℤ) (2 ^ (B * nz)) (q.pol B z)
  | .z, _ => ⟨Nat.two_pow_pos _, by simp [orderValue, orderCount, OrderList.pol]⟩
  | .c i y l, h => by
    obtain ⟨⟨h3, -⟩, h2⟩ := h
    obtain ⟨h6, h7⟩ := orderValue_eq (nz := nz) hz t h2
    have h1 : orderValue (B * nz) (.c i y l) t =
        orderValue (B * nz) l t * 2 ^ (B * nz) + y := by
      rw [← Nat.shiftLeft_eq]
      rfl
    rw [h1, orderCount, OrderList.pol]
    constructor
    · have h4 : y < 2 ^ (B * nz) := h3.trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left B hz))
      have h5 := Nat.mul_le_mul_right (2 ^ (B * nz)) (Nat.succ_le_of_lt h6)
      rw [Nat.succ_mul, ← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one] at h5
      omega
    · have h4 : ev ((2 ^ B : ℕ) : ℤ) (2 ^ (B * nz)) (X : Pol2) = 2 ^ (B * nz) := RowCert.ev_py _ _
      have h5 : ev ((2 ^ B : ℕ) : ℤ) (2 ^ (B * nz)) (Polynomial.C (digitRow B z y 0)) =
          (digitRow B z y 0).eval ((2 ^ B : ℕ) : ℤ) := by
        rw [← monomial_zero_left, RowCert.ev_monomial, pow_zero, mul_one, Int.castRingHom_int,
          eval₂_id]
      rw [map_add, map_mul, h4, h5, ← h7, eval_digitRow h3, Finset.sum_range_succ']
      simp only [Nat.mul_succ, pow_add, Nat.mul_zero, pow_zero, ← Finset.sum_mul]
      push_cast
      ring

/-- The size of the polynomial of a list. -/
private theorem totalSize_pol_le {B b z : ℕ} (x : ℕ) : ∀ {q : OrderList}, OrdersFit B b z q →
    totalSize x (q.pol B z) ≤ orderCount q * (2 ^ (b - 1) * pointSum x z)
  | .z, _ => by
    rw [OrderList.pol, (isSize_totalSize x).zero]
    exact Nat.zero_le _
  | .c _ y l, h => by
    obtain ⟨⟨-, h3⟩, h2⟩ := h
    have hν := isSize_totalSize x
    refine (hν.add_le _ _).trans ?_
    rw [orderCount, Nat.succ_mul]
    refine Nat.add_le_add ((hν.mul_le _ _).trans ?_) ?_
    · rw [totalSize_X, Nat.mul_one]
      exact totalSize_pol_le x h2
    · rw [totalSize_C]
      exact sizeAt_digitRow_le fun i hi => by simpa using h3 i hi

/-- The entries of an accepted group fit into their places. -/
private theorem partsFit_find {B Z A b : ℕ} {G : ColumnGroup}
    (h : checkColumnPlaces B Z A b G = true) :
    1 ≤ B ∧ ∀ κ, PartsFit B Z A b (G.find κ) := by
  obtain ⟨k0, N, s, rows⟩ := G
  rw [checkColumnPlaces, lazyAnd_eq, lazyAnd_eq, Bool.and_eq_true, Bool.and_eq_true, evalFirst_eq,
    evalFirst_eq] at h
  obtain ⟨hb0, hb, h⟩ := h
  replace hb0 : 1 ≤ b := Nat.le_of_ble_eq_true hb0
  replace hb : b ≤ B := Nat.le_of_ble_eq_true hb
  refine ⟨hb0.trans hb, fun κ => ?_⟩
  set H := copies (2 ^ (B - 1) - 2 ^ (b - 1)) B Z with hH
  set m := copies (2 ^ B - 2 ^ b) B Z with hm
  have horders {z a : ℕ} (hz : z ≤ Z) : ∀ {q : OrderList} {n : ℕ},
      checkOrders (2 ^ (B * z)) (H % 2 ^ (B * z)) m a q n = true →
        n + orderCount q = a ∧ OrdersFit B b z q := by
    have h1 : 2 ^ (B - 1) - 2 ^ (b - 1) < 2 ^ B := (Nat.sub_le _ _).trans_lt
      (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.sub_lt (hb0.trans hb) Nat.one_pos))
    rw [hH, copies_mod h1 hz]
    intro q
    induction q with
    | z => exact fun h => ⟨Nat.eq_of_beq_eq_true h, trivial⟩
    | c i y l ih =>
      intro n h
      have h2 : lazyAnd (Nat.ble (copies (2 ^ (B - 1) - 2 ^ (b - 1)) B z + i) (y + i)) (lazyAnd
        (Nat.ble (y + i - (copies (2 ^ (B - 1) - 2 ^ (b - 1)) B z + i) + 1) (2 ^ (B * z))) (lazyAnd
          (Nat.beq ((y + i - (copies (2 ^ (B - 1) - 2 ^ (b - 1)) B z + i)) &&& m) 0)
            (checkOrders (2 ^ (B * z)) (copies (2 ^ (B - 1) - 2 ^ (b - 1)) B z) m a l (n + 1)))) =
              true := h
      simp only [Nat.add_sub_add_right, lazyAnd_eq, Bool.and_eq_true] at h2
      obtain ⟨h3, h4, h5, h6⟩ := h2
      obtain ⟨h7, h8⟩ := ih h6
      exact ⟨by rw [orderCount, ← h7, Nat.add_right_comm, Nat.add_assoc],
        digits_of_check hb0 hb hz (Nat.le_of_add_le_add_right (Nat.le_of_ble_eq_true h3))
          (Nat.le_of_ble_eq_true h4) (Nat.eq_of_beq_eq_true h5), h8⟩
  have hparts : ∀ {q : ColumnParts}, checkParts B Z A H m q = true → PartsFit B Z A b q := by
    intro q
    induction q with
    | z => exact fun _ => trivial
    | c u o a z q l ih =>
      intro h
      have h1 : lazyAnd (Nat.ble a A) (lazyAnd (Nat.ble z Z) (lazyAnd (evalFirst (2 ^ (B * z))
        fun P => evalFirst (H % P) fun h => checkOrders P h m a q 0) (checkParts B Z A H m l))) =
          true := h
      simp only [evalFirst_eq, lazyAnd_eq, Bool.and_eq_true] at h1
      obtain ⟨h2, h3, h4, h5⟩ := h1
      obtain ⟨h6, h7⟩ := horders (Nat.le_of_ble_eq_true h3) h4
      exact ⟨⟨Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3,
        (Nat.zero_add _).symm.trans h6, h7⟩, ih h5⟩
  refine hparts ?_
  change checkParts B Z A H m (rows.find κ) = true
  induction rows with
  | z => rfl
  | c key q l r h1 h2 =>
    have h3 : lazyAnd (checkParts B Z A H m q) (lazyAnd (ColumnRows.rec true (fun _ q _ _ s1 s2 =>
      lazyAnd (checkParts B Z A H m q) (lazyAnd s1 s2)) l) (ColumnRows.rec true
        (fun _ q _ _ s1 s2 => lazyAnd (checkParts B Z A H m q) (lazyAnd s1 s2)) r)) = true := h
    rw [lazyAnd_eq, lazyAnd_eq, Bool.and_eq_true, Bool.and_eq_true] at h3
    change checkParts B Z A H m (Bool.rec (Bool.rec (r.find κ) (l.find κ) (Nat.ble κ key)) q
      (Nat.beq κ key)) = true
    rcases Nat.beq κ key with _ | _
    · rcases Nat.ble κ key with _ | _
      · exact h2 h3.2.2
      · exact h1 h3.2.1
    · exact h3.1

/-- **The size of an entry of a column.** -/
theorem totalSize_entry_le {B Z A b : ℕ} {G : ColumnGroup}
    (h : checkColumnPlaces B Z A b G = true) (x k κ : ℕ) :
    totalSize x (G.entry B k κ) ≤ columnSize Z A b x := by
  have h2 := (partsFit_find h).2 κ
  have hν := isSize_totalSize x
  rw [ColumnGroup.entry]
  generalize G.find κ = q at h2 ⊢
  induction q with
  | z =>
    rw [ColumnParts.pol, hν.zero]
    exact Nat.zero_le _
  | c u o a z q l ih =>
    obtain ⟨⟨h3, h4, rfl, h5⟩, h6⟩ := h2
    rw [ColumnParts.pol]
    split_ifs
    · refine (hν.mul_le _ _).trans ?_
      have h7 := hν.pow_le (X : Pol2) o
      rw [totalSize_X, one_pow] at h7
      refine (Nat.mul_le_mul_right _ h7).trans ?_
      rw [Nat.one_mul]
      refine (totalSize_pol_le x h5).trans ?_
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) (pointSum_mono x h4)
    · exact ih h6

/-! ### The steps of the sum -/

/-- The first powers of `e` in the number of an entry, without the offsets. -/
private theorem orderValue_modEq {B nz Z b z : ℕ} {q : OrderList} (hB : 1 ≤ B) (hz : z ≤ Z)
    (hZ : Z ≤ nz) (h : OrdersFit B b z q) (m t : ℕ) :
    ((orderValue (B * nz) q t % 2 ^ (B * nz * min (orderCount q) m) + t : ℕ) : ℤ) -
      (blockBias ⟨B, nz⟩ B z (min (orderCount q) m) + t : ℕ) ≡
        ev ((2 ^ B : ℕ) : ℤ) (2 ^ (B * nz)) (q.pol B z) [ZMOD 2 ^ (B * nz * m)] := by
  obtain ⟨h1, h2⟩ := orderValue_eq (nz := nz) (hz.trans hZ) t h
  rw [blockBias_eq hB le_rfl (hz.trans hZ), ← h2]
  generalize orderValue (B * nz) q t = v at h1
  generalize ∑ i ∈ range z, 2 ^ (B - 1) * 2 ^ (B * i) = w
  generalize orderCount q = a at h1
  push_cast
  rw [add_sub_add_right_eq_sub]
  rcases Nat.le_total a m with h3 | h3
  · rw [Nat.min_eq_left h3, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h1)]
  · rw [Nat.min_eq_right h3]
    refine (Int.mod_modEq _ _).sub (Int.ModEq.mul_left _ ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [Finset.sum_range_add]
    simp only [Nat.mul_add, pow_add, ← Finset.mul_sum]
    exact (Int.modEq_iff_dvd.2 (by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl))

/-- **One product.** -/
private theorem addProduct_modEq {B nz Z b z a : ℕ} {q : OrderList} (hB : 1 ≤ B)
    (hz : z ≤ Z) (hZ : Z ≤ nz) (ha : orderCount q = a) (hq : OrdersFit B b z q)
    (n t D o s₁ s₂ : ℕ) :
    ∃ r₁ r₂ : ℕ, (∀ c, addProduct B nz (B * nz) n t D o a z q s₁ s₂ c = c r₁ r₂) ∧ (r₁ : ℤ) - r₂ ≡
      s₁ - s₂ + D * ev ((2 ^ B : ℕ) : ℤ) (2 ^ (B * nz)) (X ^ o * q.pol B z)
        [ZMOD 2 ^ (B * nz * n)] := by
  set F := B * nz with hF
  set a' := min a (n - o) with ha'
  set v := orderValue F q t % 2 ^ (F * a') + t with hv
  set w := blockBias ⟨B, nz⟩ B z a' + t with hw
  set p := (D % 2 ^ (F * (n - o)) * distance v w) <<< (F * o) with hp
  have h1 (c : ℕ → ℕ → Bool) : addProduct B nz F n t D o a z q s₁ s₂ c =
      Bool.rec (c s₁ (s₂ + p)) (c (s₁ + p) s₂) (Nat.ble w v) := by
    simp only [addProduct, evalFirst_eq, rec_ble_eq_min]
    rfl
  have h2 : (v : ℤ) - w ≡ ev ((2 ^ B : ℕ) : ℤ) (2 ^ F) (q.pol B z) [ZMOD 2 ^ (F * (n - o))] :=
    by subst ha; exact orderValue_modEq hB hz hZ hq (n - o) t
  have h3 : ((D % 2 ^ (F * (n - o)) : ℕ) : ℤ) * (v - w) * 2 ^ (F * o) ≡
      D * ev ((2 ^ B : ℕ) : ℤ) (2 ^ F) (X ^ o * q.pol B z)
        [ZMOD 2 ^ (F * n)] := by
    have h4 : ev ((2 ^ B : ℕ) : ℤ) (2 ^ F) (X : Pol2) = 2 ^ F := RowCert.ev_py _ _
    rw [map_mul, map_pow, h4, ← pow_mul, mul_comm ((2 : ℤ) ^ (F * o)), ← mul_assoc]
    have h5 : ((D % 2 ^ (F * (n - o)) : ℕ) : ℤ) ≡ D [ZMOD 2 ^ (F * (n - o))] := by
      push_cast
      exact Int.mod_modEq _ _
    have h6 := (h5.mul h2).mul_right' (c := 2 ^ (F * o))
    rw [← pow_add, ← Nat.mul_add] at h6
    exact h6.of_dvd (pow_dvd_pow 2 (Nat.mul_le_mul_left F (by omega)))
  rcases h4 : Nat.ble w v with _ | _
  · refine ⟨s₁, s₂ + p, fun c => by rw [h1, h4], ?_⟩
    have h5 : v ≤ w := Nat.le_of_not_le fun h5 => by
      rw [Nat.ble_eq_true_of_le h5] at h4
      exact Bool.noConfusion h4
    have h6 : (p : ℤ) = -(((D % 2 ^ (F * (n - o)) : ℕ) : ℤ) * (v - w) * 2 ^ (F * o)) := by
      rw [hp, Nat.shiftLeft_eq, show distance v w = w - v by
        change v - w + (w - v) = w - v
        omega]
      push_cast [Nat.cast_sub h5]
      ring
    rw [Nat.cast_add, h6, show (s₁ : ℤ) - (s₂ + -(((D % 2 ^ (F * (n - o)) : ℕ) : ℤ) * (v - w) *
      2 ^ (F * o))) = s₁ - s₂ + ((D % 2 ^ (F * (n - o)) : ℕ) : ℤ) * (v - w) * 2 ^ (F * o) by ring]
    exact h3.add_left _
  · refine ⟨s₁ + p, s₂, fun c => by rw [h1, h4], ?_⟩
    have h5 : w ≤ v := Nat.le_of_ble_eq_true h4
    have h6 : (p : ℤ) = ((D % 2 ^ (F * (n - o)) : ℕ) : ℤ) * (v - w) * 2 ^ (F * o) := by
      rw [hp, Nat.shiftLeft_eq, show distance v w = v - w by
        change v - w + (w - v) = v - w
        omega]
      push_cast [Nat.cast_sub h5]
      ring
    rw [Nat.cast_add, h6, add_sub_right_comm]
    exact h3.add_left _

/-- The sum of the products for the column `k` over a list of entries, for a value `f` of the
polynomials. -/
private noncomputable def hitsValue (B : ℕ) (f : Pol2 → ℤ) (k : ℕ) : Hits → ℤ
  | .z => 0
  | .c _ D q l => D * f (q.pol B k) + hitsValue B f k l

/-- All entries in a list fit into their places. -/
private def HitsFit (B Z A b : ℕ) : Hits → Prop
  | .z => True
  | .c _ _ q l => PartsFit B Z A b q ∧ HitsFit B Z A b l

/-- The sum over the entries with a label in the group. -/
private theorem columnSum_modEq_hits {B nz Z A b : ℕ} (hB : 1 ≤ B)
    (hZ : Z ≤ nz) (n k : ℕ) : ∀ {h : Hits},
    HitsFit B Z A b h → ∀ s₁ s₂ : ℕ, ∃ r₁ r₂ : ℕ,
      (∀ c, (Hits.rec (motive := fun _ => ℕ → ℕ → Bool) c (fun t D q _ ih s1 s2 =>
        ColumnParts.rec (ih s1 s2) (fun u' o a z q _ next =>
          Bool.rec next (addProduct B nz (B * nz) n t D o a z q s1 s2 ih) (Nat.beq k u')) q)
            h s₁ s₂ : Bool) = c r₁ r₂) ∧
      (r₁ : ℤ) - r₂ ≡ s₁ - s₂ + hitsValue B (ev ((2 ^ B : ℕ) : ℤ) (2 ^ (B * nz))) k h
        [ZMOD 2 ^ (B * nz * n)]
  | .z, _, s₁, s₂ => ⟨s₁, s₂, fun _ => rfl, by rw [hitsValue, add_zero]⟩
  | .c t D q l, hq, s₁, s₂ => by
    obtain ⟨hq, hl⟩ := hq
    have ih := columnSum_modEq_hits hB hZ n k hl
    rw [hitsValue]
    induction q with
    | z =>
      obtain ⟨r₁, r₂, h1, h2⟩ := ih s₁ s₂
      refine ⟨r₁, r₂, h1, ?_⟩
      rwa [ColumnParts.pol, map_zero, mul_zero, zero_add]
    | c u o a z q l ih2 =>
      obtain ⟨⟨-, h3, h4, h5⟩, h8⟩ := hq
      by_cases h9 : k = u
      · obtain ⟨p₁, p₂, h1, h2⟩ := addProduct_modEq hB h3 hZ h4 h5 n t D o s₁ s₂
        obtain ⟨r₁, r₂, h10, h11⟩ := ih p₁ p₂
        refine ⟨r₁, r₂, fun c => ?_, ?_⟩
        · rw [← h10 c]
          simp only [h9, Nat.beq_refl]
          exact h1 _
        · rw [ColumnParts.pol, ite_eq_left h9, ← add_assoc]
          exact h11.trans (h2.add_right _)
      · obtain ⟨r₁, r₂, h1, h2⟩ := ih2 h8
        refine ⟨r₁, r₂, fun c => ?_, ?_⟩
        · rw [← h1 c]
          have h10 : Nat.beq k u = false :=
            Bool.eq_false_iff.2 fun h => h9 (Nat.eq_of_beq_eq_true h)
          simp only [h10]
        · rwa [ColumnParts.pol, ite_eq_right h9]

/-- The sum of the products for the column `k` of a group over all entries of a row. -/
private noncomputable def residuesValue (f : ℕ → ℤ) : RowResidues → ℤ
  | .z => 0
  | .c κ D l => D * f κ + residuesValue f l

/-- The entries with a label in the group have the same sum as all entries. -/
private theorem rowHits_value {B Z A b : ℕ} {G : ColumnGroup}
    (hG : checkColumnPlaces B Z A b G = true) (f : Pol2 →+* ℤ) : ∀ (l : RowResidues) (h₀ : Hits),
    HitsFit B Z A b h₀ → ∃ h : Hits, HitsFit B Z A b h ∧
      (∀ c, (RowResidues.rec (motive := fun _ => Hits → Bool) c (fun k D _ ih h =>
        ColumnParts.rec (ih h) (fun u o a z q l _ => evalFirst (Nat.mod k 65521) fun t =>
          ih (.c t D (.c u o a z q l) h)) (G.find k)) l h₀ : Bool) = c h) ∧
      ∀ k, hitsValue B f k h = residuesValue (fun κ => f (G.entry B k κ)) l + hitsValue B f k h₀
  | .z, h₀, h1 => ⟨h₀, h1, fun _ => rfl, fun _ => (zero_add _).symm⟩
  | .c κ D l, h₀, h1 => by
    have h2 := (partsFit_find hG).2 κ
    rcases h3 : G.find κ with _ | ⟨u, o, a, z, q, l₁⟩
    · obtain ⟨h, h4, h5, h6⟩ := rowHits_value hG f l h₀ h1
      refine ⟨h, h4, fun c => ?_, fun k => ?_⟩
      · rw [← h5 c]
        simp only [h3]
      · rw [h6, residuesValue, ColumnGroup.entry, h3, ColumnParts.pol, map_zero, mul_zero, zero_add]
    · rw [h3] at h2
      obtain ⟨h, h4, h5, h6⟩ := rowHits_value hG f l
        (.c (κ % 65521) D (.c u o a z q l₁) h₀) ⟨h2, h1⟩
      refine ⟨h, h4, fun c => ?_, fun k => ?_⟩
      · rw [← h5 c]
        simp only [h3, evalFirst_eq]
        rfl
      · rw [h6, residuesValue, hitsValue, ColumnGroup.entry, h3]
        ring

/-- **The sums over the entries of a row.** `l` are the residues of the coefficients, `h` the
entries with a label in the group, and `s₁ - s₂` is the value of the product of the row with the
column `k`, modulo a power of `e`. -/
theorem columnSum_modEq {Fs : ℕ → Factor} {B nz n1 : ℕ} {R : ProductRow}
    (hp : ∀ a < R.V.n, checkEntryPlaces B nz n1 R a = true)
    (hd : ∀ a < R.V.n, ∀ d ∈ nodeCodes R.T (R.depth a) (R.node a), d / 32 < 64)
    (ho : factorsOrdered Fs (2 ^ B) (B * nz) = true) :
    ∃ l : RowResidues, (∀ c, rowResidues Fs B nz (B * nz) n1 R c = c l) ∧
      ∀ (G : ColumnGroup) (Z A b : ℕ), Z ≤ nz → checkColumnPlaces B Z A b G = true →
        ∃ h : Hits, (∀ c, rowHits G l c = c h) ∧ ∀ k, ∀ n ≤ n1, ∃ s₁ s₂ : ℕ,
          (∀ c, columnSum B nz (B * nz) n k h c = c s₁ s₂) ∧ (s₁ : ℤ) - s₂ ≡
            ev ((2 ^ B : ℕ) : ℤ) (2 ^ (B * nz)) (∑ a ∈ range R.V.n,
              R.numerator Fs a * G.entry B k (R.label a)) [ZMOD 2 ^ (B * nz * n)] := by
  classical
  set F := B * nz with hF
  set f : Pol2 →+* ℤ := ev ((2 ^ B : ℕ) : ℤ) (2 ^ F) with hf
  set D : ℕ → ℕ := fun p => coefficientResidue Fs B nz F R.K R.T R.C n1 R.V.B R.V.x p with hD
  have h1 : ∀ (N : ℕ) (l₀ : RowResidues), ∃ l : RowResidues,
      (∀ c, (Nat.rec (motive := fun _ => RowResidues → Bool) c (fun p ih l =>
        evalFirst (Nat.mod (columnAndPowers R.V.x p) (twoPow 64)) fun k =>
          ih (.c k (D p) l)) N l₀ : Bool) = c l) ∧
      ∀ g : ℕ → ℤ, residuesValue g l =
        ∑ a ∈ range N, (D a : ℤ) * g (R.label a) + residuesValue g l₀ := by
    intro N
    induction N with
    | zero => exact fun l₀ => ⟨l₀, fun _ => rfl, fun g => by simp⟩
    | succ N ih =>
      intro l₀
      obtain ⟨l, h2, h3⟩ := ih (.c (R.label N) (D N) l₀)
      refine ⟨l, fun c => ?_, fun g => ?_⟩
      · rw [← h2 c]
        simp only [evalFirst_eq]
        rfl
      · rw [h3, residuesValue, Finset.sum_range_succ, add_assoc]
  obtain ⟨l, h2, h3⟩ := h1 R.V.n .z
  refine ⟨l, h2, fun G Z A b hZ hG => ?_⟩
  obtain ⟨h, h4, h5, h6⟩ := rowHits_value hG f l .z trivial
  refine ⟨h, h5, fun k n hn => ?_⟩
  obtain ⟨hB, -⟩ := partsFit_find hG
  obtain ⟨s₁, s₂, h7, h8⟩ := columnSum_modEq_hits hB hZ n k h4 0 0
  refine ⟨s₁, s₂, h7, h8.trans ?_⟩
  rw [h6, h3, hitsValue, residuesValue, add_zero, add_zero, map_sum, Nat.cast_zero, sub_zero,
    zero_add]
  refine Int.modEq_iff_dvd.2 ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun a ha => Int.modEq_iff_dvd.1 ?_
  rw [map_mul]
  have h9 := coefficientResidue_modEq (hp a (mem_range.1 ha)) ho (hd a (mem_range.1 ha))
  exact (h9.of_dvd (pow_dvd_pow 2 (Nat.mul_le_mul_left F hn))).mul_right _

end QED.Algebra.RatCert.Replay

end
