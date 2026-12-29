/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LimitSums
public import QED.FourLoop.GroupV.Path.RowDenominators

/-!
# The test of the products of a row with the new columns

`checkProducts` compares, at one point `z = 2 ^ B` and `e = 2 ^ (B nz)`, the products of a stored
row with the new columns and the stored limits. The coefficients of the difference are so small that
this one point is enough (`sizeAt_difference_lt`). `ProductIdentity.of_check` is the identity of
polynomials that follows.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset Polynomial
open QED.Algebra.RowCert (Pol2 ev)

/-- Both parts of a test. -/
private theorem both {a b : Bool} (h : lazyAnd a b = true) : a = true ∧ b = true := by
  rwa [lazyAnd_eq, Bool.and_eq_true] at h

/-! ### Sizes -/

/-- A bound of the sum of the sizes of the numerators of a row. -/
noncomputable def rowSize (Fs : Nat → Factor) (x : Nat) (R : ProductRow) : Nat :=
  Nat.rec (nat_lit 0) (fun p s => Nat.add (entrySize Fs x R p) s) R.V.n

/-- A bound of the size of a product with the first `n` codes in `C`. -/
noncomputable def codeSize (Fs : Nat → Factor) (x n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => nat_lit 1) (fun _ ih C => Nat.rec (nat_lit 1)
    (fun d _ => evalFirst (Nat.succ d) fun d => Nat.mul (Nat.pow (factorSize Fs x
      (Nat.div d (nat_lit 32))) (Nat.mod d (nat_lit 32))) (ih (Nat.shiftRight C (nat_lit 11))))
        (Nat.mod C (nat_lit 2048))) n

/-- A bound of the size of the entries of a row of limits together. -/
noncomputable def limitSize (x : Nat) (Y : LimitRow) : Nat := LimitRow.rec (fun n h _ _ _ =>
  Nat.rec (nat_lit 0) (fun p s =>
    evalFirst (bitField h (Nat.add (Nat.mul (nat_lit 96) p) (nat_lit 16)) (nat_lit 16)) fun w =>
    evalFirst (bitField h (Nat.add (Nat.mul (nat_lit 96) p) (nat_lit 32)) (nat_lit 16)) fun z =>
    evalFirst (Nat.mul (twoPow (Nat.pred w)) (pointSum x z)) fun t =>
      Bool.rec t s (Nat.ble t s)) n) Y

/-- The difference that has to vanish is smaller than `M` at `x`, for a row and all columns with a
size of at most `β`. -/
noncomputable def checkSize (Fs : Nat → Factor) (x M β : Nat) (R : ProductRow) (L : RowLimit) :
    Bool :=
  Nat.ble (Nat.succ (Nat.add (Nat.mul (rowSize Fs x R) β)
    (Nat.mul (Nat.mul L.g (codeSize Fs x (nat_lit 64) L.C)) (limitSize x L.Y)))) M

/-- The size of the row. -/
private theorem rowSize_eq (Fs : ℕ → Factor) (x : ℕ) (R : ProductRow) :
    rowSize Fs x R = ∑ a ∈ range R.V.n, entrySize Fs x R a := by
  rw [rowSize]
  induction R.V.n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact Nat.add_comm _ _

/-- The size of the common factor. -/
private theorem sizeAt_zeroPolynomial_le (Fs : ℕ → Factor) (x C : ℕ) :
    sizeAt x (zeroPolynomial Fs C) ≤ codeSize Fs x 64 C := by
  have hν := isSize_sizeAt x
  have h0 (f : ℕ) : sizeAt x ((Fs f).pol.coeff 0) ≤ factorSize Fs x f := by
    refine le_trans ?_ (totalSize_factor Fs x f)
    by_cases h : (0 : ℕ) ∈ (Fs f).pol.support
    · have h1 := Finset.single_le_sum (f := fun j => sizeAt x ((Fs f).pol.coeff j) * 1 ^ j)
        (fun _ _ => Nat.zero_le _) h
      rw [one_pow, Nat.mul_one] at h1
      exact h1
    · rw [notMem_support_iff.1 h, hν.zero]
      exact Nat.zero_le _
  have h1 (n) : ∀ C, sizeAt x (codeProduct (fun i => (Fs i).pol.coeff 0) (powerCodes n C)) ≤
      codeSize Fs x n C := by
    induction n with
    | zero => exact fun C => (hν.one).le
    | succ n ih =>
      intro C
      have h2 : codeSize Fs x (n + 1) C = Nat.rec (motive := fun _ => ℕ) 1 (fun d _ =>
          factorSize Fs x ((d + 1) / 32) ^ ((d + 1) % 32) * codeSize Fs x n (C >>> 11))
            (C % 2048) := by
        simp only [codeSize, evalFirst_eq]
        rfl
      rw [h2, powerCodes]
      rcases C % 2048 with _ | d
      · exact (hν.one).le
      · rw [ite_eq_right (Nat.succ_ne_zero d), codeProduct_cons]
        exact (hν.mul_le _ _).trans (Nat.mul_le_mul
          ((hν.pow_le _ _).trans (Nat.pow_le_pow_left (h0 _) _)) (ih _))
  exact h1 64 C

/-- The larger one of two numbers. -/
private theorem rec_ble_eq_max (a b : ℕ) : (Bool.rec a b (Nat.ble a b) : ℕ) = max a b := by
  rcases h : Nat.ble a b with _ | _
  · refine (max_eq_left (Nat.le_of_not_le fun h1 => ?_)).symm
    rw [Nat.ble_eq_true_of_le h1] at h
    exact Bool.noConfusion h
  · exact (max_eq_right (Nat.le_of_ble_eq_true h)).symm

/-- The size of the limits. -/
private theorem sizeAt_limit_le {B nz : ℕ} {Y : LimitRow} (h : checkLimitPlaces B nz Y = true)
    (x k : ℕ) : sizeAt x (Y.numerator k) ≤ limitSize x Y := by
  rcases numerator_of_checkLimitPlaces h k with h1 | ⟨p, hp, h1, h2⟩
  · rw [h1, (isSize_sizeAt x).zero]
    exact Nat.zero_le _
  rw [h1]
  refine (h2 x).trans ?_
  have h3 : limitSize x Y = Nat.rec 0 (fun p s =>
      max (2 ^ (Y.width p - 1) * pointSum x (Y.places p)) s) Y.n := by
    obtain ⟨n, b, y, K, E⟩ := Y
    simp only [limitSize, evalFirst_eq]
    congr 1
    funext p s
    exact rec_ble_eq_max _ _
  rw [h3]
  generalize Y.n = n at hp ⊢
  induction n with
  | zero => exact absurd hp p.not_lt_zero
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
    · exact (ih hp).trans (le_max_right _ _)
    · exact le_max_left _ _

/-- **The size of the difference** between the product of a row with a column and its lowest
term. -/
theorem sizeAt_difference_lt {Fs : ℕ → Factor} {x M β B nz n1 : ℕ} {R : ProductRow}
    {L : RowLimit} (hp : ∀ a < R.V.n, checkEntryPlaces B nz n1 R a = true)
    (hl : checkLimitPlaces B nz L.Y = true) (h : checkSize Fs x M β R L = true)
    {v : ℕ → Pol2} (hv : ∀ κ, totalSize x (v κ) ≤ β) (n i k : ℕ) :
    sizeAt x ((∑ a ∈ range R.V.n, R.numerator Fs a * v (R.label a) - X ^ n *
      Polynomial.C ((L.g : ℤ[X]) * zeroPolynomial Fs L.C * L.Y.numerator k)).coeff i) < M := by
  have hν := isSize_sizeAt x
  have h1 : rowSize Fs x R * β + L.g * codeSize Fs x 64 L.C * limitSize x L.Y < M :=
    Nat.le_of_ble_eq_true h
  refine lt_of_le_of_lt ?_ h1
  rw [coeff_sub, finsetSum_coeff, rowSize_eq, Finset.sum_mul]
  refine (hν.sub_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (hν.sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    exact (sizeAt_coeff_mul_le (sizeAt_numerator_le (hp a (mem_range.1 ha))) _ i).trans
      (Nat.mul_le_mul_left _ (hv _))
  · have h2 : sizeAt x ((L.g : ℤ[X]) * zeroPolynomial Fs L.C * L.Y.numerator k) ≤
        L.g * codeSize Fs x 64 L.C * limitSize x L.Y := by
      refine (hν.mul_le _ _).trans (Nat.mul_le_mul ((hν.mul_le _ _).trans
        (Nat.mul_le_mul ?_ (sizeAt_zeroPolynomial_le Fs x _))) (sizeAt_limit_le hl x k))
      have h3 : ((L.g : ℤ[X])).support ⊆ {0} := by
        rw [← map_natCast (Polynomial.C : ℤ →+* ℤ[X])]
        exact support_C_subset _
      rw [sizeAt_eq_sum h3, Finset.sum_singleton]
      simp
    rw [coeff_X_pow_mul', coeff_C]
    split_ifs
    · exact h2
    · rw [hν.zero]
      exact Nat.zero_le _
    · rw [hν.zero]
      exact Nat.zero_le _

/-! ### The product at one point -/

/-- **The test of the places and sizes** of a row; `s` is at least the power of `e` in each group of
columns; `Z`, `A` and `b` are the bounds of `checkColumns`. -/
noncomputable def checkRowPlaces (Fs : Nat → Factor) (B nz Z A b s : Nat) (R : ProductRow)
    (L : RowLimit) : Bool :=
  lazyAnd (Nat.ble Z nz) (lazyAnd (evalFirst (Nat.succ (Nat.add R.m s)) fun n1 =>
    Nat.rec true (fun p t => lazyAnd (checkEntryPlaces B nz n1 R p) t) R.V.n)
  (lazyAnd (checkLimitPlaces B nz L.Y)
  (lazyAnd (evalFirst (columnSize Z A b (twoPow B)) fun β =>
      checkSize Fs (twoPow B) (twoPow (Nat.mul B nz)) β R L)
    (evalFirst (columnSize Z A b (nat_lit 1)) fun β =>
      checkSize Fs (nat_lit 1) (Nat.pred (twoPow B)) β R L))))

/-- **The test of the columns**, once for all rows. The entries have at most `A` powers of `e` and
`Z` powers of `z`, with digits of `b` bits. -/
noncomputable def checkColumns (Gs : ColumnGroupList) (B Z A b s : Nat) : Bool :=
  ColumnGroupList.rec true (fun G _ t => lazyAnd (checkColumnPlaces B Z A b G)
    (lazyAnd (Nat.ble G.s s) t)) Gs

/-- A group of columns in a list. -/
def ColumnGroupList.Has (G : ColumnGroup) : ColumnGroupList → Prop
  | .z => False
  | .c G' l => G = G' ∨ l.Has G

/-- A test of all groups in a list. -/
private theorem of_columnGroupList {f : ColumnGroup → Bool → Bool} {Q : ColumnGroup → Prop}
    (hf : ∀ G s, f G s = true → s = true ∧ Q G) {G : ColumnGroup} :
    ∀ {Gs : ColumnGroupList}, (ColumnGroupList.rec true (fun G _ t => f G t) Gs : Bool) = true →
      Gs.Has G → Q G
  | .z, _, hG => hG.elim
  | .c G' _, h, hG => by
    obtain ⟨h1, h2⟩ := hf G' _ h
    rcases hG with rfl | hG
    · exact h2
    · exact of_columnGroupList hf h1 hG

/-- The meaning of the test of the places and sizes. -/
private theorem parts_of_checkRowPlaces {Fs : ℕ → Factor} {B nz Z A b s : ℕ} {R : ProductRow}
    {L : RowLimit} (h : checkRowPlaces Fs B nz Z A b s R L = true) : Z ≤ nz ∧
    (∀ a < R.V.n, checkEntryPlaces B nz (R.m + s + 1) R a = true) ∧
      checkLimitPlaces B nz L.Y = true ∧ checkSize Fs (2 ^ B) (2 ^ (B * nz))
        (columnSize Z A b (2 ^ B)) R L = true ∧
          checkSize Fs 1 (2 ^ B - 1) (columnSize Z A b 1) R L = true := by
  obtain ⟨h0, h⟩ := both h
  obtain ⟨h1, h2⟩ := both h
  obtain ⟨h3, h4⟩ := both h2
  rw [evalFirst_eq] at h1
  rw [evalFirst_eq, evalFirst_eq] at h4
  exact ⟨Nat.le_of_ble_eq_true h0, forall_of_rec
    (Q := fun a => checkEntryPlaces B nz (R.m + s + 1) R a = true)
    (f := fun a t => lazyAnd (checkEntryPlaces B nz (R.m + s + 1) R a) t)
    (fun _ _ h5 => (both h5).symm) h1, h3, both h4⟩

/-- The meaning of the test of the columns. -/
private theorem parts_of_checkColumns {Gs : ColumnGroupList} {B Z A b s : ℕ}
    (h : checkColumns Gs B Z A b s = true) {G : ColumnGroup} (hG : Gs.Has G) :
    checkColumnPlaces B Z A b G = true ∧ G.s ≤ s :=
  of_columnGroupList (Q := fun G => checkColumnPlaces B Z A b G = true ∧ G.s ≤ s)
    (fun _ _ h1 => ⟨(both (both h1).2).2, (both h1).1, Nat.le_of_ble_eq_true (both (both h1).2).1⟩)
      h hG

/-- The meaning of `checkSum`. -/
private theorem modEq_of_checkSum {F n g q r₁ r₂ s₁ s₂ : ℕ}
    (h : checkSum F n g q r₁ r₂ s₁ s₂ = true) :
    (s₁ : ℤ) - s₂ ≡ (-1) ^ q * g * (r₁ - r₂) * 2 ^ (F * n) [ZMOD 2 ^ (F * (n + 1))] := by
  have h1 : (Nat.rec (Nat.beq ((s₁ + (g * r₂) <<< (F * n)) % 2 ^ (F * (n + 1)))
      ((s₂ + (g * r₁) <<< (F * n)) % 2 ^ (F * (n + 1)))) (fun _ _ => Nat.beq
        ((s₁ + (g * r₁) <<< (F * n)) % 2 ^ (F * (n + 1)))
          ((s₂ + (g * r₂) <<< (F * n)) % 2 ^ (F * (n + 1)))) (q % 2) : Bool) = true := by
    simp only [checkSum, evalFirst_eq] at h
    exact h
  have h2 {a b M : ℕ} (h : Nat.beq (a % M) (b % M) = true) : (a : ℤ) ≡ b [ZMOD M] :=
    Int.natCast_modEq_iff.2 (Nat.eq_of_beq_eq_true h)
  simp only [Nat.shiftLeft_eq] at h1
  rcases Nat.mod_two_eq_zero_or_one q with h3 | h3
  · rw [h3] at h1
    have h4 := (h2 h1).sub_right ((s₂ : ℤ) + (g * r₂ * 2 ^ (F * n) : ℕ))
    push_cast at h4
    rw [Even.neg_one_pow (Nat.even_iff.2 h3), one_mul]
    convert h4 using 1 <;> ring
  · rw [h3] at h1
    have h4 := (h2 h1).sub_right ((s₂ : ℤ) + (g * r₁ * 2 ^ (F * n) : ℕ))
    push_cast at h4
    rw [Odd.neg_one_pow (Nat.odd_iff.2 h3)]
    convert h4 using 1 <;> ring

/-- The test of a row calls the test of each group with the residues of the row. -/
private theorem checkProducts_eq (Fs : ℕ → Factor) (Gs : ColumnGroupList) (B nz s : ℕ)
    (R : ProductRow) (L : RowLimit) : checkProducts Fs Gs B nz s R L =
      rowResidues Fs B nz (B * nz) (R.m + s + 1) R fun l => ColumnGroupList.rec true
        (fun G _ t => lazyAnd (checkGroup Fs G B nz (B * nz) R.m l L) t) Gs := by
  obtain ⟨V, K, E, T, C, m⟩ := R
  simp only [checkProducts, evalFirst_eq]
  rfl

/-- The test of a group, with all numbers that are computed first. -/
private theorem checkGroup_eq (Fs : ℕ → Factor) (G : ColumnGroup) (B nz F m : ℕ) (l : RowResidues)
    (L : RowLimit) : checkGroup Fs G B nz F m l L =
      rowHits G l fun h => zeroProduct Fs (2 ^ B) L.C L.g fun g q =>
        limitSum G.k0 G.n B F L.Y fun r₁ r₂ => Nat.rec true (fun u t => lazyAnd
          (columnSum B nz F (m + G.s + 1) u h fun s₁ s₂ => checkSum F (m + G.s) g q
            (bitField r₁ (F * u) F) (bitField r₂ (F * u) F) s₁ s₂) t) G.n := by
  obtain ⟨k0, N, s, rows⟩ := G
  obtain ⟨Y, C, g⟩ := L
  simp only [checkGroup, evalFirst_eq]
  rfl

/-- **The product of a row with a column at one point.** -/
theorem dvd_of_checkProducts {Fs : ℕ → Factor} {Gs : ColumnGroupList} {B nz Z A b s : ℕ}
    {R : ProductRow} {L : RowLimit} (hR : checkCofactors R = true)
    (hcol : checkColumns Gs B Z A b s = true) (hpl : checkRowPlaces Fs B nz Z A b s R L = true)
    (ho : factorsOrdered Fs (2 ^ B) (B * nz) = true) (h : checkProducts Fs Gs B nz s R L = true)
    {G : ColumnGroup} (hG : Gs.Has G) {k : ℕ} (hk : k < G.n) :
    (2 : ℤ) ^ (B * nz * (R.m + G.s + 1)) ∣ ev ((2 ^ B : ℕ) : ℤ) (2 ^ (B * nz))
      (∑ a ∈ range R.V.n, R.numerator Fs a * G.entry B k (R.label a) - X ^ (R.m + G.s) *
        Polynomial.C ((L.g : ℤ[X]) * zeroPolynomial Fs L.C * L.Y.numerator (G.k0 + k))) := by
  obtain ⟨hZ, hp, hl, -⟩ := parts_of_checkRowPlaces hpl
  obtain ⟨hG1, hG2⟩ := parts_of_checkColumns hcol hG
  -- the residues of the row, and the entries with a label in the group
  obtain ⟨l, h3, h4⟩ := columnSum_modEq hp (codes_lt_of_checkCofactors hR) ho
  obtain ⟨hits, h5, h6⟩ := h4 G Z A b hZ hG1
  rw [checkProducts_eq, h3] at h
  have h7 : checkGroup Fs G B nz (B * nz) R.m l L = true :=
    of_columnGroupList (Q := fun G => checkGroup Fs G B nz (B * nz) R.m l L = true)
      (fun _ _ h8 => (both h8).symm) h hG
  -- the limits and the common factor
  obtain ⟨g', q, h8, h9⟩ := zeroProduct_eq Fs (2 ^ B) L.C L.g
  obtain ⟨r₁, r₂, h10, h11⟩ := limitSum_eq hl G.k0 G.n
  obtain ⟨s₁, s₂, h12, h13⟩ := h6 k (R.m + G.s + 1) (by omega)
  rw [checkGroup_eq, h5, h8, h10] at h7
  have h14 := forall_of_rec (Q := fun u => columnSum B nz (B * nz) (R.m + G.s + 1) u hits
    (fun s₁ s₂ => checkSum (B * nz) (R.m + G.s) g' q (bitField r₁ (B * nz * u) (B * nz))
      (bitField r₂ (B * nz * u) (B * nz)) s₁ s₂) = true) (fun _ _ h14 => (both h14).symm) h7 k hk
  beta_reduce at h14
  rw [h12] at h14
  have h15 := h13.symm.trans (modEq_of_checkSum h14)
  rw [h11 k hk, h9] at h15
  refine (Int.modEq_iff_dvd.1 h15.symm).trans (dvd_of_eq ?_)
  have h16 (p : ℤ[X]) : ev ((2 ^ B : ℕ) : ℤ) (2 ^ (B * nz)) (Polynomial.C p) =
      p.eval ((2 ^ B : ℕ) : ℤ) := by
    rw [ev, coe_eval₂RingHom, eval₂_C, Int.castRingHom_int, coe_eval₂RingHom, eval₂_id]
  have h17 : ev ((2 ^ B : ℕ) : ℤ) (2 ^ (B * nz)) (X : Pol2) = 2 ^ (B * nz) := RowCert.ev_py _ _
  rw [map_sub, map_mul, map_pow, h16, h17, ← pow_mul, eval_mul, eval_mul, eval_natCast]
  ring

/-- **The lowest term of the product of a row with a column**, from the tests. -/
theorem exists_eq_lowest_add_of_checkProducts {Fs : ℕ → Factor} {Gs : ColumnGroupList}
    {B nz Z A b s : ℕ} {R : ProductRow} {L : RowLimit} (hR : checkCofactors R = true)
    (hcol : checkColumns Gs B Z A b s = true) (hpl : checkRowPlaces Fs B nz Z A b s R L = true)
    (ho : factorsOrdered Fs (2 ^ B) (B * nz) = true) (h : checkProducts Fs Gs B nz s R L = true)
    {G : ColumnGroup} (hG : Gs.Has G) {k : ℕ} (hk : k < G.n) :
    ∃ q : Pol2, ∑ a ∈ range R.V.n, R.numerator Fs a * G.entry B k (R.label a) = X ^ (R.m + G.s) *
      Polynomial.C ((L.g : ℤ[X]) * zeroPolynomial Fs L.C * L.Y.numerator (G.k0 + k)) +
        X ^ (R.m + G.s + 1) * q := by
  obtain ⟨-, hp, hl, h1, h2⟩ := parts_of_checkRowPlaces hpl
  have h3 := totalSize_entry_le (parts_of_checkColumns hcol hG).1
  exact eq_lowest_add_of_dvd (dvd_of_checkProducts hR hcol hpl ho h hG hk)
    (fun i _ => sizeAt_difference_lt hp hl h1 (h3 _ k) _ i _)
    (fun i _ => sizeAt_difference_lt hp hl h2 (h3 1 k) _ i _)

end QED.Algebra.RatCert.Replay

namespace QED.FourLoop.GroupV.Path

open Filter Topology Finset Polynomial QED.DimReg
open QED.Algebra.RowCert (Side ev py)
open QED.Algebra.RatCert.Replay

/-- **The identity of polynomials** for a row and one new column, from the tests. -/
theorem ProductIdentity.of_check {Fs : ℕ → Factor} {Gs : ColumnGroupList} {B nz Z A b s : ℕ}
    {R : ProductRow} {L : RowLimit} {w i₀ : ℕ} (h0 : i₀ < 64) (hR : checkCofactors R = true)
    (hd : checkLimitDenominator i₀ R.K R.E R.m w L.g L.C L.Y.K L.Y.E = true)
    (hcol : checkColumns Gs B Z A b s = true) (hpl : checkRowPlaces Fs B nz Z A b s R L = true)
    (ho : factorsOrdered Fs (2 ^ B) (B * nz) = true) (h : checkProducts Fs Gs B nz s R L = true)
    {G : ColumnGroup} (hG : Gs.Has G) {k : ℕ} (hk : k < G.n) :
    ProductIdentity Fs i₀ R.V w (G.entry B k) G.s R.K R.E (fun a x y => ev x y (R.cofactor Fs a))
      ((L.g : ℤ[X]) * zeroPolynomial Fs L.C) (L.Y.numerator (G.k0 + k))
      (denominatorPoly Fs i₀ L.Y.K L.Y.E) :=
  .of_sum h0 hR hd (exists_eq_lowest_add_of_checkProducts hR hcol hpl ho h hG hk)

/-- **The tests of a row without the products**: cofactors, denominators, places and sizes, no
negative values of the factors, and no power of a factor that differs in the two tables. -/
noncomputable def checkRowSides (Fs : Nat → Factor) (i₀ mask B nz Z A b s w : Nat) (R : ProductRow)
    (L : RowLimit) : Bool :=
  lazyAnd (checkCofactors R) (lazyAnd (checkLimitDenominator i₀ R.K R.E R.m w L.g L.C L.Y.K L.Y.E)
    (lazyAnd (Nat.beq (Nat.land R.E mask) (nat_lit 0))
      (lazyAnd (factorsOrdered Fs (twoPow B) (Nat.mul B nz))
        (checkRowPlaces Fs B nz Z A b s R L))))

/-- The groups contain the columns `0, …, N - 1` in their order. -/
noncomputable def checkCover (Gs : ColumnGroupList) (N : Nat) : Bool :=
  ColumnGroupList.rec (motive := fun _ => Nat → Bool) (fun k => Nat.beq k N) (fun G _ ih k =>
    lazyAnd (Nat.beq G.k0 k) (evalFirst (Nat.add k G.n) ih)) Gs (nat_lit 0)

/-- Each column is in a group. -/
theorem exists_group_of_checkCover {Gs : ColumnGroupList} {N : ℕ} (h : checkCover Gs N = true)
    {k : ℕ} (hk : k < N) : ∃ G, Gs.Has G ∧ ∃ u < G.n, G.k0 + u = k := by
  suffices h1 : ∀ (Gs : ColumnGroupList) (k0 : ℕ), k0 ≤ k → (ColumnGroupList.rec
      (motive := fun _ => ℕ → Bool) (fun k => Nat.beq k N) (fun G _ ih k =>
        lazyAnd (Nat.beq G.k0 k) (evalFirst (Nat.add k G.n) ih)) Gs k0 : Bool) = true →
          ∃ G, Gs.Has G ∧ ∃ u < G.n, G.k0 + u = k from h1 Gs 0 k.zero_le h
  intro Gs
  induction Gs with
  | z => exact fun k0 h1 h2 => absurd (Nat.eq_of_beq_eq_true h2) (h1.trans_lt hk).ne
  | c G l ih =>
    intro k0 h1 h2
    obtain ⟨h3, h2⟩ := both h2
    rw [evalFirst_eq] at h2
    have h3 := Nat.eq_of_beq_eq_true h3
    rcases Nat.lt_or_ge k (k0 + G.n) with h4 | h4
    · exact ⟨G, .inl rfl, k - k0, by omega, by omega⟩
    · obtain ⟨G', h5, h6⟩ := ih _ h4 h2
      exact ⟨G', .inr h5, h6⟩

/-- **The limits of the products from the tests**, for all rows and columns. -/
theorem HasMatrixLimits.of_tests {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4)
    {F F₂ : ℕ → Factor} (hF₂ : Gen l fun d z => ∀ i < 64, ev (z : ℂ) ((d : ℂ) - 4) (F₂ i).pol ≠ 0)
    {i₀ : ℕ} (h0 : i₀ < 64) (he : (F₂ i₀).pol = py) (hF0 : checkFactorsAtFour F₂ i₀ 64 = true)
    {mask : ℕ} (hT : ∀ i < 64, factorPower mask i = 31 ∨ F i = F₂ i) {n N : ℕ} {hn : n ≤ N}
    {w : ℕ → ℕ} {κ : Fin N → ℕ} (hκ : Function.Injective κ) {R : ℕ → ProductRow}
    (columns : ∀ i < N + n, ∀ a < (R i).V.n, ∃ j, κ j = (R i).label a)
    -- the new columns, and the tests of the rows
    {Gs : ColumnGroupList} {B Z A b s : ℕ} (hcol : checkColumns Gs B Z A b s = true)
    (cover : checkCover Gs N = true) {L : ℕ → RowLimit} {nz : ℕ → ℕ}
    (sides : ∀ i < N + n, checkRowSides F₂ i₀ mask B (nz i) Z A b s (w i) (R i) (L i) = true)
    (products : ∀ i < N + n, checkProducts F₂ Gs B (nz i) s (R i) (L i) = true)
    -- the matrix of the limits
    {Row : Fin N → Side} {den : Fin n → ℕ} {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]}
    {c : Fin n → ℤ[X]} {M : Fin n → Fin N → ℤ[X]}
    (det_ne : (Matrix.of fun i k : Fin N => (L i).Y.numerator k).det ≠ 0)
    (factor_ne : ∀ i, c i ≠ 0) (system : ∀ i : Fin n, ∀ k : Fin N,
      c i * (L (N + i)).Y.numerator k = ∑ j : Fin N, M i j * (L j).Y.numerator k)
    (coefficient : ∀ i j : Fin n, M i (Fin.castLE hn j) *
      ((e i).comp (1 - X) * (den j : ℤ[X]) * denominatorPoly F₂ i₀ (L j).Y.K (L j).Y.E) =
        -2 * X * (den i : ℤ[X]) * (m i j).comp (1 - X) *
          (c i * denominatorPoly F₂ i₀ (L (N + i)).Y.K (L (N + i)).Y.E))
    (relation : ∀ i, ∀ j : Fin N, n ≤ j → Row j = [] ∨ M i j = 0) :
    ∃ V : Fin N → Fin N → ℝ → ℝ → ℂ, HasMatrixLimits l hn Row den e m
      (fun i j d z => (R i).V.coefficient F (κ j) (z : ℂ) ((d : ℂ) - 4) /
        denominator F₂ (z : ℂ) ((d : ℂ) - 4) 1 (w i)) V (fun i k => (L i).Y.numerator k)
      (fun i => denominatorPoly F₂ i₀ (L i).Y.K (L i).Y.E) c M := by
  choose G hG u hu hk using fun k : Fin N => exists_group_of_checkCover cover k.2
  have h1 (i) (hi : i < N + n) := by
    have h2 := sides i hi
    simp only [checkRowSides, lazyAnd_eq, Bool.and_eq_true] at h2
    exact h2
  exact ⟨_, .of_products hl h4 hF₂ h0 he hF0 hT hκ columns (E := fun i => (R i).E)
    (fun i hi => Nat.eq_of_beq_eq_true (h1 i hi).2.2.1) (fun i hi k => by
      have h3 := ProductIdentity.of_check h0 (h1 i hi).1 (h1 i hi).2.1 hcol
        (h1 i hi).2.2.2.2 (h1 i hi).2.2.2.1 (products i hi) (hG k) (hu k)
      rwa [hk k] at h3) det_ne factor_ne system coefficient relation⟩

end QED.FourLoop.GroupV.Path

end
