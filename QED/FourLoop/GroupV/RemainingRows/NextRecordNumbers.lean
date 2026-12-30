/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.NextTargetIdentity
public import QED.FourLoop.GroupV.RemainingRows.RowNumbers
public import QED.FourLoop.GroupV.RemainingRows.TargetRange

/-!
# Closing records compared with the target by the numbers of their rows

The remaining rows of a table of closing rows are, apart from few exceptions, minus the rows of the
target. `ClosingRecord.rows` writes all rows of a record as numbers of rows of the target, and
`compareNumbers` compares them with the rows of the target, by one comparison for each row.
`Next.Piece.of_records` says that this gives a compared piece of a table. A second block of records
is compared with the rows that are left after the first one (`Next.Piece.of_second_block`).
-/

open Finset
open QED.FourLoop.GroupV.TargetRows
open QED.FourLoop.GroupV.Relations (JoinTable labsU uRow closeU ones dat lev)
open QED.FourLoop.GroupV.Relations.Next (coefficientBits orderCount rowMask rowStart multipliers zd)
open QED.FourLoop.GroupV.Relations.MoveRowProof (digit)

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-! ### The rows of a record -/

/-- A record of closing rows with integer coefficients: the number `n` of rows, the labels `u`, and
the numerators `M` with `b` bits from the order number `k` on, `g` rows side by side. -/
structure ClosingRecord where
  n : ℕ
  u : ℕ
  g : ℕ
  b : ℕ
  k : ℕ
  M : ℕ

namespace ClosingRecord

/-- The numerators of the row `r` with 24 bits for each, instead of `w` bits; `q` is the number of
bits of all coefficients of a row, `m` the mask for them and `o` the number `2 ^ (w - 24) - 1`. -/
def numerators (d : ClosingRecord) (w q m o r : ℕ) : ℕ :=
  Nat.mod (Nat.land (Nat.shiftRight d.M (rowStart d.g (Nat.div w d.g) q r)) m) o

/-- The numbers of the rows from the row `r` on, `j` rows, in front of the list `rest`, for the
constants `Y` (labels), `C` and `z` of `rowNumber` and `w`, `q`, `m`, `o` of `numerators`. -/
def rowsFrom (d : ClosingRecord) (Y C z w q m o j : ℕ) (rest : List ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => rest)
    (fun _ ih r => rowNumber C z (rowLabel Y r) (numerators d w q m o r) :: ih (Nat.succ r)) j

/-- The rows of a record with `w` bits for a coefficient, in front of the list `rest`. -/
def rowsThen (d : ClosingRecord) (w : ℕ) (rest : List ℕ) : List ℕ :=
  rowsFrom d (hostLabels d.u) (rowConstant d.b d.k) (Nat.mul 24 (Nat.sub d.k 19)) w
    (Nat.mul w (Nat.sub orderCount d.k)) (rowMask w d.b (Nat.mul w (Nat.sub orderCount d.k)))
    (Nat.sub (Nat.pow 2 (Nat.sub w 24)) 1) d.n rest 0

/-- **The rows of a record** as numbers of rows of the target. -/
def rows (d : ClosingRecord) : List ℕ := d.rowsThen coefficientBits []

/-- The rows of several records. -/
def allRows (ds : List ClosingRecord) : List ℕ :=
  List.rec [] (fun d _ ih => d.rowsThen coefficientBits ih) ds

/-- The numbers of a record are in range: the labels, the bits and the orders. -/
noncomputable def inRange (d : ClosingRecord) : Bool :=
  closeU 17 d.n d.u && Nat.blt d.u (Nat.pow 2 (Nat.mul 128 d.n)) && Nat.ble 1 d.b &&
    Nat.ble d.b 23 && Nat.ble 19 d.k && Nat.ble d.k 24

end ClosingRecord

/-- The families of a table are the hosts. -/
def areHosts (fam : List ℕ) : Bool := (List.range 17).all fun f => Nat.beq (fam.getD f 0) f

namespace Next

/-- The record `i` of the table `T` with the common denominator `K` has the numbers `d`. -/
structure IsRecord (T : JoinTable) (K i : ℕ) (d : ClosingRecord) : Prop where
  multipliers_eq : (dat T.data.tree i).v = multipliers K d.n d.g d.b d.k 1 d.M
  labels_eq : (T.data.kinds.node lev i).labs = labsU d.n d.u

/-- The records of the table `T` from the record `i` on have the numbers `ds`. -/
def AreRecords (T : JoinTable) (K : ℕ) (ds : List ClosingRecord) : ℕ → Prop :=
  List.rec (motive := fun _ => ℕ → Prop) (fun _ => True)
    (fun d _ ih i => IsRecord T K i d ∧ ih (Nat.succ i)) ds

/-- What the test `inRange` says. -/
private theorem inRange_spec {d : ClosingRecord} (hd : d.inRange = true) :
    d.n ≤ 32 ∧ (∀ r < d.n, uRow d.u r < 2 ^ 117 ∧ uRow d.u r / 2 ^ 112 < 17 ∧
      ∀ a < 14, 3 ≤ digit 8 (uRow d.u r) a) ∧ 1 ≤ d.b ∧ d.b ≤ 23 ∧ 19 ≤ d.k ∧ d.k ≤ 24 := by
  simp only [ClosingRecord.inRange, Bool.and_eq_true, and_assoc] at hd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  obtain ⟨h7, h8⟩ := Relations.RowProof.closeBounds h1 (Nat.blt_eq.mp h2)
  exact ⟨h7, fun r hr => ⟨(h8 r hr).1, (h8 r hr).2.1, fun a ha => ((h8 r hr).2.2 a ha).1⟩,
    Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5,
    Nat.le_of_ble_eq_true h6⟩

/-- A label of a table has less than 64 bits. -/
private theorem unp_lt {fam : List ℕ} {L : ℕ} (hf : fam.getD (L / 2 ^ 112) 0 < 17) :
    Relations.unp fam L < 2 ^ 64 := by
  have h : ∑ a ∈ range 14, (L / 2 ^ (8 * a) % 256 - 2) * 16 ^ a ≤ ∑ a ∈ range 14, 255 * 16 ^ a :=
    sum_le_sum fun a _ => Nat.mul_le_mul_right _ (by omega)
  have h1 : ∑ a ∈ range 14, 255 * 16 ^ a = 1224979098644774895 := by decide
  rw [Relations.unp]
  rw [h1] at h
  omega

/-- The number `r` in the list of the rows of a record. -/
private def rowOf (w : ℕ) (d : ClosingRecord) (r : ℕ) : ℕ :=
  rowNumber (rowConstant d.b d.k) (24 * (d.k - 19)) (rowLabel (hostLabels d.u) r)
    ((d.M >>> rowStart d.g (w / d.g) (w * (24 - d.k)) r &&& rowMask w d.b (w * (24 - d.k))) %
      (2 ^ (w - 24) - 1))

/-- **One row**: its number has the label of the row, it is not zero, and its coefficients are minus
those of the multiplier over the common denominator. -/
private theorem rowOf_spec {fam : List ℕ} {K r w : ℕ} {d : ClosingRecord}
    (hw : w = coefficientBits) (hK : IsDenominatorNext K) (hf : areHosts fam = true)
    (hd : d.inRange = true) (hr : r < d.n) :
    label (rowOf w d r) = hostLabel fam (uRow d.u r) ∧ rowOf w d r ≠ 0 ∧ ∀ j < 24,
      zd ((multipliers K d.n d.g d.b d.k 1 d.M).sel r) j =
        scaledCoefficient 19 K j (rowOf w d r) := by
  obtain ⟨hn, hL, hb, hb', hk, hk'⟩ := inRange_spec hd
  obtain ⟨h1, h2, h3⟩ := hL r hr
  have h4 : fam.getD (uRow d.u r / 2 ^ 112) 0 = uRow d.u r / 2 ^ 112 :=
    Nat.eq_of_beq_eq_true (List.all_eq_true.1 hf _ (List.mem_range.2 h2))
  have h5 : rowLabel (hostLabels d.u) r = Relations.unp fam (uRow d.u r) :=
    rowLabel_eq_unp (hr.trans_le hn) h1 h4 fun a ha => (by norm_num : 2 ≤ 3).trans (h3 a ha)
  have h6 : Relations.unp fam (uRow d.u r) < 2 ^ 64 := unp_lt (h4.trans_lt h2)
  have hw' : 200 ≤ w := hw ▸ (by decide)
  have h7 := rowOf.eq_1 w d r
  have hwb : 2 ^ d.b - 1 < 2 ^ w := (Nat.sub_lt (Nat.two_pow_pos _) one_pos).trans_le
    (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨f, hfb, hx⟩ := Relations.Next.land_mask w (2 ^ d.b - 1) (24 - d.k)
    (d.M >>> rowStart d.g (w / d.g) (w * (24 - d.k)) r) hwb
  have hf1 (j : ℕ) : f j < 2 ^ d.b :=
    (hfb j).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
  rw [Relations.Next.rowMask_eq _ _ _ (by omega), hx, mod_two_pow_sub_one hw'
    (fun j => (hf1 j).trans_le (Nat.pow_le_pow_right two_pos hb')) (by omega), h5] at h7
  obtain ⟨p1, p2, p3⟩ := rowNumber_parts hb hb' hk hk' hf1 h6 h7
  refine ⟨p1.trans (hostLabel_eq_unp _ _).symm, p2, fun j hj => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = coefficientBits - 18 := ⟨_, rfl⟩
  have hS : K / 1 * 2 ^ (d.b - 1) ≤ 2 ^ c := by
    rw [Nat.div_one, hc]
    exact (Nat.mul_le_mul_left K (Nat.pow_le_pow_right two_pos (by omega))).trans hK.large
  rw [Relations.Next.zd_multipliers hw hc hb (by omega) hk' hS (hr.trans_le hn) hr hj, hx,
    Nat.div_one, scaledCoefficient]
  by_cases h8 : j < d.k
  · rw [ite_eq_left h8, mul_zero]
    split_ifs with h9
    · rw [p3 _ (by omega), ite_eq_right (by omega), mul_zero, neg_zero]
    · rfl
  · have h9 := Relations.Next.digit_of_sum w (24 - d.k) 0 f (fun i => (hfb i).trans_lt hwb)
      (j - d.k) (by omega)
    rw [zero_mul, add_zero] at h9
    rw [ite_eq_right h8, ite_eq_left (by omega), p3 _ (by omega), ite_eq_left (by omega),
      show j - 19 - (d.k - 19) = j - d.k by omega, h9]
    ring

/-- The entries of some rows, as the numbers of these rows. -/
private theorem entrySum_rowsFrom {fam : List ℕ} {K w : ℕ} {d : ClosingRecord}
    (hw : w = coefficientBits) (hK : IsDenominatorNext K) (hf : areHosts fam = true)
    (hd : d.inRange = true) (y : ℕ) {j : ℕ} (hj : j < 24) : ∀ m r, r + m ≤ d.n →
      entrySum (fun v => zd v j) y (labelledEntries fam (multipliers K d.n d.g d.b d.k 1 d.M).sel
        ((List.range' r m).map (uRow d.u)) r) =
      rowSum (scaledCoefficient 19 K j) y ((List.range' r m).map (rowOf w d))
  | 0, _, _ => rfl
  | m + 1, r, h => by
    obtain ⟨h1, h2, h3⟩ := rowOf_spec hw hK hf hd (show r < d.n by omega)
    rw [List.range'_succ, List.map_cons, List.map_cons, rowSum_cons, ite_eq_right h2, h1, ← h3 j hj,
      ← entrySum_rowsFrom hw hK hf hd y hj m (r + 1) (by omega)]
    exact entrySum_cons _ _ _ _

/-- The list of the rows, without the recursion. -/
private theorem rowsThen_eq (d : ClosingRecord) (w : ℕ) (rest : List ℕ) :
    d.rowsThen w rest = (List.range' 0 d.n).map (rowOf w d) ++ rest := by
  have h : ∀ m r, d.rowsFrom (hostLabels d.u) (rowConstant d.b d.k) (Nat.mul 24 (Nat.sub d.k 19)) w
      (Nat.mul w (Nat.sub orderCount d.k)) (rowMask w d.b (Nat.mul w (Nat.sub orderCount d.k)))
      (Nat.sub (Nat.pow 2 (Nat.sub w 24)) 1) m rest r =
        (List.range' r m).map (rowOf w d) ++ rest := by
    intro m
    induction m with
    | zero => intro r; rfl
    | succ m ih =>
      intro r
      rw [List.range'_succ, List.map_cons, List.cons_append, ← ih (r + 1)]
      rfl
  exact h d.n 0

/-- The rows of several records are the rows of each of them. -/
private theorem allRows_eq (ds : List ClosingRecord) :
    ClosingRecord.allRows ds = ds.flatMap ClosingRecord.rows := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change d.rowsThen coefficientBits (ClosingRecord.allRows ds) = _
    rw [rowsThen_eq, ih, List.flatMap_cons, ClosingRecord.rows, rowsThen_eq, List.append_nil]

/-- The numbers of the rows of a record are not zero. -/
private theorem ne_zero_of_mem_rows {d : ClosingRecord} (hd : d.inRange = true) :
    ∀ R ∈ d.rows, R ≠ 0 := by
  intro R hR
  rw [ClosingRecord.rows, rowsThen_eq, List.append_nil] at hR
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hR
  have hr := (List.mem_range'_1.1 hr).2
  exact (rowOf_spec (K := 1) (fam := List.range 17) rfl
    (isDenominatorNext_of_ble (by decide +kernel)) (by decide) hd (by omega)).2.1

/-- The sum over the entries of a record, as a sum over the numbers of its rows. -/
private theorem entrySum_eq_rowSum {T : JoinTable} {K i : ℕ} {d : ClosingRecord}
    (hK : IsDenominatorNext K) (hf : areHosts T.data.fam = true) (h : IsRecord T K i d)
    (hd : d.inRange = true) (y : ℕ) {j : ℕ} (hj : j < 24) :
    entrySum (fun v => zd v j) y (tableRecords T i) =
      rowSum (scaledCoefficient 19 K j) y d.rows := by
  have hn := (inRange_spec hd).1
  rw [tableRecords, tableRecord, h.multipliers_eq, h.labels_eq, labsU,
    List.take_of_length_le (by rw [List.length_map, List.length_range]; exact hn),
    List.range_eq_range', entrySum_rowsFrom rfl hK hf hd y hj d.n 0 (by omega), ClosingRecord.rows,
    rowsThen_eq, List.append_nil]

/-! ### The comparison -/

/-- A row of the target that is not in the table has a mark, or it is empty, or it is the next
exception. -/
def skipRow (t : ℕ) (et : List ℕ) (f : List ℕ → Bool) : Bool :=
  bif Nat.beq (zeroMark t) 0 && !(Nat.beq t 0) then takeRow t et f false else f et

/-- The 192 bits of the label, the mark and the orders 0 to 4 of a row of the target. -/
def comparedBits : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffff

/-- **The comparison of numbers**: the rows `rs` of a table are the rows `ts` of the target in the
same order, up to the marked rows and the exceptions `et`. The coefficients of a row of the target
above the order 4 are cut off. -/
def compareNumbers (rs : List ℕ) : List ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → List ℕ → Bool)
    (fun ts => List.rec (motive := fun _ => List ℕ → Bool) (fun et => et.isEmpty)
      (fun t _ ih et => skipRow t et ih) ts)
    (fun R _ out ts => List.rec (motive := fun _ => List ℕ → Bool) (fun _ => false)
      (fun t ts' ih et => bif Nat.beq (Nat.land t comparedBits) R then out ts' et
        else skipRow t et ih) ts) rs

/-- The mask gives a remainder. -/
private theorem land_comparedBits (t : ℕ) : Nat.land t comparedBits = t % 2 ^ 192 := by
  change t &&& comparedBits = _
  rw [show comparedBits = 2 ^ 192 - 1 by norm_num [comparedBits], Nat.and_two_pow_sub_one_eq_mod]

/-- Rows with the same label and the same five coefficients count in the same way. -/
private theorem rowSum_term_eq {K j y₀ t R : ℕ} (hj : j < 24) (h : t % 2 ^ 192 = R) (hR : R ≠ 0) :
    (if t = 0 then 0 else if label t = y₀ then scaledCoefficient 19 K j t else 0) =
      if R = 0 then 0 else if label R = y₀ then scaledCoefficient 19 K j R else 0 := by
  have h0 : t ≠ 0 := fun h0 => hR (by rw [← h, h0, Nat.zero_mod])
  have h1 : label R = label t := by
    rw [← h, label, label, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))]
  have h2 : scaledCoefficient 19 K j R = scaledCoefficient 19 K j t := by
    unfold scaledCoefficient
    split_ifs with h3
    · have h4 : t % 2 ^ 192 / 2 ^ (72 + 24 * (j - 19)) % 2 ^ 24 =
          t / 2 ^ (72 + 24 * (j - 19)) % 2 ^ 24 := by
        refine Nat.eq_of_testBit_eq fun b => ?_
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
        by_cases hb : b < 24
        · have : b + (72 + 24 * (j - 19)) < 192 := by omega
          simp [hb, this]
        · simp [hb]
      rw [coefficient, coefficient, ← h, h4]
    · rfl
  rw [ite_eq_right h0, ite_eq_right hR, h1, h2]

/-- A skipped row does not count, or it is an exception. -/
private theorem rowSum_skipRow {K j y₀ t : ℕ} {ts et : List ℕ} {a : ℤ} {f : List ℕ → Bool}
    (hm : zeroMark t ≠ 0 → label t ≠ y₀) (h : skipRow t et f = true)
    (h' : ∀ et, f et = true → a = rowSum (scaledCoefficient 19 K j) y₀ ts -
      rowSum (scaledCoefficient 19 K j) y₀ et) :
    a = rowSum (scaledCoefficient 19 K j) y₀ (t :: ts) -
      rowSum (scaledCoefficient 19 K j) y₀ et := by
  unfold skipRow at h
  cases h1 : (Nat.beq (zeroMark t) 0 && !(Nat.beq t 0)) with
  | true =>
    rw [h1] at h
    obtain ⟨l, rfl, h2⟩ := (takeRow_spec h).resolve_right (by simp)
    rw [h' l h2, rowSum_cons, rowSum_cons]
    ring
  | false =>
    rw [h1] at h
    have h2 : (if t = 0 then 0 else if label t = y₀ then scaledCoefficient 19 K j t else 0) =
        0 := by
      by_cases h3 : t = 0
      · rw [ite_eq_left h3]
      · rw [ite_eq_right h3, ite_eq_right (hm fun h4 => ?_)]
        rw [h4] at h1
        have h5 : Nat.beq t 0 = false := by
          cases h6 : Nat.beq t 0 with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h6) h3
        rw [h5] at h1
        exact absurd h1 (by decide)
    rw [h' et h, rowSum_cons, h2, zero_add]

/-- **What the comparison of numbers says**: the sums over the rows differ by the exceptions. -/
private theorem rowSum_eq_of_compareNumbers {K j y₀ : ℕ} (hj : j < 24) :
    ∀ rs : List ℕ, (∀ R ∈ rs, R ≠ 0) → ∀ ts : List ℕ,
      (∀ t ∈ ts, zeroMark t ≠ 0 → label t ≠ y₀) → ∀ et, compareNumbers rs ts et = true →
      rowSum (scaledCoefficient 19 K j) y₀ rs =
        rowSum (scaledCoefficient 19 K j) y₀ ts - rowSum (scaledCoefficient 19 K j) y₀ et := by
  intro rs
  induction rs with
  | nil =>
    intro _ ts
    induction ts with
    | nil =>
      intro _ et h
      have h : et.isEmpty = true := h
      rw [List.isEmpty_iff.1 h, sub_self]
      rfl
    | cons t ts ih =>
      intro hm et h
      exact rowSum_skipRow (hm t List.mem_cons_self) (f := fun et => compareNumbers [] ts et) h
        (ih fun t ht => hm t (List.mem_cons_of_mem _ ht))
  | cons R rs out =>
    intro hR ts
    induction ts with
    | nil => intro _ et h; exact absurd h (by simp [compareNumbers])
    | cons t ts ih =>
      intro hm et h
      have hm' : ∀ t ∈ ts, zeroMark t ≠ 0 → label t ≠ y₀ := fun t ht =>
        hm t (List.mem_cons_of_mem _ ht)
      have h : (bif Nat.beq (Nat.land t comparedBits) R then compareNumbers rs ts et
        else skipRow t et (compareNumbers (R :: rs) ts)) = true := h
      cases h1 : Nat.beq (Nat.land t comparedBits) R with
      | true =>
        rw [h1] at h
        rw [rowSum_cons, rowSum_cons, out (fun R h => hR R (List.mem_cons_of_mem _ h)) ts hm' et h,
          rowSum_term_eq hj ((land_comparedBits t).symm.trans (Nat.eq_of_beq_eq_true h1))
            (hR R List.mem_cons_self)]
        ring
      | false =>
        rw [h1] at h
        exact rowSum_skipRow (hm t List.mem_cons_self) h (ih hm')

/-- The test for a piece: the numbers `ds` of the records are in range, and their rows are the rows
`p` to `q - 1` of the target up to the exceptions `et`. -/
noncomputable def recordsMatch (fam : List ℕ) (ds : List ClosingRecord) (D : Data)
    (counts : List ℕ) (p q : ℕ) (et : List ℕ) : Bool :=
  areHosts fam && ds.all ClosingRecord.inRange &&
    compareNumbers (ClosingRecord.allRows ds) (rowsInRange D counts p q) et

variable {D : Data} {K : ℕ} {T : JoinTable} {a b p q : ℕ} {et counts : List ℕ}

/-- The sum over the entries of consecutive records. -/
private theorem sum_entrySum_eq (hK : IsDenominatorNext K) (hf : areHosts T.data.fam = true) (y : ℕ)
    {j : ℕ} (hj : j < 24) : ∀ (ds : List ClosingRecord) (a : ℕ), AreRecords T K ds a →
      ds.all ClosingRecord.inRange = true →
      ∑ i ∈ Ico a (a + ds.length), entrySum (fun v => zd v j) y (tableRecords T i) =
        rowSum (scaledCoefficient 19 K j) y (ds.flatMap ClosingRecord.rows)
  | [], a, _, _ => by simp [rowSum]
  | d :: ds, a, h, hd => by
    have h : IsRecord T K a d ∧ AreRecords T K ds (a + 1) := h
    rw [List.all_cons, Bool.and_eq_true] at hd
    rw [List.length_cons, show a + (ds.length + 1) = a + 1 + ds.length by ring,
      Finset.sum_eq_sum_Ico_succ_bot (by omega), sum_entrySum_eq hK hf y hj ds (a + 1) h.2 hd.2,
      List.flatMap_cons, rowSum_append, entrySum_eq_rowSum hK hf h.1 hd.1 y hj]

/-- No records and no rows. -/
theorem Piece.nil (D : Data) (K : ℕ) (T : JoinTable) (a p : ℕ) : Piece D K T a a p p [] [] where
  le := le_rfl
  le' := le_rfl
  eq y _ _ k _ := by simp [rowsBetween, rowSum, entrySum]

/-- **A piece of a table from the numbers of its rows.** The records from `a` on have the numbers
`ds`, and their rows are the rows `p` to `q - 1` of the target up to the exceptions `et`. -/
theorem Piece.of_records (ds : List ClosingRecord) (hK : IsDenominatorNext K)
    (hD : HasChunkCounts D counts)
    (hb : Nat.beq (Nat.add a ds.length) b = true) (hpq : Nat.ble p q = true)
    (h : AreRecords T K ds a) (ht : recordsMatch T.data.fam ds D counts p q et = true) :
    Piece D K T a b p q [] et := by
  obtain rfl := Nat.eq_of_beq_eq_true hb
  rw [recordsMatch, Bool.and_eq_true, Bool.and_eq_true, allRows_eq,
    rowsInRange_eq hD (Nat.le_of_ble_eq_true hpq)] at ht
  refine ⟨Nat.le_add_right a _, Nat.le_of_ble_eq_true hpq, fun y _ hm j hj => ?_⟩
  refine (sum_entrySum_eq hK ht.1.1 y hj ds a h ht.1.2).trans ?_
  have h1 := rowSum_eq_of_compareNumbers (K := K) (y₀ := y) hj _ (fun R hR => ?_) _
    (fun t ht => hm t ?_) et ht.2
  · rw [h1]
    simp [entrySum]
  · obtain ⟨d, hd, hR⟩ := List.mem_flatMap.1 hR
    exact ne_zero_of_mem_rows (List.all_eq_true.1 ht.1.2 d hd) R hR
  · exact List.mem_of_mem_drop (List.mem_of_mem_take ht)

/-- A piece from the comparison of the entries of the records `a` to `b - 1` with the rows `p` to
`q - 1` of the target, which are found quickly; see `Next.Piece.of_compare`. -/
theorem Piece.of_entries {ea : List Entry} (hK : IsDenominatorNext K) (hD : HasChunkCounts D counts)
    (hab : Nat.ble a b = true) (hpq : Nat.ble p q = true)
    (h : compareRows (matchesRowNext K)
      (ComparedPiece.recordEntries (tableRecords T) (Nat.sub b a) a)
      (rowsInRange D counts p q) ea et = true) : Piece D K T a b p q ea et :=
  .of_compare hK hab hpq (by
    rwa [fastRowsBetween_eq, ← rowsInRange_eq hD (Nat.le_of_ble_eq_true hpq)])

/-- **Records of a second block**: the records `b` to `d - 1` have increasing labels again. They are
compared with the rows `et` of the target that are left after the records before. -/
theorem Piece.of_second_block {d : ℕ} {ea ea' : List Entry} {et' : List ℕ}
    (hK : IsDenominatorNext K) (h : Piece D K T a b p q ea et) (hbd : Nat.ble b d = true)
    (hm : haveNoMark et = true)
    (ht : compareRows (matchesRowNext K)
      (ComparedPiece.recordEntries (tableRecords T) (Nat.sub d b) b) et ea' et' = true) :
    Piece D K T a d p q (List.append ea ea') et' where
  le := h.le.trans (Nat.le_of_ble_eq_true hbd)
  le' := h.le'
  eq y hy hm' k hk := by
    have hbd := Nat.le_of_ble_eq_true hbd
    have h1 := entrySum_eq_of_compare (z := fun v => zd v k) (c := scaledCoefficient 19 K k)
      (y₀ := y) (fun v t h => zd_eq_of_matchesRowNext hK v t h k hk) _ _
      (fun t ht h0 => absurd (zeroMark_eq_zero_of_haveNoMark _ hm t ht) h0) _ _ ht
    have e : b + Nat.sub d b = d := Nat.add_sub_cancel' hbd
    rw [ComparedPiece.entrySum_recordEntries, e] at h1
    rw [List.append_eq, entrySum_append, ← sum_Ico_consecutive _ h.le hbd, h.eq y hy hm' k hk, h1]
    ring

end Next

end QED.FourLoop.GroupV.RemainingRows
