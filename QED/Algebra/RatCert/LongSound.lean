/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.StoredBlock
public import QED.Algebra.RatCert.StoredCofactor
public import QED.Algebra.RatCert.LongCut
public import QED.Algebra.RatCert.LongValue
import QED.Algebra.RatCert.ReplayBox
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Relations with long coefficients: an accepted relation is true

`longLaneSound` is the statement for one lane, `longRelation_tableValue` the one for values in the
table of a sector.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

noncomputable section

open Finset Polynomial
open QED.Algebra.RowCert (Pol2 co ev px py)

/-! ### Packed denominators -/

/-- The power of the factor `i`, a digit with 5 bits. -/
private def exponentDigit (E i : ℕ) : ℕ := E / 32 ^ i % 32

/-- A nonempty repetition has one low field and a shifted copy of the shorter repetition. -/
private theorem long_rep_succ {m w : ℕ} (hm : m < 2 ^ w) (n : ℕ) :
    copies m w (n + 1) = m + copies m w n * 2 ^ w := by
  rw [repEq m w (n + 1) hm, repEq m w n hm, sum_range_succ', sum_mul]
  simp only [Nat.mul_succ, pow_add, Nat.mul_assoc, Nat.mul_zero, pow_zero, Nat.mul_one]
  exact Nat.add_comm _ _

/-- Each field within a repetition contains the repeated value. -/
private theorem long_rep_field {m w n i : ℕ} (hm : m < 2 ^ w) (hi : i < n) :
    copies m w n / 2 ^ (w * i) % 2 ^ w = m := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ n =>
      rw [Nat.mul_zero, pow_zero, Nat.div_one, long_rep_succ hm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hm]
  | succ i ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ n =>
      rw [Nat.mul_succ, pow_add, mul_comm, ← Nat.div_div_eq_div_mul, long_rep_succ hm,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hm, Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ hi)

/-- An in-range bit of a repeated field agrees with the corresponding bit of its source. -/
private theorem long_rep_bit {m w n p i : ℕ} (hm : m < 2 ^ w) (hp : p < n) (hi : i < w) :
    (copies m w n).testBit (w * p + i) = m.testBit i := by
  have h := congrArg (fun v => v.testBit i) (long_rep_field hm hp)
  simpa only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
    Nat.testBit_div_two_pow, Nat.add_comm] using h

/-- The highest bit of each of the 64 digits with 5 bits, from the bit 64 on. -/
private abbrev exponentMask : ℕ :=
  20336519327171344109563375535557994221976639623466036989908796595739727365934044186536395486392205003387124790067200

/-- The exponent mask selects the high bit of each of the 64 five-bit fields. -/
private theorem exponentMask_bit {i : ℕ} (hi : i < 64) :
    exponentMask.testBit (64 + (5 * i + 4)) = true := by
  interval_cases i <;> decide

/-- A bound by a power of two. -/
private theorem lt_twoPow {a n : ℕ} (h : a < twoPow n) : a < 2 ^ n := h

/-- The column and the powers are the first 384 bits of an entry. -/
private theorem columnAndPowers_eq (x p : ℕ) {n : ℕ} (h : n = 384) :
    columnAndPowers x p = (x >>> (512 * p)) % 2 ^ n := by
  unfold columnAndPowers
  rw [show nat_lit 384 = n from h.symm]
  rfl

/-- An accepted stored entry has exponents at most 15. -/
private theorem entry_exponent_le {n x p i : ℕ} (hx : smallPowers n x = true) (hp : p < n)
    (hi : i < 64) :
    exponentDigit (columnAndPowers x p / 2 ^ 64) i ≤ 15 := by
  have hx' : x.land (copies exponentMask 512 n) = 0 := Nat.eq_of_beq_eq_true hx
  have hm : exponentMask < 2 ^ 512 := by
    exact Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (by decide +kernel))
  obtain ⟨m, hm'⟩ : ∃ m, m = 384 := ⟨_, rfl⟩
  have hj : 64 + (5 * i + 4) < m := by omega
  have hmask := long_rep_bit hm hp (by omega : 64 + (5 * i + 4) < 512)
  have hb := congrArg (fun v : ℕ => v.testBit (512 * p + (64 + (5 * i + 4)))) hx'
  simp only [Nat.land_eq, Nat.testBit_and, hmask,
    exponentMask_bit hi, Bool.and_true, Nat.zero_testBit] at hb
  have hpow : (32 : ℕ) ^ i = 2 ^ (5 * i) := by
    rw [pow_mul]
    rfl
  have hd : (exponentDigit (columnAndPowers x p / 2 ^ 64) i).testBit 4 = false := by
    unfold exponentDigit
    rw [hpow]
    change ((columnAndPowers x p / 2 ^ 64 / 2 ^ (5 * i)) % 2 ^ 5).testBit 4 = false
    simp only [Nat.testBit_mod_two_pow, show 4 < 5 by decide, decide_true, Bool.true_and,
      Nat.testBit_div_two_pow]
    rw [columnAndPowers_eq x p hm']
    rw [show 4 + 5 * i + 64 = 64 + (5 * i + 4) by omega]
    simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and, Nat.testBit_shiftRight]
      using hb
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hd
  have hl : exponentDigit (columnAndPowers x p / 2 ^ 64) i < 32 := Nat.mod_lt _ (by decide)
  change ¬ (exponentDigit (columnAndPowers x p / 2 ^ 64) i / 16) % 2 = 1 at hd
  omega

/-- An ordered cofactor adds one exponent above all the nonzero fields of its tail. -/
private theorem cofactor_head {p : FactorPower} {l : Cofactor} (h : cofactorOrdered (.c p l) = true)
    :
    cofactorOrdered l = true ∧ p.k ≤ 15 ∧ cofactorPowers l < 32 ^ p.f ∧
      cofactorPowers (.c p l) = 32 ^ p.f * p.k + cofactorPowers l := by
  cases p with
  | mk f k v b =>
    change lazyAnd (Nat.ble (cofactorPowers l + 1) ((1 - (k >>> 4)) * 2 ^ (5 * f))) (cofactorOrdered
        l) = true at h
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.shiftRight_eq_div_pow, pow_mul] at h
    change cofactorPowers l + 1 ≤ (1 - k / 16) * 32 ^ f ∧ cofactorOrdered l = true at h
    have hk : k ≤ 15 := by
      by_contra! hk
      have hz : 1 - k / 16 = 0 := by omega
      have := h.1
      rw [hz, zero_mul] at this
      omega
    have hl : cofactorPowers l < 32 ^ f := by
      have hz : 1 - k / 16 = 1 := by omega
      simpa [hz, Nat.succ_le_iff] using h.1
    refine ⟨h.2, hk, hl, ?_⟩
    change (k <<< (5 * f)) + cofactorPowers l = 32 ^ f * k + cofactorPowers l
    rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm k]
    rfl

/-- Each digit of an ordered cofactor fits in four bits. -/
private theorem cofactor_exponent_le {l : Cofactor} (h : cofactorOrdered l = true) (i : ℕ) :
    exponentDigit (cofactorPowers l) i ≤ 15 := by
  induction l with
  | o r b => simp [exponentDigit, cofactorPowers]
  | c p l ih =>
    obtain ⟨ho, hk, hl, he⟩ := cofactor_head h
    rcases lt_trichotomy i p.f with hi | rfl | hi
    · have hd := Nat.pow_dvd_pow 32 (show i + 1 ≤ p.f by omega)
      obtain ⟨u, hu⟩ := hd
      have heq : exponentDigit (cofactorPowers (.c p l)) i = exponentDigit (cofactorPowers l) i :=
          by
        unfold exponentDigit
        rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ, he, hu,
          Nat.mul_assoc, Nat.mul_add_mod_self_left]
      rw [heq]
      exact ih ho
    · rw [exponentDigit, he, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hl,
        Nat.add_zero, Nat.mod_eq_of_lt (show p.k < 32 by omega)]
      exact hk
    · have hb : cofactorPowers (.c p l) < 32 ^ (p.f + 1) := by
        rw [he, pow_succ]
        calc
          32 ^ p.f * p.k + cofactorPowers l < 32 ^ p.f * (p.k + 1) := by rw [Nat.mul_succ]; omega
          _ ≤ 32 ^ p.f * 32 := Nat.mul_le_mul_left _ (by omega)
      have hz := hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 32) (show p.f + 1 ≤ i by omega))
      simp [exponentDigit, Nat.div_eq_of_lt hz]

/-- Four-bit digits can be added in five-bit fields without carries. -/
private theorem exponentDigit_add {a b : ℕ} (i : ℕ)
    (ha : ∀ j ≤ i, exponentDigit a j ≤ 15) (hb : ∀ j ≤ i, exponentDigit b j ≤ 15) :
    exponentDigit (a + b) i = exponentDigit a i + exponentDigit b i := by
  have hdiv (j : ℕ) (hj : j ≤ i) : (a + b) / 32 ^ j = a / 32 ^ j + b / 32 ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := ih (Nat.le_of_succ_le hj)
      have ha' := ha j (Nat.le_of_succ_le hj)
      have hb' := hb j (Nat.le_of_succ_le hj)
      unfold exponentDigit at ha' hb'
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, h, Nat.add_div (by decide : 0 < 32), ite_eq_right (by omega),
            add_zero]
  have ha' := ha i le_rfl
  have hb' := hb i le_rfl
  unfold exponentDigit at *
  rw [hdiv i le_rfl, ← Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- The exponent and integer equalities in the entry check give its denominator data. -/
private theorem long_entry_data {x K E p : ℕ} {f : Cofactor} {L : Label} (h : checkLongTerm x K E p
    f L = true) :
    cofactorPowers f + columnAndPowers x p / 2 ^ 64 = E ∧ cofactorInteger f * functionInteger x p =
        K ∧ cofactorOrdered f = true := by
  simp only [checkLongTerm, lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq, Nat.shiftRight_eq',
    Nat.shiftRight_eq_div_pow] at h
  exact ⟨h.1.1, h.1.2, h.2.1⟩

/-- The cofactor times the entry denominator is the common denominator. -/
private theorem long_den_mul {Fs : ℕ → Factor} {x y : ℂ} {n X K E p : ℕ} {f : Cofactor} {L : Label}
    (hX : smallPowers n X = true) (hp : p < n) (he : checkLongTerm X K E p f L = true) :
    denominator Fs x y (cofactorInteger f) (cofactorPowers f) * denominator Fs x y (functionInteger
        X p) (columnAndPowers X p / 2 ^ 64) =
      denominator Fs x y K E := by
  obtain ⟨hE, hK, ho⟩ := long_entry_data he
  rw [← hE, ← hK]
  unfold denominator
  rw [Nat.cast_mul, mul_mul_mul_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have hd := exponentDigit_add (a := cofactorPowers f) (b := columnAndPowers X p / 2 ^ 64) i
    (fun j _ => cofactor_exponent_le ho j)
    (fun j hj => entry_exponent_le hX hp (hj.trans_lt hi))
  change _ ^ exponentDigit (cofactorPowers f) i * _ ^ exponentDigit (columnAndPowers X p / 2 ^ 64) i
      =
    _ ^ exponentDigit (cofactorPowers f + columnAndPowers X p / 2 ^ 64) i
  rw [hd, pow_add]

/-- A positive integer and nonvanishing factors give a nonzero denominator. -/
private theorem long_den_ne_zero {Fs : ℕ → Factor} {x y : ℂ} {k E : ℕ} (hk : 1 ≤ k)
    (hF : ∀ i < 64, ev x y (Fs i).pol ≠ 0) : denominator Fs x y k E ≠ 0 := by
  unfold denominator
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (prod_ne_zero_iff.2 ?_)
  exact fun i hi => pow_ne_zero _ (hF i (mem_range.1 hi))

/-- Multiplying an entry value by the common denominator yields its numerator times the cofactor. -/
private theorem long_fn_mul_den {Fs : ℕ → Factor} {V : StoredValue} {K E p : ℕ} {f : Cofactor}
    {L : Label}
    (hX : smallPowers V.n V.x = true) (hp : p < V.n) (he : checkLongTerm V.x K E p f L = true)
        (hK : 1 ≤ K)
    {x y : ℂ} (hF : ∀ i < 64, ev x y (Fs i).pol ≠ 0) :
    V.fn Fs x y p * denominator Fs x y K E = ev x y (V.num p) * denominator Fs x y (cofactorInteger
        f) (cofactorPowers f) := by
  have hk : 1 ≤ functionInteger V.x p := by
    by_contra! hn
    have hz : functionInteger V.x p = 0 := by omega
    have he' := (long_entry_data he).2.1
    rw [hz, mul_zero] at he'
    omega
  have hd := long_den_ne_zero (E := columnAndPowers V.x p / 2 ^ 64) hk hF
  rw [StoredValue.fn, ← long_den_mul (Fs := Fs) (x := x) (y := y) hX hp he,
      mul_comm (denominator _ _ _ (cofactorInteger f) _),
    ← mul_assoc, div_mul_cancel₀ _ hd]

/-! ### Bounds for the lane polynomials -/

/-- The lane dimensions and the limits that keep each bound within one field. -/
private structure LongBox (P : PackParams) : Prop where
  fit : ParamsFit P
  cols_pos : 1 ≤ P.zm
  rows_pos : 1 ≤ P.em
  width_le : P.w ≤ 262144
  cols_le : P.nz ≤ 262144
  rows_le : P.nh ≤ 262144

/-- An accepted sector and positive box dimensions supply the long-relation limits. -/
private theorem long_box {P : PackParams} (hP : checkParams P = true) (hz : 1 ≤ P.zm)
    (ha : 1 ≤ P.em) : LongBox P := by
  simp only [checkParams, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hP
  exact ⟨paramsFit_of_admissible hP.1, hz, ha, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩

/-- Three 20-bit fields for a bit count and two dimensions. -/
private abbrev packedBounds (b z a : ℕ) : ℕ := b + 2 ^ 20 * z + 2 ^ 40 * a

/-- The guard bits are added to the three unguarded limits. -/
private theorem limL_fields (P : PackParams) :
    longLimits P = packedBounds P.w (P.nz - P.zm + 1) (P.nh - P.em + 1) + guardBits := by
  cases P with
  | mk w nz nh ht zm em ts nr =>
    change w + (((nz - zm + 1) <<< 20) + ((nh - em + 1) <<< 40)) + guardBits =
      packedBounds w (nz - zm + 1) (nh - em + 1) + guardBits
    simp only [Nat.shiftLeft_eq, packedBounds]
    ring

/-- An accepted comparison leaves every guard bit set in the difference. -/
private theorem okB_guard {a b i : ℕ} (h : boundsLe a b = true) (hi : guardBits.testBit i = true) :
    (a - b).testBit i = true := by
  have h' : (a - b).land guardBits = guardBits := Nat.eq_of_beq_eq_true h
  have hb := congrArg (fun n : ℕ => n.testBit i) h'
  simpa only [Nat.land_eq, Nat.testBit_and, hi, Bool.and_true] using hb

/-- Each guard position of a packed value tests the high bit of its own field. -/
private theorem packed_guard_bits {b z a : ℕ} (hb : b < 2 ^ 20) (hz : z < 2 ^ 20) :
    (packedBounds b z a).testBit 19 = b.testBit 19 ∧
    (packedBounds b z a).testBit 39 = z.testBit 19 ∧
    (packedBounds b z a).testBit 59 = a.testBit 19 := by
  have h₁ : packedBounds b z a = 2 ^ 20 * (2 ^ 20 * a + z) + b := by
    unfold packedBounds
    ring
  rw [h₁]
  constructor
  · rw [Nat.testBit_two_pow_mul_add _ hb]
    rfl
  · rw [Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hb]
    change (2 ^ 20 * a + z).testBit 19 = z.testBit 19 ∧
      (2 ^ 20 * a + z).testBit 39 = a.testBit 19
    rw [Nat.testBit_two_pow_mul_add _ hz, Nat.testBit_two_pow_mul_add _ hz]
    exact ⟨rfl, rfl⟩

/-- Small fields can be subtracted independently from the guarded limits. -/
private theorem long_okB_fields {P : PackParams} (hP : LongBox P) {b z a : ℕ}
    (hb : b < 2 ^ 19) (hz : z < 2 ^ 19) (ha : a < 2 ^ 19)
    (h : boundsLe (longLimits P) (packedBounds b z a) = true) :
    b ≤ P.w ∧ z ≤ P.nz - P.zm + 1 ∧ a ≤ P.nh - P.em + 1 := by
  let u := 2 ^ 19 + P.w - b
  let v := 2 ^ 19 + (P.nz - P.zm + 1) - z
  let w := 2 ^ 19 + (P.nh - P.em + 1) - a
  have hb' : b ≤ 2 ^ 19 + P.w := by omega
  have hz' : z ≤ 2 ^ 19 + (P.nz - P.zm + 1) := by omega
  have ha' : a ≤ 2 ^ 19 + (P.nh - P.em + 1) := by omega
  have hdiff : longLimits P - packedBounds b z a = packedBounds u v w := by
    apply Nat.sub_eq_of_eq_add
    rw [limL_fields]
    have hG : guardBits = packedBounds (2 ^ 19) (2 ^ 19) (2 ^ 19) := by decide
    rw [hG]
    unfold packedBounds
    have hu : u + b = 2 ^ 19 + P.w := Nat.sub_add_cancel hb'
    have hv : v + z = 2 ^ 19 + (P.nz - P.zm + 1) := Nat.sub_add_cancel hz'
    have hw : w + a = 2 ^ 19 + (P.nh - P.em + 1) := Nat.sub_add_cancel ha'
    calc
      _ = (u + b) + 2 ^ 20 * (v + z) + 2 ^ 40 * (w + a) := by rw [hu, hv, hw]; ring
      _ = _ := by ring
  have hu : u < 2 ^ 20 := by have := hP.width_le; dsimp [u]; omega
  have hv : v < 2 ^ 20 := by have := hP.cols_le; dsimp [v]; omega
  obtain ⟨h₁, h₂, h₃⟩ := packed_guard_bits (a := w) hu hv
  have hb₁ := okB_guard h (i := 19) (by decide)
  have hz₁ := okB_guard h (i := 39) (by decide)
  have ha₁ := okB_guard h (i := 59) (by decide)
  rw [hdiff, h₁] at hb₁
  rw [hdiff, h₂] at hz₁
  rw [hdiff, h₃] at ha₁
  have hgb := Nat.ge_two_pow_of_testBit hb₁
  have hgz := Nat.ge_two_pow_of_testBit hz₁
  have hga := Nat.ge_two_pow_of_testBit ha₁
  dsimp [u, v, w] at hgb hgz hga
  omega

/-- Every accepted numerator has a selected block, since the missing-block bound consumes the top
guard. -/
private theorem long_guard_missing {P : PackParams} (hP : LongBox P) {d : ℕ}
    (h : boundsLe (longLimits P) (guardBits + d) = true) : False := by
  have hge := Nat.ge_two_pow_of_testBit (okB_guard h (i := 59) (by decide))
  have hn : longLimits P - (guardBits + d) ≤ packedBounds P.w (P.nz - P.zm + 1) (P.nh - P.em + 1) :=
      by
    rw [limL_fields]
    omega
  have hw := hP.width_le
  have hz := hP.cols_le
  have ha := hP.rows_le
  unfold packedBounds at hn
  omega

/-- Selecting a mapped block is equivalent to mapping the optional selected block. -/
private theorem sel_option {α : Type} (B : DigitBlocks) (i : ℕ) (f : DigitBlock → α) (d : α) :
    withBlock B i f d = (withBlock B i some none).elim d f := by
  induction B generalizing i with
  | z => rfl
  | c b l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- A selected block inherits the size checks on the block list. -/
private theorem selected_ok {B : DigitBlocks} {i : ℕ} {b : DigitBlock} (hB : checkBlocks B = true)
    (hi : withBlock B i some none = some b) : checkBlock b = true := by
  induction B generalizing i with
  | z => cases hi
  | c b' l ih =>
    change lazyAnd (checkBlock b') (checkBlocks l) = true at hB
    rw [lazyAnd_eq, Bool.and_eq_true] at hB
    cases i with
    | zero =>
      change some b' = some b at hi
      cases hi
      exact hB.1
    | succ i => exact ih hB.2 hi

/-- The bound of a present block uses its bit width, column count, and selected row count. -/
private theorem fbd_select (V : StoredValue) (p : ℕ) :
    numeratorBounds V p = withBlock V.B (shortField V.x p 448) (fun B => packedBounds B.b B.z
        (shortField V.x p 480)) guardBits := by
  cases V with
  | mk n Bs x =>
    change withBlock Bs (shortField x p 448) (fun B => DigitBlock.rec (fun b z _ _ _ =>
      b + ((z <<< 20) + (shortField x p 480 <<< 40))) B) guardBits = _
    refine congrArg (fun f : DigitBlock → ℕ => withBlock Bs (shortField x p 448) f guardBits) ?_
    funext B
    cases B with
    | mk b z l₁ l₂ v =>
      change b + ((z <<< 20) + (shortField x p 480 <<< 40)) = packedBounds b z (shortField x p 480)
      simp only [packedBounds, Nat.shiftLeft_eq]
      ring

/-- The numerator norm is the count of selected digits times the combined bit bound. -/
private theorem nuN_select (V : StoredValue) (p k : ℕ) :
    numeratorNorm V p k = withBlock V.B (shortField V.x p 448) (fun B => B.z * shortField V.x p 480
        * 2 ^ (B.b - 1 + k)) 0 := by
  cases V
  rfl

/-- The low field of a cofactor's bound is its bit count. -/
private theorem long_cf_bits {Fs : ℕ → Factor} {f : Cofactor} {b z a : ℕ} (hb : b ≤ 270000)
    (h : cofactorBounds Fs f = packedBounds b z a) : cofactorBits Fs f = b := by
  change cofactorBounds Fs f % 2 ^ 20 = b
  rw [h]
  have he : packedBounds b z a = b + 2 ^ 20 * (z + 2 ^ 20 * a) := by
    unfold packedBounds
    ring
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- The stored signed digit has absolute value bounded by half the radix. -/
private theorem bk_digit_bound {B : DigitBlock} (hb : 1 ≤ B.b) (m : ℕ) :
    (B.dig m).natAbs ≤ 2 ^ (B.b - 1) := by
  have hp : (2 : ℕ) ^ B.b = 2 ^ (B.b - 1) * 2 := by
    rw [← pow_succ, show B.b - 1 + 1 = B.b by omega]
  have hm : B.x / 2 ^ (B.b * m) % 2 ^ B.b < 2 ^ (B.b - 1) * 2 :=
    (Nat.mod_lt _ (Nat.two_pow_pos B.b)).trans_le hp.le
  have hc : (((2 : ℕ) ^ (B.b - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (B.b - 1) := by simp
  rw [← Int.ofNat_le, ← Int.abs_eq_natAbs, abs_le]
  unfold DigitBlock.dig
  rw [← hc]
  omega

/-- A sum of factors with the same bounds scales the norm by the number of summands. -/
private theorem fac_sum_const {ι : Type*} (s : Finset ι) {f : ι → Pol2} {B x y : ℕ}
    (h : ∀ i ∈ s, Fac (f i) B x y) : Fac (∑ i ∈ s, f i) (s.card * B) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Fac.zero x y
  | insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Each digit gives one monomial, and their sum bounds multiplication by the selected rows. -/
theorem DigitBlock.fac_pol {B : DigitBlock} (hb : 1 ≤ B.b) (o a : ℕ) :
    Fac (B.pol o a) (B.z * a * 2 ^ (B.b - 1)) (B.z - 1) (a - 1) := by
  unfold DigitBlock.pol ofDigits
  rw [Nat.mul_comm B.z a, Nat.mul_assoc]
  refine (fac_sum_const (range a) (B := B.z * 2 ^ (B.b - 1)) fun j hj => ?_).mono
    (by simp) le_rfl le_rfl
  have hj := mem_range.1 hj
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_sum]
  rw [sum_mul]
  refine (fac_sum_const (range B.z) (B := 2 ^ (B.b - 1)) fun i hi => ?_).mono
    (by simp) le_rfl le_rfl
  have hi := mem_range.1 hi
  let d := B.dig (B.z * (o + j) + i)
  have hmon : Polynomial.C (Polynomial.monomial i d) * Polynomial.X ^ j =
      (d : Pol2) * (px ^ i * py ^ j) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp [px, py, mul_assoc]
  change Fac (Polynomial.C (Polynomial.monomial i d) * Polynomial.X ^ j) _ _ _
  rw [hmon]
  have h := (Fac.intCast d).mul ((Fac.px.pow i).mul (Fac.py.pow j))
  simp only [one_pow, mul_zero, mul_one, add_zero, zero_add] at h
  exact h.mono (bk_digit_bound hb _) (by omega) (by omega)

/-- A block accepted with a cofactor fits the class, and their product fits the available lane
degrees. -/
private theorem long_num_fac {P : PackParams} (hP : LongBox P) {V : StoredValue} {p : ℕ}
    (hBs : checkBlocks V.B = true)
    {Q : Pol2} {b dz de : ℕ} (hb : b ≤ 270000) (hz : dz ≤ 250000) (ha : de ≤ 250000)
    (hfac : Fac Q (2 ^ b) dz de)
    (h : boundsLe (longLimits P) (numeratorBounds V p + packedBounds b dz de) = true) :
    (∀ B, withBlock V.B (shortField V.x p 448) some none = some B → B.b ≤ P.w ∧ B.z ≤ P.nz) ∧
      Fac (V.num p * Q) (numeratorNorm V p b) (P.nz - P.zm) (P.nh - P.em) := by
  rw [fbd_select, sel_option] at h
  rcases hs : withBlock V.B (shortField V.x p 448) some none with _ | B
  · rw [hs] at h
    exact (long_guard_missing hP h).elim
  · rw [hs] at h
    have hB := selected_ok hBs hs
    cases B with
    | mk bits cols l₁ l₂ x =>
      change checkBlock ⟨bits, cols, l₁, l₂, x⟩ = true at hB
      simp only [checkBlock, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hB
      let a := shortField V.x p 480
      have hA : a < 65536 := Nat.mod_lt _ (by decide)
      have hb' : bits + b < 2 ^ 19 := by have := hB.1.2.1; omega
      have hz' : cols + dz < 2 ^ 19 := by have := hB.1.2.2; omega
      have ha' : a + de < 2 ^ 19 := by omega
      have hp : packedBounds bits cols a + packedBounds b dz de =
          packedBounds (bits + b) (cols + dz) (a + de) := by unfold packedBounds; ring
      change boundsLe (longLimits P) (packedBounds bits cols a + packedBounds b dz de) = true at h
      rw [hp] at h
      obtain ⟨h₁, h₂, h₃⟩ := long_okB_fields hP hb' hz' ha' h
      constructor
      · intro B hB'
        cases hB'
        change bits ≤ P.w ∧ cols ≤ P.nz
        refine ⟨by omega, ?_⟩
        have hz₁ := hP.cols_pos
        have hz₂ := hP.fit.2.1
        omega
      · have hsel {α : Type} (f : DigitBlock → α) (d : α) :
            withBlock V.B (shortField V.x p 448) f d = f ⟨bits, cols, l₁, l₂, x⟩ := by
          rw [sel_option, hs]
          rfl
        simp only [StoredValue.num, nuN_select, hsel]
        change Fac (DigitBlock.pol ⟨bits, cols, l₁, l₂, x⟩ (shortField V.x p 464) a * Q)
          (cols * a * 2 ^ (bits - 1 + b)) (P.nz - P.zm) (P.nh - P.em)
        by_cases hc : cols = 0
        · simp [DigitBlock.pol, ofDigits, hc, Fac.zero]
        by_cases hr : a = 0
        · simp [DigitBlock.pol, ofDigits, hr, Fac.zero]
        have hh := (DigitBlock.fac_pol (B := ⟨bits, cols, l₁, l₂, x⟩) hB.1.1
          (shortField V.x p 464) a).mul hfac
        change Fac _ (cols * a * 2 ^ (bits - 1) * 2 ^ b) (cols - 1 + dz) (a - 1 + de) at hh
        rw [Nat.mul_assoc (cols * a), ← pow_add] at hh
        exact hh.mono le_rfl (by omega) (by omega)

/-- Each right-hand cofactor degree is compared after adding one for the lane box. -/
private theorem long_ref_fac {Fs : ℕ → Factor} {P : PackParams} (hP : LongBox P) {f : Cofactor}
    {Q : Pol2} {b dz de : ℕ} (hb : b ≤ 270000) (hz : dz ≤ 250000) (ha : de ≤ 250000)
    (hp : cofactorBounds Fs f = packedBounds b dz de) (hfac : Fac Q (2 ^ b) dz de)
    (h : boundsLe (longLimits P) (2 ^ 20 + 2 ^ 40 + cofactorBounds Fs f) = true) :
    Fac Q (2 ^ cofactorBits Fs f) (P.nz - P.zm) (P.nh - P.em) := by
  rw [hp] at h
  have he : 2 ^ 20 + 2 ^ 40 + packedBounds b dz de = packedBounds b (dz + 1) (de + 1) := by
    unfold packedBounds
    ring
  rw [he] at h
  obtain ⟨_, h₁, h₂⟩ := long_okB_fields hP (by omega : b < 2 ^ 19) (by omega : dz + 1 < 2 ^ 19)
    (by omega : de + 1 < 2 ^ 19) h
  rw [long_cf_bits hb hp]
  exact hfac.mono le_rfl (by omega) (by omega)

/-! ### Replay of a long relation -/

/-- The class of a group. -/
private abbrev laneClass (P : PackParams) : DigitClass := ⟨P.w, P.nz⟩

/-- The value at the powers of two of a group. -/
private abbrev classEval (P : PackParams) : Pol2 →+* ℤ :=
  ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz))

/-- Encode a family of lane polynomials as one signed integer. -/
private def packLanes (P : PackParams) (S : ℕ → Pol2) : ℤ :=
  ∑ t ∈ range P.ts, classEval P (S t) * 2 ^ (P.w * P.nz * P.nh * t)

/-- Encoding lane-wise addition adds the signed integers. -/
private theorem packLanes_add (P : PackParams) (S T : ℕ → Pol2) :
    packLanes P (fun t => S t + T t) = packLanes P S + packLanes P T := by
  simp only [packLanes, map_add, add_mul, sum_add_distrib]

/-- Encoding lane-wise subtraction subtracts the signed integers. -/
private theorem packLanes_sub (P : PackParams) (S T : ℕ → Pol2) :
    packLanes P (fun t => S t - T t) = packLanes P S - packLanes P T := by
  simp only [packLanes, map_sub, sub_mul, sum_sub_distrib]

/-- Multiplication by a fixed polynomial factors out of the encoding. -/
private theorem packLanes_mul (P : PackParams) (Q : Pol2) (S : ℕ → Pol2) :
    packLanes P (fun t => Q * S t) = classEval P Q * packLanes P S := by
  simp only [packLanes, map_mul, mul_sum, mul_assoc]

/-- The two unsigned totals supplied to the masked comparison. -/
private def longSide (c : DigitClass) (g : ℕ) (r : LongRelation) (s : Bool) : ℕ :=
  longSum r.V c g true s r.p (longSum r.V c g false s r.n (productInGroup r.M g (!s) (cofactorValue
      r.v) 0))

/-- The class check identifies the class used for all lane evaluations. -/
private theorem long_class {P : PackParams} {c : DigitClass} (h : checkClass P c = true) : c =
    laneClass P := by
  cases c with
  | mk w nz =>
    change lazyAnd (Nat.beq P.w w) (Nat.beq P.nz nz) = true at h
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [← h.1, ← h.2]

/-- Unpack the acceptance check that does not depend on a group. -/
private theorem long_record_checks {r : LongRelation} (h : checkLongShape r = true) :
    checkBlocks r.V.B = true ∧ smallPowers r.V.n r.V.x = true ∧ 1 ≤ r.K ∧ r.E < 2 ^ 320 ∧
      cofactorOrdered r.v = true ∧ cofactorPowers r.v < 2 ^ 320 ∧ longTermsMatch r.V.x r.K r.E r.p =
          true ∧
      longTermsMatch r.V.x r.K r.E r.n = true ∧ longFunctionSet r.p (longFunctionSet r.n 0) +
          1 = 2 ^ r.V.n := by
  rcases r with ⟨⟨n, B, x⟩, K, E, v, M, p, m⟩
  simp only [checkLongShape, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨hB, hX⟩, ⟨hK, hE, hv, hvE⟩, ⟨hp, hm⟩, _, hS⟩ := h
  exact ⟨hB, hX, hK, lt_twoPow hE, hv, lt_twoPow hvE, hp, hm, hS⟩

/-- Unpack the class, the term checks, the norm check, and the comparison in a group. -/
private theorem long_group_checks {Fs : ℕ → Factor} {P : PackParams} {c : DigitClass} {q g : ℕ}
    {r : LongRelation}
    (h : checkLongInGroup Fs P c q g r = true) :
    c = laneClass P ∧ 1 ≤ P.zm ∧ 1 ≤ P.em ∧
      longBounded Fs r.V c (longLimits P) true r.p = true ∧ longBounded Fs r.V c (longLimits P)
          false r.n = true ∧
      checkCofactor Fs c r.v = true ∧ boundsLe (longLimits P) (2 ^ 20 + 2 ^ 40 + cofactorBounds Fs
          r.v) = true ∧
      longNorm Fs r.V r.p (longNorm Fs r.V r.n (2 ^ cofactorBits Fs r.v)) * 2 ^ P.ht < 2 ^ (P.w - 1)
          ∧
      compareLanes P q (longSide c g r true) (longSide c g r false) = true := by
  cases r
  simp only [checkLongInGroup, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨hc, ⟨hz, he⟩, _⟩, ⟨hp, hn⟩, ⟨hv, hb⟩, hN, hq⟩ := h
  exact ⟨long_class hc, hz, he, hp, hn, hv, hb, hN, hq⟩

/-- The set accumulator adds the powers of two associated with the entries. -/
private theorem esS_sum (l : LongTerms) (a : ℕ) :
    longFunctionSet l a = (l.list.map fun u => 2 ^ u.1).sum + a := by
  induction l with
  | z => simp [longFunctionSet, LongTerms.list]
  | c p f L l ih =>
    change 2 ^ p + longFunctionSet l a = (LongTerms.list (.c p f L l) |>.map fun u => 2 ^ u.1).sum +
        a
    rw [ih]
    simp only [LongTerms.list, List.map_cons, List.sum_cons, add_assoc]

/-- A list of powers of two bounds each of its summands. -/
private theorem list_power_le {l : List (ℕ × Cofactor × Label)} {u : ℕ × Cofactor × Label}
    (hu : u ∈ l) :
    2 ^ u.1 ≤ (l.map fun v => 2 ^ v.1).sum := by
  induction l with
  | nil => cases hu
  | cons a l ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · simp
    · simp only [List.map_cons, List.sum_cons]
      exact (ih hu).trans (Nat.le_add_left _ _)

/-- Every accepted entry index lies inside the masked record. -/
private theorem long_index {r : LongRelation} (h : longFunctionSet r.p (longFunctionSet r.n 0) +
    1 = 2 ^ r.V.n)
    {u : ℕ × Cofactor × Label} (hu : u ∈ r.list) : u.1 < r.V.n := by
  rw [esS_sum, esS_sum, add_zero, ← List.sum_append, ← List.map_append, ← LongRelation.list] at h
  have hlt : 2 ^ u.1 < (2 : ℕ) ^ r.V.n := by have := list_power_le hu; omega
  by_contra! hge
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hge)) hlt

/-- The norm accumulator adds its initial value to the sum of entry norms. -/
private theorem esN_acc (Fs : ℕ → Factor) (V : StoredValue) (l : LongTerms) (a : ℕ) :
    longNorm Fs V l a = longNorm Fs V l 0 + a := by
  induction l with
  | z => simp [longNorm]
  | c p f L l ih =>
    change numeratorNorm V p (cofactorBits Fs f) + longNorm Fs V l a =
      (numeratorNorm V p (cofactorBits Fs f) + longNorm Fs V l 0) + a
    rw [ih, add_assoc]

/-- A value found in the selected group passes that group's smallness test. -/
private theorem long_small_look {P : PackParams} {g : ℕ} {vs : GroupValues} (h : smallInGroup P g vs
    = true)
    {k v : ℕ} {s : Bool} (hl : groupValue vs g = some (k, s, v)) : smallNumber P k v = true := by
  induction vs with
  | z => simp [groupValue] at hl
  | c g' k' s' v' l ih =>
    change Bool.rec (smallInGroup P g l) (lazyAnd (smallNumber P k' v') (smallInGroup P g l))
        (Nat.beq g' g) = true at h
    by_cases hg : g' = g
    · simp only [groupValue, hg, ite_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      simp only [hg, Nat.beq_refl, lazyAnd_eq, Bool.and_eq_true] at h
      exact h.1
    · have hb : Nat.beq g' g = false := by
        rw [← Bool.not_eq_true]
        exact fun he => hg (Nat.eq_of_beq_eq_true he)
      rw [hb] at h
      apply ih h
      simpa [groupValue, hg] using hl

/-- The group check bounds its lanes and identifies their signed encoding. -/
private theorem long_label_sound {P : PackParams} {g : ℕ} {L : Label} (hP : ParamsFit P)
    (hL : smallLabelInGroup P g L = true) :
    labelNumber L g = packLanes P (fun t => labelPoly P L g t) ∧
      ∀ t, Bd (labelPoly P L g t) (2 ^ P.ht) P.zm P.em := by
  rcases hl : groupValue L.vs g with _ | ⟨k, s, v⟩
  · constructor
    · simp [labelNumber, labelPoly, hl, packLanes]
    · intro t
      simpa [labelPoly, hl] using (Bd.zero (2 ^ P.ht) P.zm P.em)
  · let L' : Label := ⟨L.id, L.key, .c g k s v .z⟩
    have hl' : groupValue L'.vs g = some (k, s, v) := by simp [L', groupValue]
    have hsmall : smallNumber P k v = true := long_small_look (vs := L.vs) (by cases L; exact hL) hl
    have hL' : smallLabel (fun _ => P) L' = true := by
      change lazyAnd (smallNumber P k v) true = true
      rw [hsmall]
      rfl
    have h := labelNumber_sound hL' (g := g) rfl hP
    simpa only [labelNumber, labelPoly, hl, hl', packLanes] using h

/-- Subtracting the two routed products yields the signed contribution and the accumulator
difference. -/
private theorem prd_difference (L : Label) (g : ℕ) (s : Bool) (x a b : ℕ) :
    (productInGroup L g (sameSign s true) x a : ℤ) - productInGroup L g (sameSign s false) x b =
      (a : ℤ) - b + (if s then (x : ℤ) else -x) * labelNumber L g := by
  rcases hl : groupValue L.vs g with _ | ⟨k, sign, v⟩
  · simp [productInGroup, withGroupValue_eq, labelNumber, hl]
  · cases s <;> cases sign <;> simp [productInGroup, withGroupValue_eq, labelNumber, hl,
      sameSign] <;> ring

/-- A checked numerator sign recovers the signed difference from its magnitude. -/
private theorem signed_dif (s : Bool) (a b : ℕ)
    (h : Bool.rec (a ≤ b) (b ≤ a) s) :
    (if s then (signedDifference s a b : ℤ) else -(signedDifference s a b : ℤ)) = (a : ℤ) - b := by
  cases s
  · change -((b - a : ℕ) : ℤ) = _
    rw [Int.ofNat_sub h]
    ring
  · change ((a - b : ℕ) : ℤ) = _
    exact Int.ofNat_sub h

/-- Multiplying a bounded lane polynomial by a long coefficient fits the full lane. -/
private theorem long_mul_fits {P : PackParams} (hP : ParamsFit P) {Q U : Pol2} {n : ℕ}
    (hQ : Fac Q n (P.nz - P.zm) (P.nh - P.em)) (hU : Bd U (2 ^ P.ht) P.zm P.em) :
    Bd (Q * U) (n * 2 ^ P.ht) P.nz P.nh :=
  (hQ hU).mono le_rfl (by have := hP.2.1; omega) (by have := hP.2.2; omega)

/-- The difference of two bounded polynomials adds their coefficient bounds. -/
private theorem long_bd_sub {S T : Pol2} {n m z a : ℕ} (hS : Bd S n z a) (hT : Bd T m z a) :
    Bd (S - T) (n + m) z a := by
  rw [sub_eq_add_neg]
  refine hS.add ⟨?_, ?_, ?_⟩
  · intro i j
    simpa only [RowCert.co_neg, abs_neg] using hT.abs i j
  · intro i j hi
    rw [RowCert.co_neg, hT.degx i j hi, neg_zero]
  · intro i j hj
    rw [RowCert.co_neg, hT.degy i j hj, neg_zero]

/-- The lanes of a list have the checked bounds, the signed encoded value, and the cleared
evaluation. -/
private theorem long_es_sound (hBlock : BlockSound) (hCof : CofactorSound)
    {Fs : ℕ → Factor} {P : PackParams} {V : StoredValue} {K E g : ℕ} (hP : LongBox P)
    (hBs : checkBlocks V.B = true) (hX : smallPowers V.n V.x = true) (hK : 1 ≤ K) (hE : E < 2 ^ 320)
    (s : Bool) (l : LongTerms) (hA : longTermsMatch V.x K E l = true)
    (hB : longBounded Fs V (laneClass P) (longLimits P) s l = true)
    (hidx : ∀ u ∈ l.list, u.1 < V.n) (hL : ∀ u ∈ l.list, smallLabelInGroup P g u.2.2 = true) :
    ∃ S : ℕ → Pol2,
      (∀ t, Bd (S t) (longNorm Fs V l 0 * 2 ^ P.ht) P.nz P.nh) ∧
      (∀ a b, (longSum V (laneClass P) g s true l a : ℤ) - longSum V (laneClass P) g s false l b =
        (a : ℤ) - b + packLanes P S) ∧
      ∀ t (x y : ℂ), (∀ i < 64, ev x y (Fs i).pol ≠ 0) →
        ev x y (S t) = (l.list.map fun u => V.fn Fs x y u.1 * ev x y (labelPoly P u.2.2 g t)).sum *
          denominator Fs x y K E := by
  induction l with
  | z =>
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro t
      simpa [longNorm] using Bd.zero 0 P.nz P.nh
    · simp [longSum, packLanes]
    · simp [LongTerms.list]
  | c p f L l ih =>
    change lazyAnd (checkLongTerm V.x K E p f L) (longTermsMatch V.x K E l) = true at hA
    rw [lazyAnd_eq, Bool.and_eq_true] at hA
    let a := numeratorDigits (laneClass P) V p
    let b := numeratorBias (laneClass P) V p
    change lazyAnd (lazyAnd (Bool.rec (Nat.ble a b) (Nat.ble b a) s)
      (lazyAnd (checkCofactor Fs (laneClass P) f) (boundsLe (longLimits P) (numeratorBounds V p +
          cofactorBounds Fs f))))
      (longBounded Fs V (laneClass P) (longLimits P) s l) = true at hB
    simp only [lazyAnd_eq, Bool.and_eq_true] at hB
    have hsign : Bool.rec (a ≤ b) (b ≤ a) s := by
      cases s <;> simpa only [Nat.ble_eq] using hB.1.1
    have hp := hidx (p, f, L) List.mem_cons_self
    have hL' := long_label_sound hP.fit (hL (p, f, L) List.mem_cons_self)
    have hE' := (long_entry_data hA.1).1
    obtain ⟨Q, bits, dz, de, hb, hz, he, hpacked, hfac, hQ, hEval⟩ :=
      hCof Fs (laneClass P) f hB.1.2.1 (long_entry_data hA.1).2.2 (by omega)
    change cofactorBounds Fs f = packedBounds bits dz de at hpacked
    have hbound := hB.1.2.2
    rw [hpacked] at hbound
    obtain ⟨hclass, hCoeff⟩ := long_num_fac hP hBs hb hz he hfac hbound
    have hnum := hBlock (laneClass P) V p hBs hclass
    have hn : classEval P (V.num p * Q) = ((a : ℤ) - b) * cofactorValue f := by
      rw [map_mul, hQ, ← hnum]
    have hcf := long_cf_bits hb hpacked
    obtain ⟨S, hSmall, hPacked, hVal⟩ := ih hA.2 hB.2
      (fun u hu => hidx u (List.mem_cons_of_mem _ hu))
      (fun u hu => hL u (List.mem_cons_of_mem _ hu))
    let T : ℕ → Pol2 := fun t => V.num p * Q * labelPoly P L g t
    refine ⟨fun t => T t + S t, ?_, ?_, ?_⟩
    · intro t
      change Bd _ ((numeratorNorm V p (cofactorBits Fs f) + longNorm Fs V l 0) * 2 ^ P.ht) P.nz P.nh
      rw [hcf, add_mul]
      exact (long_mul_fits hP.fit hCoeff (hL'.2 t)).add (hSmall t)
    · intro A B
      change (productInGroup L g (sameSign s true) (signedDifference s a b * cofactorValue f)
        (longSum V (laneClass P) g s true l A) : ℤ) -
          productInGroup L g (sameSign s false) (signedDifference s a b * cofactorValue f)
              (longSum V (laneClass P) g s false l B) = _
      have hprod : (if s then (↑(signedDifference s a b * cofactorValue f) : ℤ) else
          -(↑(signedDifference s a b * cofactorValue f) : ℤ)) =
          ((a : ℤ) - b) * cofactorValue f := by
        rw [← signed_dif s a b hsign]
        cases s <;> simp
      rw [prd_difference, hprod, ← hn, hL'.1, ← packLanes_mul, hPacked, packLanes_add]
      change (A : ℤ) - B + packLanes P S + packLanes P T = _
      ring
    · intro t x y hF
      rw [map_add, hVal t x y hF]
      simp only [LongTerms.list, List.map_cons, List.sum_cons, add_mul]
      congr 1
      dsimp only [T]
      rw [map_mul, map_mul, hEval, ← long_fn_mul_den hX hp hA.1 hK hF]
      ring

/-- A polynomial whose first coefficients in the outer variable vanish has the corresponding power
as a factor. -/
private theorem long_residual {q t : ℕ} {D : Pol2} (hzero : q = 0 → D = 0)
    (hcut : ∀ i j, j < comparedPowers q t → co D i j = 0) :
    ∃ R : Pol2, (q = 0 → R = 0) ∧ D = py ^ comparedPowers q t * R := by
  by_cases hq : q = 0
  · exact ⟨0, fun _ => rfl, by rw [hzero hq, mul_zero]⟩
  · have hdiv : (Polynomial.X : Pol2) ^ comparedPowers q t ∣ D := by
      apply Polynomial.X_pow_dvd_iff.2
      intro j hj
      apply Polynomial.ext
      intro i
      rw [Polynomial.coeff_zero]
      exact hcut i j hj
    obtain ⟨R, hR⟩ := hdiv
    exact ⟨R, fun h => (hq h).elim, hR⟩

/-- An accepted long relation holds in each lane under the three component soundness hypotheses. -/
theorem longFromParts : LongFromParts := by
  intro hBlock hCof hCut Fs P c q g r hP hA hR hL hM
  obtain ⟨hc, hzm, hem, hBp, hBn, hCv, hBv, hNorm, hTest⟩ := long_group_checks hR
  subst c
  have hBox := long_box hP hzm hem
  obtain ⟨hBs, hX, hK, hE, hVo, hVe, hAp, hAn, hS⟩ := long_record_checks hA
  have hp (u) (hu : u ∈ r.p.list) : u ∈ r.list := List.mem_append_left _ hu
  have hn (u) (hu : u ∈ r.n.list) : u ∈ r.list := List.mem_append_right _ hu
  obtain ⟨S, hSB, hSP, hSV⟩ := long_es_sound hBlock hCof hBox hBs hX hK hE true r.p hAp hBp
    (fun _ hu => long_index hS (hp _ hu)) (fun _ hu => hL _ (hp _ hu))
  obtain ⟨T, hTB, hTP, hTV⟩ := long_es_sound hBlock hCof hBox hBs hX hK hE false r.n hAn hBn
    (fun _ hu => long_index hS (hn _ hu)) (fun _ hu => hL _ (hn _ hu))
  obtain ⟨Q, b, dz, de, hb, hz, he, hcf, hFac, hNum, hVal⟩ := hCof Fs (laneClass P) r.v hCv hVo hVe
  have hQ := long_ref_fac hBox hb hz he hcf hFac hBv
  obtain ⟨hMP, hMB⟩ := long_label_sound hBox.fit hM
  let U : ℕ → Pol2 := fun t => Q * labelPoly P r.M g t
  let D : ℕ → Pol2 := fun t => S t + T t - U t
  let B := longNorm Fs r.V r.p (longNorm Fs r.V r.n (2 ^ cofactorBits Fs r.v)) * 2 ^ P.ht
  have hBd (t : ℕ) : Bd (D t) B P.nz P.nh := by
    have hb₁ : B = longNorm Fs r.V r.p 0 * 2 ^ P.ht + longNorm Fs r.V r.n 0 * 2 ^ P.ht +
        2 ^ cofactorBits Fs r.v * 2 ^ P.ht := by
      unfold B
      rw [esN_acc Fs r.V r.p _, esN_acc Fs r.V r.n _]
      ring
    rw [hb₁]
    exact long_bd_sub ((hSB t).add (hTB t)) (long_mul_fits hBox.fit hQ (hMB t))
  have hPack : (longSide (laneClass P) g r true : ℤ) - longSide (laneClass P) g r false =
      packLanes P D := by
    rw [longSide, longSide, hSP, hTP]
    change (productInGroup r.M g false (cofactorValue r.v) 0 : ℤ) - productInGroup r.M g true
        (cofactorValue r.v) 0 +
      packLanes P T + packLanes P S = _
    have h := prd_difference r.M g false (cofactorValue r.v) 0 0
    change (productInGroup r.M g false (cofactorValue r.v) 0 : ℤ) - productInGroup r.M g true
        (cofactorValue r.v) 0 =
      (0 : ℤ) - 0 + -(cofactorValue r.v : ℤ) * labelNumber r.M g at h
    change classEval P Q = (cofactorValue r.v : ℤ) at hNum
    rw [h, sub_zero, zero_add, neg_mul, hMP, ← hNum, ← packLanes_mul]
    unfold D U
    rw [packLanes_sub, packLanes_add]
    ring
  have hw : 1 ≤ P.w := (Nat.succ_le_succ (Nat.zero_le P.ht)).trans hBox.fit.1
  intro t ht
  obtain ⟨hzero, hcut⟩ :=
    hCut P q _ _ B D hw hNorm hBd hPack hTest t ht
  obtain ⟨R, hR, hD⟩ := long_residual hzero hcut
  refine ⟨R, hR, ?_⟩
  intro x y hF
  have hEval := congrArg (ev x y) hD
  change ev x y (S t + T t - Q * labelPoly P r.M g t) = ev x y (py ^ comparedPowers q t *
      R) at hEval
  simp only [map_sub, map_add, map_mul, map_pow, RowCert.ev_py, hSV t x y hF, hTV t x y hF,
    hVal x y] at hEval
  apply (eq_div_iff (long_den_ne_zero hK hF)).2
  rw [LongRelation.val, LongRelation.list, List.map_append, List.sum_append, add_mul]
  exact (sub_eq_iff_eq_add.mp hEval).trans (add_comm _ _)

/-- **An accepted long relation holds in each lane.** -/
theorem longLaneSound : LongLaneSound := longFromParts blockSound cofactorSound compareSound

/-- **An accepted exact relation holds in the table.** The record, the labels and the powers are the
same for all groups; only the constants of the cofactors depend on the class. -/
theorem longRelation_tableValue {Fs : ℕ → Factor} {P : ℕ → PackParams} {cs : ℕ → DigitClass} {G : ℕ}
    {rs : ℕ → LongRelation} {r : LongRelation}
    (hr : ∀ g < G, (rs g).V = r.V ∧ (rs g).K = r.K ∧ (rs g).E = r.E ∧ (rs g).M = r.M ∧
        (rs g).labs = r.labs ∧
      cofactorInteger (rs g).v = cofactorInteger r.v ∧ cofactorPowers (rs g).v = cofactorPowers r.v)
    (hP : ∀ g < G, checkParams (P g) = true) (h0 : checkLongShape r = true) (hA : ∀ g < G,
        checkLongShape (rs g) = true)
    (hR : ∀ g < G, checkLongInGroup Fs (P g) (cs g) 0 g (rs g) = true)
    (hL : ∀ g < G, ∀ u ∈ r.labs, smallLabelInGroup (P g) g u.2 = true) (hM : ∀ g < G,
        smallLabelInGroup (P g) g r.M = true)
    (I : ℕ → ℕ → ℂ) (J : ℕ → ℂ) (x y : ℂ) (hF : ∀ i < 64, QED.Algebra.RowCert.ev x y (Fs i).pol ≠ 0)
    (hJ : ∀ u ∈ r.labs, J u.2.key = tableValue P G I x y u.2) :
    r.V.val Fs J x y = denominator Fs x y (cofactorInteger r.v) (cofactorPowers r.v) / denominator
        Fs x y r.K r.E * tableValue P G I x y r.M :=
  longRelation_tableValue_of longLaneSound longValueSound hr hP h0 hA hR hL hM I J x y hF hJ

end

end QED.Algebra.RatCert.Replay

end
