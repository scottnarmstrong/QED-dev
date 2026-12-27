/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tables of logarithms and arctangents

A `Table` contains, for one precision, the numbers `log ((256 + i) / 256)` and `arctan (i / 256)`
for `i ≤ 256`, packed in two natural numbers, and the coefficients of the series. It is a literal in
the applications. `Table.ok` computes the same numbers and compares; `Table.valid_of_ok` says that a
table which passes has the stated accuracy. Each value of a table is the sum of the increments
before it, and each increment is a value of `smallQuotient`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

noncomputable section

/-! ### Packed sums -/

/-- The digit of index `i` of `X` in base `2 ^ w`. -/
def lane (w X i : ℕ) : ℕ := Nat.mod (Nat.shiftRight X (Nat.mul w i)) (Nat.pow 2 w)

/-- The number with the `n` digits `a, a + f i, a + f i + f (i + 1), ...` in base `2 ^ w`. -/
def packSums (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun _ r i a =>
    Nat.add a (Nat.shiftLeft (force (Nat.add a (f i)) fun b =>
      force (Nat.succ i) fun j => r j b) w)) n

theorem lane_eq (w X i : ℕ) : lane w X i = X / 2 ^ (w * i) % 2 ^ w := by
  unfold lane
  rw [shift_eq]
  rfl

theorem packSums_succ (w : ℕ) (f : ℕ → ℕ) (n i a : ℕ) :
    packSums w f (n + 1) i a = a + packSums w f n (i + 1) (a + f i) * 2 ^ w := by
  have h : packSums w f (n + 1) i a = Nat.add a (Nat.shiftLeft (force (Nat.add a (f i)) fun b =>
      force (Nat.succ i) fun j => packSums w f n j b) w) := rfl
  rw [h, force_eq, force_eq, left_eq]
  rfl

theorem lane_packSums (w : ℕ) (f : ℕ → ℕ) : ∀ n i a j, j < n →
    (∀ m ≤ j, a + ∑ k ∈ Finset.range m, f (i + k) < 2 ^ w) →
    lane w (packSums w f n i a) j = a + ∑ k ∈ Finset.range j, f (i + k)
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, a, 0, _, hb => by
    have h := hb 0 le_rfl
    rw [Finset.range_zero, Finset.sum_empty, Nat.add_zero] at h ⊢
    rw [lane_eq, packSums_succ, Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt h, Nat.add_zero]
  | n + 1, i, a, j + 1, hj, hb => by
    have e : ∀ m, a + ∑ k ∈ Finset.range (m + 1), f (i + k)
        = (a + f i) + ∑ k ∈ Finset.range m, f (i + 1 + k) := by
      intro m
      rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_assoc, Nat.add_comm (f i)]
      congr 2
      exact Finset.sum_congr rfl fun k _ => congrArg f (by omega)
    have ih := lane_packSums w f n (i + 1) (a + f i) j (Nat.lt_of_succ_lt_succ hj)
      fun m hm => (e m) ▸ hb (m + 1) (Nat.succ_le_succ hm)
    have h0 : a < 2 ^ w := by simpa using hb 0 (Nat.zero_le _)
    rw [e, ← ih, lane_eq, lane_eq, packSums_succ, Nat.mul_succ, Nat.add_comm (w * j), pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
      Nat.div_eq_of_lt h0, Nat.zero_add]

/-- Sums of approximate increments. -/
theorem sum_error {f : ℕ → ℕ} {g : ℕ → ℝ} {D ε : ℝ} (n : ℕ)
    (h : ∀ k < n, |(f k : ℝ) - D * (g (k + 1) - g k)| ≤ ε) (h0 : g 0 = 0) :
    |((∑ k ∈ Finset.range n, f k : ℕ) : ℝ) - D * g n| ≤ n * ε := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h1 := ih fun k hk => h k (hk.trans n.lt_succ_self)
    have h2 := h n n.lt_succ_self
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_succ]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### The increments -/

/-- The bits of a table entry: 24 more than the precision. -/
def fineBits (P : ℕ) : ℕ := Nat.add P 24

/-- The number of terms of the series for small quotients. -/
def termCount (P : ℕ) : ℕ := Nat.div (Nat.add P 16) 16

theorem termCount_le (P : ℕ) : P + 1 ≤ 16 * termCount P := by
  change P + 1 ≤ 16 * ((P + 16) / 16)
  omega

/-- `log ((257 + i) / (256 + i))`. -/
def logIncrement (Q : ℕ) (l : Series) (i : ℕ) : ℕ :=
  Nat.mul 2 (smallQuotient false Q l 1 (Nat.add (Nat.mul 2 i) 513))

/-- `arctan ((i + 1) / 256) - arctan (i / 256)`. -/
def angleIncrement (Q : ℕ) (l : Series) (i : ℕ) : ℕ :=
  smallQuotient true Q l 256 (Nat.add 65536 (Nat.mul i (Nat.succ i)))

theorem smallValue_false {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    2 * smallValue false x = Real.log ((1 + x) / (1 - x)) := by
  rw [← atanTail_log hx0 hx]
  simp [smallValue, signOf]

theorem smallValue_true (x : ℝ) : smallValue true x = Real.arctan x := by
  rw [← atanTail_arctan x]
  simp [smallValue, signOf]

theorem logIncrement_error (Q i : ℕ) :
    |(logIncrement Q (oddSeriesOf Q (termCount Q)) i : ℝ)
      - 2 ^ Q * (Real.log ((256 + (i + 1 : ℕ)) / 256) - Real.log ((256 + i) / 256))| ≤ 8 := by
  have h := smallQuotient_error false (P := Q) (p := 1) (q := 2 * i + 513) (by omega) (by omega)
    (termCount_le Q)
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hx : ((1 : ℕ) : ℝ) / ((2 * i + 513 : ℕ) : ℝ) ≤ 1 / 2 := by
    push_cast
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hv := smallValue_false (by positivity) hx
  have e : (1 + ((1 : ℕ) : ℝ) / ((2 * i + 513 : ℕ) : ℝ)) /
      (1 - ((1 : ℕ) : ℝ) / ((2 * i + 513 : ℕ) : ℝ))
      = ((256 + (i + 1 : ℕ)) / 256) / ((256 + i) / 256) := by
    push_cast
    have h1 : (2 * (i : ℝ) + 513) ≠ 0 := by positivity
    have h2 : (2 * (i : ℝ) + 513 - 1) ≠ 0 := by linarith
    have h3 : (256 + (i : ℝ)) ≠ 0 := by positivity
    have h4 : 1 - 1 / (2 * (i : ℝ) + 513) ≠ 0 := by
      rw [one_sub_div h1]
      exact div_ne_zero h2 h1
    rw [div_eq_div_iff h4 (by positivity)]
    field_simp
    ring
  rw [e, Real.log_div (by positivity) (by positivity)] at hv
  rw [← hv]
  have hc : (logIncrement Q (oddSeriesOf Q (termCount Q)) i : ℝ)
      = 2 * (smallQuotient false Q (oddSeriesOf Q (termCount Q)) 1 (2 * i + 513) : ℝ) :=
    Nat.cast_mul 2 _ |>.trans (by norm_num)
  rw [hc]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem angleIncrement_error (Q i : ℕ) :
    |(angleIncrement Q (oddSeriesOf Q (termCount Q)) i : ℝ)
      - 2 ^ Q * (Real.arctan ((i + 1 : ℕ) / 256) - Real.arctan (i / 256))| ≤ 4 := by
  have h := smallQuotient_error true (P := Q) (p := 256) (q := 65536 + i * (i + 1)) (by omega)
    (by omega) (termCount_le Q)
  rw [smallValue_true] at h
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have e : Real.arctan ((i + 1 : ℕ) / 256) - Real.arctan (i / 256)
      = Real.arctan (((256 : ℕ) : ℝ) / ((65536 + i * (i + 1) : ℕ) : ℝ)) := by
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add]
    · congr 1
      push_cast
      have h1 : 1 - ((i : ℝ) + 1) / 256 * -(i / 256) = (65536 + i * (i + 1)) / 65536 := by ring
      rw [h1, div_div_eq_mul_div]
      congr 1
      ring
    · push_cast
      have : 0 ≤ ((i : ℝ) + 1) / 256 * (i / 256) := by positivity
      linarith
  rw [e]
  exact h

/-! ### Tables -/

/-- The numbers for one precision. -/
structure Table where
  /-- The number of binary places. -/
  bits : ℕ
  /-- The coefficients `1 / (2 * n + 1)`. -/
  terms : Series
  /-- The logarithms of `(256 + i) / 256`, packed, with 24 more binary places. -/
  logs : ℕ
  /-- The arctangents of `i / 256`, packed, with 24 more binary places. -/
  angles : ℕ
  /-- The logarithm of `2`, with 24 more binary places. -/
  logTwo : ℕ
  /-- Half of `π`, with 24 more binary places. -/
  halfPi : ℕ

/-- The width of a table entry. -/
def Table.width (T : Table) : ℕ := Nat.add T.bits 25

/-- The table of logarithms, computed. -/
def buildLogs (P : ℕ) : ℕ :=
  packSums (Nat.add P 25) (logIncrement (fineBits P)
    (oddSeriesOf (fineBits P) (termCount (fineBits P)))) 257 0 0

/-- The table of arctangents, computed. -/
def buildAngles (P : ℕ) : ℕ :=
  packSums (Nat.add P 25) (angleIncrement (fineBits P)
    (oddSeriesOf (fineBits P) (termCount (fineBits P)))) 257 0 0

/-- The test of a table. -/
def Table.ok (T : Table) : Bool :=
  Nat.beq T.logs (buildLogs T.bits) && (Nat.beq T.angles (buildAngles T.bits) &&
    (Nat.beq T.logTwo (lane T.width T.logs 256) &&
      (Nat.beq T.halfPi (Nat.mul 2 (lane T.width T.angles 256)) &&
        T.terms.same (oddSeriesOf T.bits (termCount T.bits)))))

/-- The accuracy of a table. The unit is the last place of an entry, `2 ^ (-24)` of the last place
of the results. -/
structure Table.Valid (T : Table) : Prop where
  terms : T.terms = oddSeriesOf T.bits (termCount T.bits)
  logs : ∀ i ≤ 256, |(lane T.width T.logs i : ℝ)
    - 2 ^ (T.bits + 24) * Real.log ((256 + i) / 256)| ≤ 2048
  angles : ∀ i ≤ 256, |(lane T.width T.angles i : ℝ)
    - 2 ^ (T.bits + 24) * Real.arctan (i / 256)| ≤ 2048
  logTwo : |(T.logTwo : ℝ) - 2 ^ (T.bits + 24) * Real.log 2| ≤ 2048
  halfPi : |(T.halfPi : ℝ) - 2 ^ (T.bits + 24) * (Real.pi / 2)| ≤ 4096

/-- Reading a computed table: the entries are sums of increments. -/
theorem build_error {P : ℕ} {f : ℕ → ℕ} {g : ℕ → ℝ} (h0 : g 0 = 0) (hg : ∀ i ≤ 256, g i ≤ 1)
    (h : ∀ k, |(f k : ℝ) - 2 ^ (P + 24) * (g (k + 1) - g k)| ≤ 8) (i : ℕ) (hi : i ≤ 256) :
    |(lane (P + 25) (packSums (P + 25) f 257 0 0) i : ℝ) - 2 ^ (P + 24) * g i| ≤ 2048 := by
  have hsum : ∀ m ≤ 256, |((∑ k ∈ Finset.range m, f k : ℕ) : ℝ) - 2 ^ (P + 24) * g m| ≤ 2048 := by
    intro m hm
    refine (sum_error m (fun k _ => h k) h0).trans ?_
    have : (m : ℝ) ≤ 256 := by exact_mod_cast hm
    linarith
  have hlt : ∀ m ≤ 256, ∑ k ∈ Finset.range m, f k < 2 ^ (P + 25) := by
    intro m hm
    have h1 := (abs_le.mp (hsum m hm)).2
    have h2 : (2 : ℝ) ^ (P + 24) * g m ≤ 2 ^ (P + 24) * 1 :=
      mul_le_mul_of_nonneg_left (hg m hm) (by positivity)
    have h3 : (2 : ℝ) ^ 24 ≤ 2 ^ (P + 24) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ (P + 25) = 2 * 2 ^ (P + 24) := by rw [pow_succ]; ring
    have h5 : ((∑ k ∈ Finset.range m, f k : ℕ) : ℝ) < 2 ^ (P + 25) := by
      rw [h4]
      norm_num at h3
      linarith
    exact_mod_cast h5
  have e := lane_packSums (P + 25) f 257 0 0 i (by omega) fun m hm => by
    simpa using hlt m (hm.trans hi)
  rw [e]
  simpa using hsum i hi

theorem Table.valid_of_ok {T : Table} (h : T.ok = true) : T.Valid := by
  unfold Table.ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  have h4 := Nat.eq_of_beq_eq_true h4
  have hl : ∀ i ≤ 256, |(lane T.width T.logs i : ℝ)
      - 2 ^ (T.bits + 24) * Real.log ((256 + i) / 256)| ≤ 2048 := by
    rw [h1]
    refine build_error (g := fun i => Real.log ((256 + i) / 256)) (by simp) ?_ ?_
    · intro i hi
      have hi' : (i : ℝ) ≤ 256 := by exact_mod_cast hi
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      linarith
    · intro k
      exact logIncrement_error (T.bits + 24) k
  have ha : ∀ i ≤ 256, |(lane T.width T.angles i : ℝ)
      - 2 ^ (T.bits + 24) * Real.arctan (i / 256)| ≤ 2048 := by
    rw [h2]
    refine build_error (g := fun i => Real.arctan (i / 256)) (by simp) ?_ ?_
    · intro i hi
      have hi' : (i : ℝ) / 256 ≤ 1 := by
        rw [div_le_one (by norm_num)]
        exact_mod_cast hi
      refine (Real.arctan_mono hi').trans ?_
      rw [Real.arctan_one]
      linarith [Real.pi_le_four]
    · intro k
      exact (angleIncrement_error (T.bits + 24) k).trans (by norm_num)
  refine ⟨Series.eq_of_same h5, hl, ha, ?_, ?_⟩
  · have := hl 256 le_rfl
    rw [← h3] at this
    norm_num at this ⊢
    exact this
  · have := ha 256 le_rfl
    have e : (T.halfPi : ℝ) = 2 * (lane T.width T.angles 256 : ℝ) := by
      rw [h4]
      exact Nat.cast_mul 2 _
    rw [show ((256 : ℕ) : ℝ) / 256 = 1 by norm_num, Real.arctan_one] at this
    rw [e]
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]

end

end QED.FourLoop.SetFourA.Num.Eval
end
