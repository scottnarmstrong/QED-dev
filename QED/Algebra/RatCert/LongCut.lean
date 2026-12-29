/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Long

/-!
# Relations with long coefficients: the comparison with a mask
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset
open QED.Algebra.RowCert (Pol2 co ev)

/-- A sequence of digits or blocks of width `w`, starting at the low end. -/
private def pack {R : Type*} [Semiring R] (w n : ℕ) (f : ℕ → R) : R :=
  ∑ i ∈ range n, f i * 2 ^ (w * i)

/-- Appending a block puts it above all the previous blocks. -/
private theorem pack_snoc {R : Type*} [Semiring R] (w n : ℕ) (f : ℕ → R) :
    pack w (n + 1) f = pack w n f + f n * 2 ^ (w * n) := by
  exact sum_range_succ _ _

/-- Removing the low block shifts every remaining block down by one. -/
private theorem pack_cons (w n : ℕ) (f : ℕ → ℕ) :
    pack w (n + 1) f = f 0 + pack w n (fun i => f (i + 1)) * 2 ^ w := by
  unfold pack
  rw [sum_range_succ', Finset.sum_mul]
  simp only [Nat.mul_zero, pow_zero, Nat.mul_one, Nat.mul_succ, pow_add, Nat.mul_assoc]
  exact Nat.add_comm _ _

/-- A packed sequence fits in the combined width of its blocks. -/
private theorem pack_lt {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ w) :
    pack w n f < 2 ^ (w * n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
      have hlo := ih fun i hi => hf i (hi.trans (Nat.lt_succ_self n))
      rw [pack_snoc, Nat.mul_succ, pow_add]
      calc
        _ < 2 ^ (w * n) + f n * 2 ^ (w * n) := Nat.add_lt_add_right hlo _
        _ = (f n + 1) * 2 ^ (w * n) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        _ ≤ _ := by
          rw [Nat.mul_comm (2 ^ (w * n))]
          exact Nat.mul_le_mul_right _ (hf n (Nat.lt_succ_self n))

/-- Extract one block by division and remainder. -/
private def block (w x i : ℕ) : ℕ := x / 2 ^ (w * i) % 2 ^ w

/-- Dividing by the base moves the next block into the current position. -/
private theorem block_succ (w x i : ℕ) : block w x (i + 1) = block w (x / 2 ^ w) i := by
  simp only [block, Nat.mul_succ, pow_add, Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm (2 ^ w) (2 ^ (w * i))]

/-- A block can be read back when every original block fits its width. -/
private theorem block_pack {w n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    block w (pack w n f) i = f i := by
  induction i generalizing n f with
  | zero =>
      cases n with
      | zero => omega
      | succ n =>
          rw [pack_cons]
          simp only [block, Nat.mul_zero, pow_zero, Nat.div_one,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf 0 hi)]
  | succ i ih =>
      cases n with
      | zero => omega
      | succ n =>
          rw [block_succ, pack_cons, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt (hf 0 (Nat.zero_lt_succ n)), Nat.zero_add]
          exact ih (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj)) (Nat.lt_of_succ_lt_succ hi)

/-- Extracting a block commutes with bitwise AND. -/
private theorem block_and (w x m i : ℕ) :
    block w (x &&& m) i = block w x i &&& block w m i := by
  simp only [block, Nat.and_div_two_pow, Nat.and_mod_two_pow]

/-- A block lying within a run of set bits has every bit set. -/
private theorem block_on {w i n : ℕ} (h : w * (i + 1) ≤ n) : block w (ones n) i = ones w := by
  change (2 ^ n - 1) / 2 ^ (w * i) % 2 ^ w = 2 ^ w - 1
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < w
  · have hki : k + w * i < n := by rw [Nat.mul_succ] at h; omega
    simp [hk, hki]
  · simp [hk]

/-- Consecutive groups of a constant digit can be packed as wider blocks. -/
private theorem pack_const_group (w m n x : ℕ) :
    pack w (m * n) (fun _ => x) = pack (w * m) n (fun _ => pack w m (fun _ => x)) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
      rw [Nat.mul_succ, pack, sum_range_add]
      change pack w (m * n) (fun _ => x) + (∑ i ∈ range m, x * 2 ^ (w * (m * n + i))) = _
      rw [ih, pack_snoc]
      congr 1
      rw [pack, Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.mul_add, ← Nat.mul_assoc w m n, pow_add]
      ac_rfl

/-- Pack coefficients in order by lane, row and column. -/
private noncomputable def packLanes {R : Type*} [Semiring R] (P : PackParams) (f : ℕ → ℕ → ℕ → R) :
    R :=
  pack (C P) P.ts fun t => pack (rowBits P) P.nh fun j => pack P.w P.nz (f t j)

/-- Read one digit by extracting its lane, row and column in that order. -/
private noncomputable def laneDigit (P : PackParams) (x t j i : ℕ) : ℕ :=
  block P.w (block (rowBits P) (block (C P) x t) j) i

/-- Every digit of a packed lane can be recovered when the digits fit. -/
private theorem laneDigit_pack {P : PackParams} {f : ℕ → ℕ → ℕ → ℕ}
    (hf : ∀ t j i, f t j i < 2 ^ P.w) {t j i : ℕ}
    (ht : t < P.ts) (hj : j < P.nh) (hi : i < P.nz) :
    laneDigit P (packLanes P f) t j i = f t j i := by
  have hrow (t j : ℕ) : pack P.w P.nz (f t j) < 2 ^ rowBits P :=
    pack_lt fun i _ => hf t j i
  have hlane (t : ℕ) : pack (rowBits P) P.nh (fun j => pack P.w P.nz (f t j)) < 2 ^ C P :=
    pack_lt fun j _ => hrow t j
  unfold laneDigit packLanes
  rw [block_pack (fun t _ => hlane t) ht, block_pack (fun j _ => hrow t j) hj,
    block_pack (fun i _ => hf t j i) hi]

/-- A masked digit is the bitwise AND of the corresponding digits. -/
private theorem laneDigit_and (P : PackParams) (x m t j i : ℕ) :
    laneDigit P (x &&& m) t j i = laneDigit P x t j i &&& laneDigit P m t j i := by
  simp only [laneDigit, block_and]

/-- The lane-width check bounds the number of selected rows in every lane. -/
private theorem mask_rows {P : PackParams} {q : ℕ} (h : comparedLe P q = true) : ∀ t < P.ts,
    comparedPowers q t ≤ P.nh := by
  unfold comparedLe at h
  generalize P.ts = n at h ⊢
  induction n with
  | zero => omega
  | succ n ih =>
      change lazyAnd (Nat.ble (comparedPowers q n) P.nh)
        (Nat.rec true (fun t s => lazyAnd (Nat.ble (comparedPowers q t) P.nh) s) n) = true at h
      simp only [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at h
      intro t ht
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
      · exact ih h.2 t hlt
      · exact h.1

/-- The mask packs a low run of set bits in each lane. -/
private theorem mask_pack (P : PackParams) (q : ℕ) :
    comparedMask P q = pack (C P) P.ts (fun t => ones (rowBits P * comparedPowers q t)) := by
  unfold comparedMask
  generalize P.ts = n
  induction n with
  | zero => simp [pack]
  | succ n ih =>
      rw [pack_snoc, ← Nat.shiftLeft_eq]
      exact congrArg (fun x : ℕ => x + (ones (rowBits P * comparedPowers q n) <<< (C P * n))) ih

/-- The mask has all its bits set at each selected digit. -/
private theorem mask_digit {P : PackParams} {q t j i : ℕ} (h : ∀ t < P.ts, comparedPowers q t ≤
    P.nh)
    (ht : t < P.ts) (hj : j < comparedPowers q t) (hi : i < P.nz) :
    laneDigit P (comparedMask P q) t j i = ones P.w := by
  have hfit (u : ℕ) (hu : u < P.ts) : ones (rowBits P * comparedPowers q u) < 2 ^ C P := by
    change 2 ^ (rowBits P * comparedPowers q u) - 1 < 2 ^ (rowBits P * P.nh)
    exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0 < 1)).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ (h u hu)))
  have hcol : P.w * (i + 1) ≤ rowBits P := Nat.mul_le_mul_left P.w (Nat.succ_le_of_lt hi)
  rw [laneDigit, mask_pack, block_pack hfit ht,
    block_on (Nat.mul_le_mul_left (rowBits P) (Nat.succ_le_of_lt hj)), block_on hcol]

/-- The offset added to each signed coefficient. -/
private def bias (P : PackParams) : ℕ := 2 ^ (P.w - 1)

/-- The offset is half the base for positive widths. -/
private theorem two_mul_bias {P : PackParams} (hw : 1 ≤ P.w) : 2 * bias P = 2 ^ P.w := by
  calc
    2 * bias P = 2 ^ (P.w - 1 + 1) := by rw [pow_succ']; rfl
    _ = _ := by rw [Nat.sub_add_cancel hw]

/-- The offset itself fits in one digit. -/
private theorem bias_lt {P : PackParams} (hw : 1 ≤ P.w) : bias P < 2 ^ P.w := by
  have hp : 0 < bias P := Nat.two_pow_pos _
  rw [← two_mul_bias hw]
  omega

/-- The repeated bias uses the same lane, row and column layout as the coefficients. -/
private theorem bias_pack {P : PackParams} (hw : 1 ≤ P.w) :
    digitBias P = packLanes P (fun _ _ _ => bias P) := by
  change copies (bias P) P.w (P.nz * P.nh * P.ts) = _
  rw [repEq _ _ _ (bias_lt hw)]
  change pack P.w (P.nz * P.nh * P.ts) (fun _ => bias P) = _
  rw [pack_const_group P.w (P.nz * P.nh) P.ts, pack_const_group P.w P.nz P.nh]
  have hwidth : P.w * (P.nz * P.nh) = C P := (Nat.mul_assoc _ _ _).symm
  rw [hwidth]
  rfl

/-- The signed packing is the sum of the weighted polynomial evaluations. -/
private theorem packLanes_eval {P : PackParams} {B : ℕ} {D : ℕ → Pol2}
    (hD : ∀ t, Bd (D t) B P.nz P.nh) :
    packLanes P (fun t j i => co (D t) i j) =
      ∑ t ∈ range P.ts, ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (D t) *
        2 ^ (P.w * P.nz * P.nh * t) := by
  simp only [packLanes, pack, C, rowBits]
  refine sum_congr rfl fun t _ => ?_
  rw [ev_eq_sum _ _ (hD t)]
  simp only [Int.cast_id, ← pow_mul]
  rfl

/-- Packing integers distributes over pointwise addition. -/
private theorem packLanes_add (P : PackParams) (f g : ℕ → ℕ → ℕ → ℤ) :
    packLanes P (fun t j i => f t j i + g t j i) = packLanes P f + packLanes P g := by
  simp only [packLanes, pack, add_mul, sum_add_distrib]

/-- Casting a natural-number packing gives the integer packing of its digits. -/
private theorem cast_packLanes (P : PackParams) (f : ℕ → ℕ → ℕ → ℕ) :
    (↑(packLanes P f) : ℤ) = packLanes P (fun t j i => (f t j i : ℤ)) := by
  simp [packLanes, pack]

/-- The natural digit obtained after adding the bias to a signed coefficient. -/
private noncomputable def biased (P : PackParams) (D : ℕ → Pol2) (t j i : ℕ) : ℕ :=
  (co (D t) i j + bias P).toNat

/-- Adding the bias makes each coefficient nonnegative and keeps it below the base. -/
private theorem biased_spec {P : PackParams} {B : ℕ} {D : ℕ → Pol2} (hw : 1 ≤ P.w)
    (hB : B < bias P) (hD : ∀ t, Bd (D t) B P.nz P.nh) (t j i : ℕ) :
    (biased P D t j i : ℤ) = co (D t) i j + bias P ∧ biased P D t j i < 2 ^ P.w := by
  have hB' : (B : ℤ) < (bias P : ℤ) := by exact_mod_cast hB
  have hlo := (neg_le_abs (co (D t) i j)).trans ((hD t).abs i j)
  have hhi := (le_abs_self (co (D t) i j)).trans ((hD t).abs i j)
  have hcast : (biased P D t j i : ℤ) = co (D t) i j + bias P :=
    Int.toNat_of_nonneg (by omega)
  have hbase : (2 : ℤ) * (bias P : ℤ) = ((2 ^ P.w : ℕ) : ℤ) := by
    exact_mod_cast two_mul_bias hw
  refine ⟨hcast, ?_⟩
  exact_mod_cast (show (biased P D t j i : ℤ) < ((2 ^ P.w : ℕ) : ℤ) by omega)

/-- The subtraction in the check equals the packing of the biased coefficients. -/
private theorem biased_value {P : PackParams} {a b B : ℕ} {D : ℕ → Pol2} (hw : 1 ≤ P.w)
    (hB : B < bias P) (hD : ∀ t, Bd (D t) B P.nz P.nh)
    (heval : (a : ℤ) - b = ∑ t ∈ range P.ts,
      ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (D t) * 2 ^ (P.w * P.nz * P.nh * t)) :
    a + digitBias P - b = packLanes P (biased P D) := by
  have hcastDigit (t j i : ℕ) := (biased_spec hw hB hD t j i).1
  have hcast : (↑(packLanes P (biased P D)) : ℤ) =
      packLanes P (fun t j i => co (D t) i j + (bias P : ℤ)) := by
    rw [cast_packLanes]
    simp only [hcastDigit]
  have hcastBias : (digitBias P : ℤ) = packLanes P (fun _ _ _ => (bias P : ℤ)) := by
    rw [bias_pack hw, cast_packLanes]
  rw [packLanes_add, packLanes_eval hD, ← heval, ← hcastBias] at hcast
  have hnonneg := Int.natCast_nonneg (packLanes P (biased P D))
  have hsub : b ≤ a + digitBias P := by omega
  apply Int.ofNat.inj
  change ((a + digitBias P - b : ℕ) : ℤ) = (↑(packLanes P (biased P D)) : ℤ)
  rw [Int.ofNat_sub hsub, Nat.cast_add, hcast]
  omega

/-- The exact comparison is lane uniqueness with the constant multiplier one. -/
private theorem exact_lanes {P : PackParams} {B : ℕ} {D : ℕ → Pol2}
    (hD : ∀ t, Bd (D t) B P.nz P.nh) (hB : 2 * B < 2 ^ P.w)
    (heval : (∑ t ∈ range P.ts, ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (D t) *
      2 ^ (P.w * P.nz * P.nh * t)) = 0) : ∀ t < P.ts, D t = 0 := by
  simpa using (lanes_eq_zero ({()} : Finset Unit)
    (c := fun _ => (1 : Pol2)) (q := fun _ => 1) (N := fun _ => D)
    (w := P.w) (nz := P.nz) (nh := P.nh) (ts := P.ts)
    (H := B) (zm := P.nz) (em := P.nh) (dz := 0) (de := 0)
    (fun _ _ => Fac.one) (fun _ _ t => hD t) (by simpa using hB) (by simp) (by simp)
    (b := (2 : ℤ) ^ (P.w * P.nz * P.nh * P.ts)) (k := 0) le_rfl (by simpa using heval))

/-- At a selected digit the masked equality forces the biased digit to equal the bias. -/
private theorem masked_coeff {P : PackParams} {q a b B : ℕ} {D : ℕ → Pol2} (hw : 1 ≤ P.w)
    (hB : B < bias P) (hD : ∀ t, Bd (D t) B P.nz P.nh)
    (heval : (a : ℤ) - b = ∑ t ∈ range P.ts,
      ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (D t) * 2 ^ (P.w * P.nz * P.nh * t))
    (hO : comparedLe P q = true)
    (hmask : (a + digitBias P - b) &&& comparedMask P q = digitBias P &&& comparedMask P q)
    {t j i : ℕ} (ht : t < P.ts) (hj : j < comparedPowers q t) (hi : i < P.nz) :
    co (D t) i j = 0 := by
  have hrows := mask_rows hO
  have hj' := hj.trans_le (hrows t ht)
  have hfit (t j i : ℕ) := (biased_spec hw hB hD t j i).2
  have hval := biased_value hw hB hD heval
  have hdigit := congrArg (fun x => laneDigit P x t j i) hmask
  change laneDigit P ((a + digitBias P - b) &&& comparedMask P q) t j i =
    laneDigit P (digitBias P &&& comparedMask P q) t j i at hdigit
  rw [laneDigit_and, laneDigit_and, mask_digit hrows ht hj hi, hval,
    laneDigit_pack hfit ht hj' hi, bias_pack hw,
    laneDigit_pack (fun _ _ _ => bias_lt hw) ht hj' hi] at hdigit
  change biased P D t j i &&& (2 ^ P.w - 1) = bias P &&& (2 ^ P.w - 1) at hdigit
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow (hfit t j i),
    Nat.and_two_pow_sub_one_of_lt_two_pow (bias_lt hw)] at hdigit
  have hcast := congrArg (fun x : ℕ => (x : ℤ)) hdigit
  change (biased P D t j i : ℤ) = bias P at hcast
  rw [(biased_spec hw hB hD t j i).1] at hcast
  omega

/-- The exact and masked comparisons both certify the claimed lane coefficients. -/
theorem compareSound : CompareSound := by
  intro P q a b B D hw hB hD heval htest
  cases q with
  | zero =>
      have hab : a = b := Nat.eq_of_beq_eq_true htest
      have hbase : 2 * B < 2 ^ P.w := by
        rw [← two_mul_bias hw]
        exact Nat.mul_lt_mul_of_pos_left hB (by decide)
      have hzero := exact_lanes hD hbase (heval.symm.trans (by rw [hab, sub_self]))
      intro t ht
      exact ⟨fun _ => hzero t ht, by simp [hzero t ht, RowCert.co_zero]⟩
  | succ q =>
      change lazyAnd (comparedLe P (q + 1)) (Nat.beq ((a + digitBias P - b) &&& comparedMask P (q +
          1))
        (digitBias P &&& comparedMask P (q + 1))) = true at htest
      simp only [lazyAnd_eq, Bool.and_eq_true] at htest
      intro t ht
      refine ⟨by simp, fun i j hj => ?_⟩
      by_cases hi : i < P.nz
      · exact masked_coeff hw hB hD heval htest.1 (Nat.eq_of_beq_eq_true htest.2) ht hj hi
      · exact (hD t).degx i j (Nat.le_of_not_gt hi)

end QED.Algebra.RatCert.Replay

end
