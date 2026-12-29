/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Mean
import Mathlib.Tactic.IntervalCases

/-!
# Coefficients in fields of 40 bits: the rules
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open scoped BigOperators

/-! ## Positional arithmetic -/

/-- Pack the first `n` digits in base `b`, starting with the least significant digit. -/
private def pack (b n : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, a k * b ^ k

/-- Separate the least significant digit from the rest of the packet. -/
private theorem pack_succ (b n : ℕ) (a : ℕ → ℕ) :
    pack b (n + 1) a = b * pack b n (fun k => a (k + 1)) + a 0 := by
  rw [pack, Finset.sum_range_succ', pack, Finset.mul_sum]
  simp only [pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ']
  ac_rfl

/-- A packet of `n` digits below the base fits in `n` places. -/
private theorem pack_lt {b n : ℕ} {a : ℕ → ℕ} (hb : 0 < b)
    (ha : ∀ k < n, a k < b) : pack b n a < b ^ n := by
  induction n generalizing a with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ, pow_succ]
    apply (Nat.div_lt_iff_lt_mul hb).mp
    rw [Nat.mul_add_div hb, Nat.div_eq_of_lt (ha 0 (Nat.zero_lt_succ n)), Nat.add_zero]
    exact ih (fun k hk => ha (k + 1) (Nat.succ_lt_succ hk))

/-- Division and remainder recover the digit at any place in a packet. -/
private theorem pack_digit {b n : ℕ} {a : ℕ → ℕ} (hb : 0 < b)
    (ha : ∀ k < n, a k < b) {k : ℕ} (hk : k < n) :
    pack b n a / b ^ k % b = a k := by
  induction n generalizing a k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ n ih =>
    rw [pack_succ]
    cases k with
    | zero => simp [Nat.mod_eq_of_lt (ha 0 hk)]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hb,
        Nat.div_eq_of_lt (ha 0 (Nat.zero_lt_succ n)), Nat.add_zero]
      exact ih (fun j hj => ha (j + 1) (Nat.succ_lt_succ hj)) (Nat.lt_of_succ_lt_succ hk)

/-- The digits reconstruct every number that fits in the specified places. -/
private theorem pack_expand {b n A : ℕ} (hb : 0 < b) (hA : A < b ^ n) :
    A = pack b n (fun k => A / b ^ k % b) := by
  induction n generalizing A with
  | zero =>
    have hzero : A = 0 := Nat.eq_zero_of_le_zero (by simpa using hA)
    simp [hzero, pack]
  | succ n ih =>
    have hdiv : A / b < b ^ n := (Nat.div_lt_iff_lt_mul hb).mpr (by
      simpa only [pow_succ] using hA)
    rw [pack_succ]
    simp only [pow_succ', ← Nat.div_div_eq_div_mul, pow_zero, Nat.div_one]
    rw [← ih hdiv, Nat.div_add_mod]

/-- Field extraction is digit extraction in base `2 ^ 40`. -/
private theorem fd_eq (A k : ℕ) : fieldAt A k = A / ((2 : ℕ) ^ 40) ^ k % 2 ^ 40 := by
  rw [fieldAt, pow_mul]

/-- Sixteen field places have a capacity of 640 bits. -/
private theorem field_capacity : (2 : ℕ) ^ 640 = ((2 : ℕ) ^ 40) ^ 16 := by
  rw [← pow_mul]

/-- The base for packing coefficients at their places is positive. -/
private theorem place_base_pos : 0 < (2 : ℕ) ^ 640 := by
  rw [field_capacity]
  exact pow_pos (Nat.two_pow_pos 40) 16

/-- A 640-bit coefficient is reconstructed from its sixteen fields. -/
private theorem pack_fields {A : ℕ} (hA : A < 2 ^ 640) :
    A = pack (2 ^ 40) 16 (fieldAt A) := by
  rw [field_capacity] at hA
  rw [funext (fd_eq A)]
  exact pack_expand (Nat.two_pow_pos 40) hA

/-- A packet of sixteen valid fields fits in 640 bits. -/
private theorem pack_fields_lt {a : ℕ → ℕ} (ha : ∀ k < 16, a k < 2 ^ 40) :
    pack (2 ^ 40) 16 a < 2 ^ 640 := by
  rw [field_capacity]
  exact pack_lt (Nat.two_pow_pos 40) ha

/-- The fields of a packet with valid digits are the input digits. -/
private theorem fd_pack {a : ℕ → ℕ} (ha : ∀ k < 16, a k < 2 ^ 40) {k : ℕ}
    (hk : k < 16) : fieldAt (pack (2 ^ 40) 16 a) k = a k := by
  rw [fd_eq]
  exact pack_digit (Nat.two_pow_pos 40) ha hk

/-- The remainder defining a field is below the field base. -/
private theorem fd_lt (A k : ℕ) : fieldAt A k < 2 ^ 40 := Nat.mod_lt _ (Nat.two_pow_pos 40)

/-! ## Arithmetic of coefficients -/

/-- Zero satisfies every field and degree bound. -/
private theorem sm_zero (M g : ℕ) : SmallFields 0 M g := by
  exact ⟨place_base_pos, by simp [fieldAt], by simp [fieldAt]⟩

/-- The zero coefficient evaluates to zero. -/
private theorem dec_zero (z e : ℂ) : fieldValue z e 0 = 0 := by
  simp [fieldValue, fieldAt]

/-- Increasing a field or degree bound preserves smallness. -/
private theorem sm_mono {A M g M' g' : ℕ} (h : SmallFields A M g) (hM : M ≤ M') (hg : g ≤ g') :
    SmallFields A M' g' :=
  ⟨h.lt, fun k hk => (h.le k hk).trans hM, fun k hk hkg => h.dg k hk (hg.trans_lt hkg)⟩

/-- Adding two coefficients with enough room in each field adds their digits. -/
private theorem coeff_add (z e : ℂ) {A B M N g : ℕ} (hA : SmallFields A M g) (hB : SmallFields B N
    g)
    (hMN : M + N < 2 ^ 40) : SmallFields (A + B) (M + N) g ∧
    (∀ k < 16, fieldAt (A + B) k = fieldAt A k + fieldAt B k) ∧ fieldValue z e (A + B) = fieldValue
        z e A + fieldValue z e B := by
  have hbound : ∀ k < 16, fieldAt A k + fieldAt B k ≤ M + N :=
    fun k hk => Nat.add_le_add (hA.le k hk) (hB.le k hk)
  have hdigits : ∀ k < 16, fieldAt A k + fieldAt B k < 2 ^ 40 := fun k hk => (hbound k hk).trans_lt
      hMN
  have hpack : A + B = pack (2 ^ 40) 16 (fun k => fieldAt A k + fieldAt B k) := by
    calc
      A + B = pack (2 ^ 40) 16 (fieldAt A) + pack (2 ^ 40) 16 (fieldAt B) :=
        congrArg₂ (· + ·) (pack_fields hA.lt) (pack_fields hB.lt)
      _ = _ := by simp only [pack, add_mul, Finset.sum_add_distrib]
  have hfd : ∀ k < 16, fieldAt (A + B) k = fieldAt A k + fieldAt B k := by
    intro k hk
    rw [hpack]
    exact fd_pack hdigits hk
  refine ⟨⟨hpack.symm ▸ pack_fields_lt hdigits, ?_, ?_⟩, hfd, ?_⟩
  · intro k hk
    rw [hfd k hk]
    exact hbound k hk
  · intro k hk hkg
    rw [hfd k hk, hA.dg k hk hkg, hB.dg k hk hkg, Nat.zero_add]
  · simp only [fieldValue, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hfd k (Finset.mem_range.mp hk), Nat.cast_add]
    simp only [add_mul]

/-- Natural scalar multiplication with enough room in each field scales every digit. -/
private theorem coeff_mul (z e : ℂ) (r : ℕ) {A M g : ℕ} (hA : SmallFields A M g)
    (hr : r * M < 2 ^ 40) : SmallFields (r * A) (r * M) g ∧
    (∀ k < 16, fieldAt (r * A) k = r * fieldAt A k) ∧ fieldValue z e (r * A) = r * fieldValue z e
        A := by
  have hbound : ∀ k < 16, r * fieldAt A k ≤ r * M := fun k hk => Nat.mul_le_mul_left r (hA.le k hk)
  have hdigits : ∀ k < 16, r * fieldAt A k < 2 ^ 40 := fun k hk => (hbound k hk).trans_lt hr
  have hpack : r * A = pack (2 ^ 40) 16 (fun k => r * fieldAt A k) := by
    calc
      r * A = r * pack (2 ^ 40) 16 (fieldAt A) := congrArg (r * ·) (pack_fields hA.lt)
      _ = _ := by simp only [pack, Finset.mul_sum, mul_assoc]
  have hfd : ∀ k < 16, fieldAt (r * A) k = r * fieldAt A k := by
    intro k hk
    rw [hpack]
    exact fd_pack hdigits hk
  refine ⟨⟨hpack.symm ▸ pack_fields_lt hdigits, ?_, ?_⟩, hfd, ?_⟩
  · intro k hk
    rw [hfd k hk]
    exact hbound k hk
  · intro k hk hkg
    rw [hfd k hk, hA.dg k hk hkg, Nat.mul_zero]
  · simp only [fieldValue, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hfd k (Finset.mem_range.mp hk), Nat.cast_mul]
    simp only [mul_assoc]

/-! ## Shifting a coefficient -/

/-- Trailing zero terms may be dropped from a range sum. -/
private theorem sum_range_truncate {α : Type*} [AddCommMonoid α] {m n : ℕ} (hm : m ≤ n)
    (f : ℕ → α) (hz : ∀ k < n, m ≤ k → f k = 0) :
    (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range m, f k := by
  symm
  apply Finset.sum_subset (Finset.range_mono hm)
  intro k hk hkm
  exact hz k (Finset.mem_range.mp hk) (Nat.le_of_not_lt (fun h => hkm (Finset.mem_range.mpr h)))

/-- Leading zero terms in a range sum may be dropped by shifting its starting index. -/
private theorem sum_range_from {α : Type*} [AddCommMonoid α] {c n : ℕ} (hc : c ≤ n)
    (f : ℕ → α) (hz : ∀ k < c, f k = 0) :
    (∑ k ∈ Finset.range n, f k) = ∑ j ∈ Finset.range (n - c), f (c + j) := by
  have hzero : (∑ k ∈ Finset.range c, f k) = 0 :=
    Finset.sum_eq_zero (fun k hk => hz k (Finset.mem_range.mp hk))
  calc
    _ = ∑ k ∈ Finset.range (c + (n - c)), f k := by rw [Nat.add_sub_of_le hc]
    _ = _ := by rw [Finset.sum_range_add, hzero, zero_add]

/-- A left shift by whole fields moves each digit and fills the lower fields with zero. -/
private theorem fd_shift (A k c : ℕ) :
    fieldAt (Nat.shiftLeft A (40 * c)) k = if c ≤ k then fieldAt A (k - c) else 0 := by
  by_cases hck : c ≤ k
  · have he : 40 * k = 40 * c + 40 * (k - c) := by omega
    simp only [ite_eq_left hck, fieldAt, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    rw [he, pow_add, Nat.mul_comm A (2 ^ (40 * c)), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]
  · have he : 40 * c = 40 * k + (40 * (c - k - 1) + 40) := by omega
    simp only [ite_eq_right hck, fieldAt, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    rw [he, pow_add, ← Nat.mul_assoc, Nat.mul_right_comm A,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _), pow_add, ← Nat.mul_assoc, Nat.mul_mod_left]

/-- The degree bound forces the fields that would shift past the packet to be zero. -/
private theorem fd_before_shift {A M g c : ℕ} (hA : SmallFields A M g) (hc : g + c ≤ 7)
    {k : ℕ} (hk : k < 16) (hkc : 16 - c ≤ k) : fieldAt A k = 0 := by
  exact hA.dg k hk (by omega)

/-- A shift within the degree bound still fits in sixteen fields. -/
private theorem sm_shift {A M g c : ℕ} (hA : SmallFields A M g) (hc : g + c ≤ 7) :
    SmallFields (Nat.shiftLeft A (40 * c)) M (g + c) := by
  have hshort : A = pack (2 ^ 40) (16 - c) (fieldAt A) := by
    calc
      A = pack (2 ^ 40) 16 (fieldAt A) := pack_fields hA.lt
      _ = _ := sum_range_truncate (Nat.sub_le 16 c) _ (fun k hk hkc => by
        rw [fd_before_shift hA hc hk hkc, zero_mul])
  have hlt : A < ((2 : ℕ) ^ 40) ^ (16 - c) := by
    rw [hshort]
    exact pack_lt (by decide) (fun k _ => fd_lt A k)
  refine ⟨?_, ?_, ?_⟩
  · calc
      Nat.shiftLeft A (40 * c) = A * ((2 : ℕ) ^ 40) ^ c := by
        rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, pow_mul]
      _ < ((2 : ℕ) ^ 40) ^ (16 - c) * ((2 : ℕ) ^ 40) ^ c :=
        Nat.mul_lt_mul_of_pos_right hlt (pow_pos (by decide) _)
      _ = 2 ^ 640 := by rw [← pow_add, show 16 - c + c = 16 by omega, ← pow_mul]
  · intro k hk
    rw [fd_shift]
    split_ifs
    · exact hA.le _ (by omega)
    · exact Nat.zero_le _
  · intro k hk hkg
    rw [fd_shift]
    split_ifs
    · exact hA.dg _ (by omega) (by omega)
    · rfl

/-- A shift within the degree bound multiplies the decoded coefficient by `z ^ c`. -/
private theorem dec_shift (z e : ℂ) {A M g c : ℕ} (hA : SmallFields A M g) (hc : g + c ≤ 7) :
    fieldValue z e (Nat.shiftLeft A (40 * c)) = z ^ c * fieldValue z e A := by
  unfold fieldValue
  rw [sum_range_from (show c ≤ 16 by omega) _ (fun k hk => by
    simp only [fd_shift, ite_eq_right (Nat.not_le_of_gt hk), Nat.cast_zero, zero_mul])]
  rw [sum_range_truncate (Nat.sub_le 16 c) _ (fun k hk hkc => by
    simp [fd_before_shift hA hc hk hkc]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < 16 - c := Finset.mem_range.mp hj
  simp only [fd_shift, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  by_cases hd : g < j % 8
  · simp [hA.dg j (by omega) hd]
  · have hmod : (c + j) % 8 = c + j % 8 := by omega
    have hdiv : (c + j) / 8 = j / 8 := by omega
    rw [hmod, hdiv, pow_add]
    ac_rfl

/-! ## Mask tests and exact division -/

/-- Bitwise intersection commutes with field extraction. -/
private theorem fd_and (A m k : ℕ) : fieldAt (A &&& m) k = fieldAt A k &&& fieldAt m k := by
  simp only [fieldAt, Nat.and_div_two_pow, Nat.and_mod_two_pow]

/-- A number accepted by a mask is bounded by the mask in every field and in total. -/
private theorem mask_bounds {A m : ℕ} (h : A &&& m = A) :
    A ≤ m ∧ ∀ k, fieldAt A k ≤ fieldAt m k := by
  refine ⟨h ▸ Nat.and_le_right, fun k => ?_⟩
  have hf := congrArg (fun x => fieldAt x k) h
  rw [fd_and] at hf
  exact hf ▸ Nat.and_le_right

/-- The relation mask permits 12 bits in precisely the constant, `z`, and `e` fields. -/
private theorem coeff_mask {A : ℕ} (h : smallFields A = true) : SmallFields A 4095 1 := by
  simp only [smallFields, Nat.beq_eq, Nat.land_eq] at h
  obtain ⟨htot, hfd⟩ := mask_bounds h
  refine ⟨htot.trans_lt ?_, ?_, ?_⟩
  · rw [field_capacity]
    decide
  · intro k hk
    refine (hfd k).trans ?_
    rw [fd_eq]
    interval_cases k <;> decide
  · intro k hk hg
    apply Nat.eq_zero_of_le_zero
    refine (hfd k).trans (Nat.le_of_eq ?_)
    rw [fd_eq]
    revert hg
    interval_cases k <;> decide

/-- The division mask permits 28 bits per field in a sixteen-field coefficient. -/
private theorem okD_small {a : ℕ} (ha : fieldsLt28 a = true) : SmallFields a (2 ^ 28 - 1) 7 := by
  simp only [fieldsLt28, Nat.beq_eq, Nat.land_eq] at ha
  obtain ⟨htot, hfd⟩ := mask_bounds ha
  refine ⟨htot.trans_lt ?_, ?_, ?_⟩
  · rw [field_capacity]
    decide
  · intro k hk
    refine (hfd k).trans ?_
    rw [fd_eq]
    interval_cases k <;> decide
  · intro k hk hg
    omega

/-- A positive exact divisor preserves the degree and field bounds on the quotient. -/
private theorem coeff_div (z e : ℂ) {D a M g : ℕ} (h : SmallFields (D * a) M g) (hpos : 1 ≤ D)
    (hD : D ≤ 1023) (ha : fieldsLt28 a = true) : SmallFields a M g ∧ fieldValue z e (D * a) = D *
        fieldValue z e a := by
  have hs := okD_small ha
  have hcarry : D * (2 ^ 28 - 1) < 2 ^ 40 :=
    (Nat.mul_le_mul_right (2 ^ 28 - 1) hD).trans_lt (by decide)
  obtain ⟨_, hfd, hdec⟩ := coeff_mul z e D hs hcarry
  have hle (k : ℕ) : fieldAt a k ≤ D * fieldAt a k := Nat.le_mul_of_pos_left _ hpos
  refine ⟨⟨hs.lt, ?_, ?_⟩, hdec⟩
  · intro k hk
    exact (hle k).trans ((hfd k hk).symm ▸ h.le k hk)
  · intro k hk hg
    exact Nat.eq_zero_of_le_zero ((hle k).trans (by rw [← hfd k hk, h.dg k hk hg]))

/-! ## Balancing contributions -/

/-- A single entry of the contributions list `Contributions`. -/
private abbrev Contribution := ℕ × ℕ × ℕ × ℕ

/-- Sum just the entries assigned to one place. -/
private def placeSum {α : Type*} [AddMonoid α] (L : Contributions) (v : Contribution → α) (i : ℕ) :
    α :=
  (L.map fun u => if u.1 = i then v u else 0).sum

/-- Summing by place commutes with applying a place-dependent additive map and totaling. -/
private theorem sum_by_place {α β : Type*} [AddMonoid α] [AddCommMonoid β]
    (L : Contributions) (v : Contribution → α) (f : ℕ → α →+ β) {n : ℕ} (hn : ∀ u ∈ L, u.1 < n) :
    (L.map fun u => f u.1 (v u)).sum = ∑ i ∈ Finset.range n, f i (placeSum L v i) := by
  induction L with
  | nil => simp [placeSum]
  | cons u L ih =>
    have hu : u.1 ∈ Finset.range n := Finset.mem_range.mpr (hn u (by simp))
    have htail := ih (fun w hw => hn w (List.mem_cons_of_mem _ hw))
    have hhead : (∑ i ∈ Finset.range n, f i (if u.1 = i then v u else 0)) = f u.1 (v u) := by
      simp [apply_ite, hu]
    simp only [placeSum, List.map_cons, List.sum_cons, map_add, Finset.sum_add_distrib] at htail ⊢
    rw [hhead, ← htail]

/-- The shifted total is the positional packet of the sums at each place. -/
private theorem pack_places (L : Contributions) (v : Contribution → ℕ) {n : ℕ} (hn : ∀ u ∈ L,
    u.1 < n) :
    (L.map fun u => atPlace (v u) u.1).sum = pack (2 ^ 640) n (placeSum L v) := by
  calc
    _ = (L.map fun u => v u * ((2 ^ 640) ^ u.1)).sum := by
      simp only [atPlace, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_eq, pow_mul]
    _ = _ := sum_by_place L v (fun i => AddMonoidHom.mulRight (((2 : ℕ) ^ 640) ^ i)) hn

/-- At a single place the total bound prevents carries, so decoding commutes with summation. -/
private theorem place_small (z e : ℂ) (L : Contributions) (v : Contribution → ℕ) (i : ℕ)
    (hv : ∀ u ∈ L, SmallFields (v u) u.2.2.2 7) (hS : (L.map fun u => u.2.2.2).sum < 2 ^ 40) :
    SmallFields (placeSum L v i) (L.map fun u => u.2.2.2).sum 7 ∧
      fieldValue z e (placeSum L v i) = placeSum L (fun u => fieldValue z e (v u)) i := by
  induction L with
  | nil => exact ⟨sm_zero 0 7, dec_zero z e⟩
  | cons u L ih =>
    let s := (L.map fun w => w.2.2.2).sum
    have hs : u.2.2.2 + s < 2 ^ 40 := hS
    obtain ⟨htail, hdec⟩ := ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      ((Nat.le_add_left s _).trans_lt hs)
    have hhead : SmallFields (if u.1 = i then v u else 0) u.2.2.2 7 := by
      split_ifs
      · exact hv u (by simp)
      · exact sm_zero _ _
    obtain ⟨hsm, _, hadd⟩ := coeff_add z e hhead htail hs
    refine ⟨hsm, ?_⟩
    simp only [placeSum, List.map_cons, List.sum_cons] at hadd hdec ⊢
    rw [hadd, hdec]
    by_cases hui : u.1 = i <;> simp [hui, dec_zero]

/-- The weighted evaluation of the entries can be summed over their places. -/
private theorem eval_places (F : ℕ → ℂ) (z e : ℂ) (K : ℕ) (L : Contributions) (v : Contribution → ℕ)
    {n : ℕ} (hn : ∀ u ∈ L, u.1 < n) (hv : ∀ u ∈ L, SmallFields (v u) u.2.2.2 7)
    (hS : (L.map fun u => u.2.2.2).sum < 2 ^ 40) :
    (L.map fun u => fieldValue z e (v u) * F (key K u.1)).sum =
      ∑ i ∈ Finset.range n, fieldValue z e (placeSum L v i) * F (key K i) := by
  calc
    _ = ∑ i ∈ Finset.range n, placeSum L (fun u => fieldValue z e (v u)) i * F (key K i) :=
      sum_by_place L (fun u => fieldValue z e (v u)) (fun i => AddMonoidHom.mulRight (F (key K i)))
          hn
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(place_small z e L v i hv hS).2]

/-- Equal shifted totals give equal coefficients at each place and hence cancel in evaluation. -/
private theorem coeff_bal (F : ℕ → ℂ) (z e : ℂ) (K : ℕ) (L : Contributions) {S : ℕ}
    (hL : L.Ok S) (hS : S < 2 ^ 40) (heq : L.p = L.n) : L.val F z e K = 0 := by
  let p : Contribution → ℕ := fun u => u.2.1
  let q : Contribution → ℕ := fun u => u.2.2.1
  let n := L.toFinset.sup (fun u => u.1) + 1
  have hn : ∀ u ∈ L, u.1 < n := fun u hu =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun w : Contribution => w.1) (List.mem_toFinset.mpr hu))
  have hp : ∀ u ∈ L, SmallFields (p u) u.2.2.2 7 := fun u hu => (hL.1 u hu).1
  have hq : ∀ u ∈ L, SmallFields (q u) u.2.2.2 7 := fun u hu => (hL.1 u hu).2
  have hs := hL.2.trans_lt hS
  have hpack : pack (2 ^ 640) n (placeSum L p) = pack (2 ^ 640) n (placeSum L q) :=
    (pack_places L p hn).symm.trans (heq.trans (pack_places L q hn))
  have hdigit : ∀ i < n, placeSum L p i = placeSum L q i := by
    intro i hi
    calc
      placeSum L p i = pack (2 ^ 640) n (placeSum L p) / (2 ^ 640) ^ i % 2 ^ 640 :=
        (pack_digit place_base_pos (fun j _ => (place_small z e L p j hp hs).1.lt) hi).symm
      _ = pack (2 ^ 640) n (placeSum L q) / (2 ^ 640) ^ i % 2 ^ 640 := by rw [hpack]
      _ = placeSum L q i := pack_digit place_base_pos (fun j _ =>
          (place_small z e L q j hq hs).1.lt) hi
  have hval : (L.map fun u => fieldValue z e (p u) * F (key K u.1)).sum =
      (L.map fun u => fieldValue z e (q u) * F (key K u.1)).sum := by
    rw [eval_places F z e K L p hn hp hs, eval_places F z e K L q hn hq hs]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hdigit i (Finset.mem_range.mp hi)]
  change (L.map fun u => (fieldValue z e (p u) - fieldValue z e (q u)) * F (key K u.1)).sum = 0
  simp only [sub_mul]
  rw [List.sum_hom₂ L (· - ·) (fun a b c d => add_sub_add_comm a b c d) (sub_self 0), hval,
      sub_self]

/-- The coefficient arithmetic and cancellation rules for row replay. -/
theorem fieldArithmetic : FieldArithmetic :=
  { zero := fun z e => ⟨sm_zero 0 0, dec_zero z e⟩
    mono := fun _ _ _ _ _ => sm_mono
    add := fun z e _ _ _ _ _ => coeff_add z e
    mul := fun z e r _ _ _ => coeff_mul z e r
    shift := fun z e _ _ _ _ hA hc => ⟨sm_shift hA hc, dec_shift z e hA hc⟩
    div := fun z e _ _ _ _ => coeff_div z e
    mask := fun _ => coeff_mask
    bal := fun F z e K L _ => coeff_bal F z e K L }

end QED.Algebra.RatCert.Replay

end
