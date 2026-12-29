/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.SegmentChecks

/-!
# Certificate Coverage

How successive label checks account for all terms, and how to read the multipliers.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations
open Finset

/-! ### the chain of the groups -/
/-- all labels up to `F` are done, `s` is the sum of the coefficients of the places used -/
def Ch (T : Tr) (F s : Nat) : Prop := 2 ^ 175 ≤ F ∧ ∃ A : List Pl, A.Nodup ∧ (∀ p ∈ A, (p.c < 8192 ∧
    p.r < 32) ∧ p.lab T + 2 ^ 175 ≤ F) ∧ (A.map (Pl.co T)).sum = s ∧
  ∀ L, (2 ^ 11008 : Int) ∣ ((A.filter fun p => p.lab T == L).map (Pl.val T)).sum ∧ ((A.filter fun p
      => p.lab T == L).map (Pl.co T)).sum < 2 ^ 17
/-- With no places used, all labels up to `2 ^ 175` are done and the sum of the coefficients is
zero. -/
theorem ch0 (T : Tr) : Ch T (nat_lit 47890485652059026823698344598447161988085597568237568) (nat_lit
    0) := by
  exact ⟨by decide +kernel, [], List.nodup_nil, by simp, rfl,
    fun _ => ⟨dvd_zero _, Nat.two_pow_pos 17⟩⟩
/-- The sum of a natural-number function over a filtered list is at most its sum over the whole
list. -/
theorem sum_filter_le (f : Pl → Nat) (q : Pl → Bool) (A : List Pl) : ((A.filter q).map f).sum ≤
    (A.map f).sum := by
  induction A with
  | nil => simp
  | cons a A ih => by_cases h : q a <;> simp [h] <;> omega
/-- one more group: `R` is the checked result of the run -/
theorem chS {T : Tr} {F s F' s' R We : Nat} (r : Run T) (g : r.run F (nat_lit 0) = R) (h : Ch T F s)
    (h1 : Nat.beq R (Nat.add (Nat.mul F' (nat_lit 4294967296)) We) = true) (h0 : Nat.ble (nat_lit 1)
        We = true) (h2 : Nat.ble (Nat.succ F') (nat_lit
        47890485652059026906774094335004404044573538835759104) = true)
    (h4 : Nat.ble We (nat_lit 131071) = true) (h3 : Nat.beq (Nat.add s We) s' = true) : Ch T F' s'
        := by
  have e1 : R = F' * 4294967296 + We := Nat.eq_of_beq_eq_true h1
  have e0 : 1 ≤ We := Nat.le_of_ble_eq_true h0
  have e2 : F' + 1 ≤ 47890485652059026906774094335004404044573538835759104 := Nat.le_of_ble_eq_true
      h2
  have e3 : s + We = s' := Nat.eq_of_beq_eq_true h3
  have e4 : We ≤ 131071 := Nat.le_of_ble_eq_true h4
  clear h1 h0 h2 h3 h4
  have hne : r.run F (nat_lit 0) ≠ 0 := by rw [g, e1]; omega
  obtain ⟨Fe, W, a1, a2, a3, a4⟩ := r.ok _ _ hne
  rw [g, e1] at a1
  have b1 : Fe = F' ∧ W = We := by norm_num at a1 a2; omega
  obtain ⟨rfl, rfl⟩ := b1
  obtain ⟨hF, A, c1, c2, c3, c4⟩ := h
  obtain ⟨B, d1, d2, d3, d4⟩ := a4 hF (by norm_num; omega)
  have hBL : ∀ L, ((B.filter fun p => p.lab T == L).map (Pl.co T)).sum < 2 ^ 17 := fun L => by
    have := sum_filter_le (Pl.co T) (fun p => p.lab T == L) B
    have d3' : (B.map (Pl.co T)).sum = W := by rw [← d3]; exact (Nat.zero_add _).symm
    omega
  refine ⟨le_trans hF a3, A ++ B, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨c1, d1, fun p hp q hq e => ?_⟩
    have := (c2 p hp).2; have := (d2 q hq).2.1; rw [← e] at this; omega
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact ⟨(c2 p hp).1, le_trans (c2 p hp).2 a3⟩
    · exact ⟨(d2 p hp).1, (d2 p hp).2.2⟩
  · rw [List.map_append, List.sum_append, c3, ← e3]
    have d3' : (B.map (Pl.co T)).sum = W := by rw [← d3]; exact (Nat.zero_add _).symm
    rw [d3']
  · intro L
    rw [List.filter_append, List.map_append, List.sum_append, List.map_append, List.sum_append]
    refine ⟨dvd_add (c4 L).1 (d4 L), ?_⟩
    by_cases hL : L + 2 ^ 175 ≤ F
    · rw [List.filter_eq_nil_iff.2 (fun p hp => by
        have := (d2 p hp).2.1
        simp only [beq_iff_eq]
        omega : ∀ p ∈ B, ¬ (p.lab T == L) = true)]
      simpa using (c4 L).2
    · rw [List.filter_eq_nil_iff.2 (fun p hp => by
        have := (c2 p hp).2
        simp only [beq_iff_eq]
        omega : ∀ p ∈ A, ¬ (p.lab T == L) = true)]
      simpa using hBL L

/-! ### the sum of the lowest 16 bits of all lanes -/
theorem on_mul (n : Nat) : on n * (2 ^ 192 - 1) + 1 = 2 ^ (192 * n) := by
  induction n with
  | zero => simp [on]
  | succ n ih =>
    show (1 + on n * 2 ^ 192) * (2 ^ 192 - 1) + 1 = _
    rw [show 192 * (n + 1) = 192 * n + 192 by ring, pow_add, ← ih]
    generalize on n = k
    have : (2 : Nat) ^ 192 = (2 ^ 192 - 1) + 1 := by norm_num
    generalize (2 : Nat) ^ 192 - 1 = b at *
    rw [this]; ring
private theorem ones_eq (n : Nat) : ones (nat_lit 192) n = on n := by
  show (2 ^ (192 * n) - 1) / (2 ^ 192 - 1) = on n
  rw [← on_mul n, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by norm_num)
/-- Keeps the low 16 bits in each of the first `n` lanes. -/
def LS : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, f => f % 2 ^ 16 + LS n (f / 2 ^ 192) * 2 ^ 192
private theorem LS_eq (n f : Nat) : f &&& (on n * 65535) = LS n f := by
  induction n generalizing f with
  | zero => simp [on, LS]
  | succ n ih =>
    rw [LS, ← ih, on, show (1 + on n * 2 ^ 192) * 65535 = 65535 + (on n * 65535) * 2 ^ 192 by ring]
    have hf := (Nat.mod_add_div' f (2 ^ 192)).symm
    conv_lhs => rw [hf]
    rw [land_lane 192 _ _ _ _ (Nat.mod_lt _ (by norm_num)) (by norm_num)]
    congr 1
    rw [show (65535 : Nat) = 2 ^ 16 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))]
private theorem LS_mod (n f : Nat) : LS n f
    ≡ ∑ i ∈ range n, f / 2 ^ (192 * i) % 2 ^ 16 [MOD 2 ^ 192 - 1] :=
    by
  induction n generalizing f with
  | zero => exact Nat.ModEq.refl _
  | succ n ih =>
    rw [LS, sum_range_succ', Nat.add_comm]
    refine Nat.ModEq.add ?_ (by simp; exact Nat.ModEq.refl _)
    have h1 : LS n (f / 2 ^ 192) * 2 ^ 192 ≡ LS n (f / 2 ^ 192) * 1 [MOD 2 ^ 192 - 1] :=
        Nat.ModEq.mul_left _ (by decide)
    refine h1.trans ?_
    rw [Nat.mul_one]
    refine (ih _).trans ?_
    rw [sum_congr rfl fun i _ => by rw [Nat.div_div_eq_div_mul, ← pow_add, show 192 + 192 * i = 192
        * (i + 1) by ring]]
/-- The packed weight calculation sums the unsigned coefficients in the segment. -/
theorem wsum_eq (st f : Nat) (h : st ≤ 1024) : wsum st f = ∑ i ∈ range (32 * st), f / 2 ^ (192 * i)
    % 2 ^ 16 := by
  have h1 : wsum st f = (f &&& (ones (nat_lit 192) (32 * st) * 65535)) % (2 ^ 192 - 1) := rfl
  rw [h1, ones_eq, LS_eq, LS_mod]
  apply Nat.mod_eq_of_lt
  have h2 : ∑ i ∈ range (32 * st), f / 2 ^ (192 * i) % 2 ^ 16 ≤ ∑ i ∈ range (32 * st), 65535 :=
      sum_le_sum fun i _ => by
    have := Nat.mod_lt (f / 2 ^ (192 * i)) (show 0 < 2 ^ 16 by norm_num); omega
  rw [sum_const, card_range, smul_eq_mul] at h2
  have : 32 * st * 65535 ≤ 32 * 1024 * 65535 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
  norm_num at *; omega

/-! ### the orders of a multiplier -/
/-- `v` is modulo `(d-4)^17` the polynomial with the coefficients `z` -/
def BI : Nat := ∑ k ∈ range 16, 2 ^ 670 * 2 ^ (688 * k)
/-- The mask for checking the upper bits of each multiplier coefficient. -/
def HI : Nat := ∑ k ∈ range 16, (2 ^ 17 - 1) * 2 ^ 671 * 2 ^ (688 * k)
/-- the coefficient of order `k` -/
def zd (v k : Nat) : Int := ((v / 2 ^ 64 + BI) / 2 ^ (688 * k) % 2 ^ 688 : Nat) - 2 ^ 670
/-- The tag, size and coefficient bounds for an encoded multiplier. -/
def ZV (v : Nat) : Prop := TaggedVal v ∧ ∀ k, k < 16 → |zd v k| ≤ 2 ^ 670
private theorem dig_hi_aux (hi lo width n x : Nat) (hwidth : width = hi + lo)
    (h : x &&& (∑ k ∈ range n, (2 ^ hi - 1) * 2 ^ lo * 2 ^ (width * k)) = 0) :
    ∀ k, k < n → x / 2 ^ (width * k) % 2 ^ width < 2 ^ lo := by
  subst width
  induction n generalizing x with
  | zero => exact fun k hk => (Nat.not_lt_zero k hk).elim
  | succ n ih =>
    have hshift (k : Nat) : (2 ^ hi - 1) * 2 ^ lo * 2 ^ ((hi + lo) * (k + 1)) =
        (2 ^ hi - 1) * 2 ^ lo * 2 ^ ((hi + lo) * k) * 2 ^ (hi + lo) := by
      rw [Nat.mul_succ, pow_add, ← Nat.mul_assoc]
    rw [sum_range_succ', Nat.mul_zero, pow_zero, Nat.mul_one, sum_congr rfl fun k _ => hshift k,
      ← sum_mul, Nat.add_comm] at h
    have hk0 : (2 ^ hi - 1) * 2 ^ lo < 2 ^ (hi + lo) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos hi) Nat.zero_lt_one)
        (Nat.two_pow_pos lo)
    rw [(Nat.mod_add_div' x (2 ^ (hi + lo))).symm,
      land_lane (hi + lo) _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)) hk0] at h
    obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp h
    have htail := ih _ ((Nat.mul_eq_zero.mp h2).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos _)))
    intro k hk
    cases k with
    | zero =>
      rw [Nat.mul_zero, pow_zero, Nat.div_one]
      have hy : x % 2 ^ (hi + lo) < 2 ^ (hi + lo) := Nat.mod_lt _ (Nat.two_pow_pos _)
      generalize x % 2 ^ (hi + lo) = y at h1 hy ⊢
      by_contra hc
      rw [(Nat.mod_add_div' y (2 ^ lo)).symm,
        show (2 ^ hi - 1) * 2 ^ lo = 0 + (2 ^ hi - 1) * 2 ^ lo from (Nat.zero_add _).symm,
        land_lane lo _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _), Nat.and_zero,
        Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod] at h1
      have h5 : y / 2 ^ lo < 2 ^ hi := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
        exact hy
      rw [Nat.mod_eq_of_lt h5] at h1
      have h6 : 1 ≤ y / 2 ^ lo := (Nat.one_le_div_iff (Nat.two_pow_pos _)).2 (Nat.not_lt.mp hc)
      have h7 : 0 < y / 2 ^ lo * 2 ^ lo := Nat.mul_pos h6 (Nat.two_pow_pos _)
      exact (Nat.ne_of_gt h7) h1
    | succ k =>
      have hk' := htail k (Nat.lt_of_succ_lt_succ hk)
      rwa [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm (hi + lo), ← Nat.mul_succ] at hk'

/-- If `x` has no bits in the upper 17 bits of each of `n` fields of 688 bits, then every field
is below `2 ^ 671`. -/
theorem dig_hi (n x : Nat) (h : x &&& (∑ k ∈ range n, (2 ^ 17 - 1) * 2 ^ 671 * 2 ^ (688 * k)) = 0) :
    ∀ k, k < n → x / 2 ^ (688 * k) % 2 ^ 688 < 2 ^ 671 := dig_hi_aux 17 671 688 n x rfl h

/-- Every natural number is the sum of its first `n` fields of 688 bits plus a multiple of `2 ^
(688 * n)`. -/
theorem dig_sum (n x : Nat) : ∃ q, x = (∑ k ∈ range n, x / 2 ^ (688 * k) % 2 ^ 688 * 2 ^ (688 * k))
    + q * 2 ^ (688 * n) := by
  refine ⟨x / 2 ^ (688 * n), ?_⟩
  have h : ∑ k ∈ range n, x / 2 ^ (688 * k) % 2 ^ 688 * 2 ^ (688 * k) = x % 2 ^ (688 * n) := by
    induction n with
    | zero => rw [sum_range_zero, Nat.mul_zero, pow_zero, Nat.mod_one]
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.mul_succ, pow_add, Nat.mod_mul, Nat.mul_comm (x / _ % _)]
  rw [h]
  exact (Nat.mod_add_div' x _).symm
/-- The digits `zd v k` for `k < 16` reproduce `v / 2 ^ 64` modulo `2 ^ 11008`. -/
theorem zd_sum (v : Nat) : (2 ^ 11008 : Int) ∣ ((v / 2 ^ 64 : Nat) : Int) - ∑ k ∈ range 16, zd v k *
    2 ^ (688 * k) := by
  obtain ⟨q, hq⟩ := dig_sum 16 (v / 2 ^ 64 + BI)
  refine ⟨q, ?_⟩
  have h1 : ∑ k ∈ range 16, zd v k * 2 ^ (688 * k) = ((∑ k ∈ range 16, (v / 2 ^ 64 + BI) / 2 ^ (688
      * k) % 2 ^ 688 * 2 ^ (688 * k) : Nat) : Int) - (BI : Nat) := by
    unfold zd
    generalize (v / 2 ^ 64 + BI) = x
    rw [BI, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact sub_mul _ _ _
  rw [h1]
  have h2 : ((v / 2 ^ 64 + BI : Nat) : Int) = ((∑ k ∈ range 16, (v / 2 ^ 64 + BI) / 2 ^ (688 * k) %
      2 ^ 688 * 2 ^ (688 * k) : Nat) : Int) + q * 2 ^ 11008 := by
    conv_lhs => rw [hq]
    rw [Nat.cast_add, Nat.cast_mul q, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_add] at h2
  generalize (2 : Int) ^ 11008 = m at h2 ⊢
  linear_combination h2
end QED.FourLoop.GroupV.Relations
