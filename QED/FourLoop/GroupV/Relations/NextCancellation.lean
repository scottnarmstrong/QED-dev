/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextLabels
public import QED.FourLoop.GroupV.Relations.CoefficientCancellation

/-!
# Cancellation, 24 orders

Tree coverage, digit bounds, and cancellation at each label and Laurent order.
-/

@[expose] public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.Relations.Next

open Finset

noncomputable section

/-- all labels up to `F` are done, `s` is the sum of the coefficients of the places used -/
def Ch (T : Tr) (F s : Nat) : Prop := 2 ^ 175 ≤ F ∧ ∃ A : List Pl, A.Nodup ∧ (∀ p ∈ A, (p.c < 8192 ∧
    p.r < 32) ∧ p.lab T + 2 ^ 175 ≤ F) ∧ (A.map (Pl.co T)).sum = s ∧
  ∀ L, (2 ^ 125952 : Int) ∣ ((A.filter fun p => p.lab T == L).map (Pl.val T)).sum ∧ ((A.filter fun p
      => p.lab T == L).map (Pl.co T)).sum < 2 ^ 17

/-- Starts the coverage proof with the empty list of places. -/
theorem ch0 (T : Tr) : Ch T (nat_lit 47890485652059026823698344598447161988085597568237568) (nat_lit
    0) := by
  exact ⟨by decide +kernel, [], List.nodup_nil, by simp, rfl,
    fun _ => ⟨dvd_zero _, Nat.two_pow_pos 17⟩⟩

/-- one more group: `R` is the checked result of the run -/
theorem chS {T : Tr} {F s F' s' R We : Nat} (r : Run T) (g : r.run F (nat_lit 0) = R) (h : Ch T F s)
    (h1 : Nat.beq R (Nat.add (Nat.mul F' (nat_lit 4294967296)) We) = true) (h0 : Nat.ble (nat_lit 1)
        We = true) (h2 : Nat.ble (Nat.succ F') (nat_lit
        47890485652059026989851844071561646101061480103280640) = true)
    (h4 : Nat.ble We (nat_lit 131071) = true) (h3 : Nat.beq (Nat.add s We) s' = true) : Ch T F' s'
        := by
  have e1 : R = F' * 4294967296 + We := Nat.eq_of_beq_eq_true h1
  have e0 : 1 ≤ We := Nat.le_of_ble_eq_true h0
  have e2 : F' + 1 ≤ 47890485652059026989851844071561646101061480103280640 := Nat.le_of_ble_eq_true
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

/-- Splits a packed word into its digits and its higher-order remainder. -/
theorem dig_sum (n x : Nat) : ∃ q, x = (∑ k ∈ range n, x / 2 ^ (5248 * k) % 2 ^ 5248 * 2 ^ (5248 *
  k))
    + q * 2 ^ (5248 * n) := by
  refine ⟨x / 2 ^ (5248 * n), ?_⟩
  have h : ∑ k ∈ range n, x / 2 ^ (5248 * k) % 2 ^ 5248 * 2 ^ (5248 * k) = x % 2 ^ (5248 * n) := by
    induction n with
    | zero => rw [sum_range_zero, Nat.mul_zero, pow_zero, Nat.mod_one]
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.mul_succ, pow_add, Nat.mod_mul, Nat.mul_comm (x / _ % _)]
  rw [h]
  exact (Nat.mod_add_div' x _).symm

/-- Recombines the signed digits modulo the packed coefficient radix. -/
theorem zd_sum (v : Nat) :
    (2 ^ 125952 : Int) ∣ ((v / 2 ^ 64 : Nat) : Int) - ∑ k ∈ range 24, zd v k * 2 ^ (5248 * k) := by
  obtain ⟨q, hq⟩ := dig_sum 24 (v / 2 ^ 64 + BI)
  refine ⟨q, ?_⟩
  have h1 : ∑ k ∈ range 24, zd v k * 2 ^ (5248 * k) = ((∑ k ∈ range 24, (v / 2 ^ 64 + BI) / 2 ^
    (5248
      * k) % 2 ^ 5248 * 2 ^ (5248 * k) : Nat) : Int) - (BI : Nat) := by
    unfold zd
    generalize (v / 2 ^ 64 + BI) = x
    rw [BI, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact sub_mul _ _ _
  rw [h1]
  have h2 : ((v / 2 ^ 64 + BI : Nat) : Int) = ((∑ k ∈ range 24, (v / 2 ^ 64 + BI) / 2 ^ (5248 * k) %
      2 ^ 5248 * 2 ^ (5248 * k) : Nat) : Int) + q * 2 ^ 125952 := by
    conv_lhs => rw [hq]
    rw [Nat.cast_add, Nat.cast_mul q, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_add] at h2
  generalize (2 : Int) ^ 125952 = m at h2 ⊢
  linear_combination h2

/-- Asserts that every chunk at the specified depth satisfies the chunk bounds. -/
def AG : Nat → Tr → Prop
  | 0, t => GoodD (leaf t)
  | j+1, t => AG j t.left ∧ AG j t.right

/-- below `t`, `j` levels, all chunks are checked and the sum of all coefficients is `w` -/
def Tw (j : Nat) (t : Tr) (w : Nat) : Prop := AG j t ∧ tw j t = w

/-- The empty row's tagged multiplier satisfies the coefficient bounds. -/
theorem z1 : ZV 1 :=
  ⟨⟨by decide +kernel, one_le_pow₀ one_le_two⟩, by unfold zd BI; decide +kernel⟩

/-- The empty chunk satisfies the row and multiplier bounds. -/
theorem good0 : GoodD d0 := by
  refine ⟨by simp [d0], fun r hr => ?_⟩
  have : d0.v.sel r = 1 := by interval_cases r <;> rfl
  rw [this]; exact z1

/-- An empty subtree is checked with weight zero. -/
theorem tw_nil (j : Nat) : Tw j .nil (nat_lit 0) := by
  induction j with
  | zero => exact ⟨good0, by simp [tw, leaf, lw, d0]⟩
  | succ j ih => exact ⟨⟨ih.1, ih.1⟩, by show tw j .nil + tw j .nil = 0; rw [ih.2]⟩

/-- The checks on a subtree imply the corresponding checks at a descendant. -/
theorem AG_node (k : Nat) : ∀ j T, AG (j + k) T → ∀ p, AG j (node T k p) := by
  induction k with
  | zero => intro j T h p; exact h
  | succ k ih =>
    intro j T h p
    have := ih (j+1) T (by rwa [show j + (k + 1) = (j + 1) + k by ring] at h) (p / 2)
    simp only [node]; split_ifs
    · exact this.1
    · exact this.2

/-- A checked tree gives coefficient bounds at each chunk. -/
theorem Tw.good {T : Tr} {w : Nat} (h : Tw lev T w) (c : Nat) : GoodD (dat T c) := AG_node 13 0 T
    h.1 c

/-- The chunk weights add up to the checked tree weight. -/
theorem Tw.sum {T : Tr} {w : Nat} (h : Tw lev T w) : ∑ c ∈ range NC, lw (dat T c) = w := by
  rw [← h.2, NC_eq]; exact (tw_sum 13 0 T).symm

/-- The sum over table terms agrees with the checked tree weight. -/
theorem sum_all (T : Tr) (w : Nat) (h : Tw lev T w) : ∑ p ∈ allPl T, p.co T = w := by
  rw [← h.sum, allPl, Finset.sum_map]
  simp only [PlS, Finset.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [lw]
  refine sum_congr rfl fun g _ => ?_
  rw [← stOf, Nat.mul_comm 32, sum_mul (stOf T c) 32]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t ht => ?_
  show Pl.co T ⟨c, g, r, t⟩ = _
  rw [Pl.co, x_eq T ⟨c, g, r, t⟩ (Finset.mem_range.1 ht), Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by
      norm_num))]

/-- **completeness**: a list of terms whose coefficients have the total weight as sum contains every
term with a coefficient different from 0 -/
theorem all_used {T : Tr} {F s : Nat} (h : Ch T F s) (hw : Tw lev T s) (L : Nat) :
    (2 ^ 125952 : Int) ∣ ∑ p ∈ (allPl T).filter (fun p => p.lab T = L),
        (QED.FourLoop.GroupV.Relations.Next.Pl.val T p)
        ∧ ∑ p ∈
      (allPl
        T).filter (fun p => p.lab T = L), p.co T < 2 ^ 17 := by
  classical
  obtain ⟨_, A, h1, h2, h3, h4⟩ := h
  have hval : ∀ p : Pl, p.co T = 0 →
      (QED.FourLoop.GroupV.Relations.Next.Pl.val T p) = 0 := fun p hp => by
    unfold QED.FourLoop.GroupV.Relations.Next.Pl.val
    rw [hp, Nat.cast_zero, zero_mul, mul_zero]
  let B := A.toFinset.filter fun p => p.co T ≠ 0
  have hBs : B ⊆ allPl T := fun p hp => by
    have hp := Finset.mem_filter.1 hp
    have hA := (h2 p (List.mem_toFinset.1 hp.1)).1
    have : p.g < (dat T p.c).s.length ∧ p.t < stOf T p.c := by by_contra hc; exact hp.2 (co_zero hc)
    exact mem_allPl.2 ⟨by rw [NC_eq]; exact hA.1, this.1, hA.2, this.2⟩
  have hAs : ∑ p ∈ A.toFinset, p.co T = s := by rw [List.sum_toFinset _ h1]; exact h3
  have hB : ∑ p ∈ B, p.co T = s := by
    rw [← hAs]; exact Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => by
      by_contra hc; exact hn (Finset.mem_filter.2 ⟨hp, hc⟩)
  have hz : ∀ p ∈ allPl T, p ∉ B → p.co T = 0 := by
    have h5 := Finset.sum_sdiff hBs (f := fun p => p.co T)
    rw [hB, sum_all T s hw] at h5
    have h6 : ∑ p ∈ allPl T \ B, p.co T = 0 := by omega
    intro p hp hn
    exact Finset.sum_eq_zero_iff.1 h6 p (Finset.mem_sdiff.2 ⟨hp, hn⟩)
  have key : ∀ {M : Type} [AddCommMonoid M] (f : Pl → M), (∀ p, p.co T = 0 → f p = 0) →
      ∑ p ∈ (allPl T).filter (fun p => p.lab T = L), f p = ((A.filter fun p => p.lab T == L).map
          f).sum := by
    intro M _ f hf
    rw [← List.sum_toFinset _ (h1.filter _)]
    have e1 : ∑ p ∈ B.filter (fun p => p.lab T = L), f p = ∑ p ∈ (allPl T).filter (fun p => p.lab T
        = L), f p :=
      Finset.sum_subset (Finset.filter_subset_filter _ hBs) fun p hp hn => by
        have hp := Finset.mem_filter.1 hp
        exact hf p (hz p hp.1 fun hb => hn (Finset.mem_filter.2 ⟨hb, hp.2⟩))
    have e2 : ∑ p ∈ B.filter (fun p => p.lab T = L), f p = ∑ p ∈ (A.filter fun p => p.lab T ==
        L).toFinset, f p := by
      refine Finset.sum_subset (fun p hp => ?_) fun p hp hn => ?_
      · have hp := Finset.mem_filter.1 hp
        have hA := List.mem_toFinset.1 (Finset.mem_filter.1 hp.1).1
        exact List.mem_toFinset.2 (List.mem_filter.2 ⟨hA, by simpa using hp.2⟩)
      · have hp := List.mem_filter.1 (List.mem_toFinset.1 hp)
        by_cases h0 : p.co T = 0
        · exact hf p h0
        · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨List.mem_toFinset.2 hp.1, h0⟩, by
            simpa using hp.2⟩) hn
    rw [← e1, e2]
  rw [key _ hval, key (fun p => p.co T) fun _ h => h]
  exact h4 L

/-- the coefficient of order `k` in `d-4` of a multiplier (`e = false`) or of `-(d-4)` times the
multiplier (`e = true`) -/
def zE (e : Bool) (v k : Nat) : Int := bif e then (if k = 0 then 0 else - zd v (k - 1)) else zd v k

/-- the coefficient of order `k` of the multiplier which belongs to the term `p` -/
def Pl.z (T : Tr) (p : Pl) (k : Nat) : Int := zE (segE T p.c p.g) ((dat T p.c).v.sel p.r) k

/-- An unshifted segment uses the original coefficient. -/
theorem zE_f (v k : Nat) : zE false v k = zd v k := by unfold zE; rw [Bool.cond_false]

/-- The lowest coefficient in a shifted segment is zero. -/
theorem zE_0 (v : Nat) : zE true v 0 = 0 := by unfold zE; rw [Bool.cond_true, ite_eq_left rfl]

/-- A shifted segment negates the coefficient of the preceding order. -/
theorem zE_s (v k : Nat) : zE true v (k+1) = - zd v k := by
  unfold zE
  rw [Bool.cond_true, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]

/-- Bounds the coefficients with or without the extra segment factor. -/
theorem zE_le (e : Bool) (v : Nat) (h1 : ∀ k, k < 24 → |zd v k| ≤ 2 ^ 5230) (k : Nat) (hk : k < 24)
  :
    |zE e v k| ≤ 2 ^ 5230 := by
  cases e
  · rw [zE_f]; exact h1 k hk
  · cases k with
    | zero => rw [zE_0, abs_zero]; positivity
    | succ k => rw [zE_s, abs_neg]; exact h1 k (by omega)

/-- Bounds a table term's multiplier coefficient in a checked chunk. -/
theorem z_le {T : Tr} {p : Pl} (h : GoodD (dat T p.c)) (hr : p.r < 32) (k : Nat) (hk : k < 24) :
    |(QED.FourLoop.GroupV.Relations.Next.Pl.z T p k)| ≤ 2 ^ 5230 :=
  zE_le _ _ (h.2 p.r hr).2 k hk

/-- The shifted or unshifted coefficient word agrees with its signed digits. -/
theorem zE_sum (v : Nat) (h0 : TaggedVal v) (e : Bool) :
    (2 ^ 125952 : Int) ∣ (((bif e then neg4 v else v) /
    2 ^ 64 : Nat) : Int) - ∑ k ∈ range 24, zE e v k * 2 ^ (5248 * k) := by
  have hs := zd_sum v
  cases e
  · rw [Bool.cond_false, sum_congr rfl fun k _ => by rw [zE_f]]; exact hs
  · rw [Bool.cond_true]
    obtain ⟨e1, e2⟩ := neg4_eq h0
    have e3 : neg4 v / 2 ^ 64 = 2 ^ 5248 * (2 ^ 125953 - v / 2 ^ 64) := by
      rw [e1, show (2 : Nat) ^ 5312 = 2 ^ 64 * 2 ^ 5248 by rw [← pow_add], Nat.mul_assoc]
      rw [Nat.mul_add_div (Nat.two_pow_pos 64), Nat.div_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.add_zero]
    clear e1
    rw [e3, sum_range_succ', zE_0, zero_mul, add_zero, Nat.cast_mul, Nat.cast_sub e2, Nat.cast_pow,
        Nat.cast_pow, Nat.cast_ofNat]
    clear e3 e2
    rw [sum_range_succ] at hs
    obtain ⟨q, hq⟩ := hs
    have e4 : ∑ k ∈ range 23, zE true v (k + 1) * (2 : Int) ^ (5248 * (k + 1)) = - 2 ^ 5248 * ∑ k ∈
        range 23, zd v k * 2 ^ (5248 * k) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
      rw [zE_s, Nat.mul_succ, pow_add]
      generalize (2 : Int) ^ 5248 = b
      ring
    rw [e4]
    generalize ((v / 2 ^ 64 : Nat) : Int) = w at *
    generalize ∑ k ∈ range 23, zd v k * 2 ^ (5248 * k) = S at *
    generalize zd v 23 = z at *
    refine ⟨2 ^ 5249 - 2 ^ 5248 * q - z, ?_⟩
    have e5 : (2 : Int) ^ 5248 * 2 ^ 125953 = 2 ^ 125952 * 2 ^ 5249 := by rw [← pow_add, ← pow_add]
    have e6 : (2 : Int) ^ 5248 * 2 ^ (5248 * 23) = 2 ^ 125952 := by rw [← pow_add]
    generalize (2 : Int) ^ 5248 = A at *
    generalize (2 : Int) ^ 125953 = B at *
    generalize (2 : Int) ^ 125952 = C at *
    generalize (2 : Int) ^ 5249 = D at *
    generalize (2 : Int) ^ (5248 * 23) = E at *
    linear_combination e5 - A * hq - z * e6

/-- The multiplier at a table place agrees with its signed digits. -/
theorem z_sum {T : Tr} {p : Pl} (h : GoodD (dat T p.c)) (hr : p.r < 32) :
    (2 ^ 125952 : Int) ∣ ((vOf T p.c p.g p.r / 2 ^ 64 : Nat) : Int) -
        ∑ k ∈ range 24, (QED.FourLoop.GroupV.Relations.Next.Pl.z T p k)
      * 2 ^
        (5248 * k) :=
  zE_sum _ (h.2 p.r hr).1 _

/-- A vanishing packed sum with sufficiently small digits has zero digits. -/
theorem digits_zero (n : Nat) (S : Nat → Int) (h : ∀ k, k < n → |S k| < 2 ^ 5247) (hd : (2 ^ (5248 *
    n) : Int) ∣ ∑ k ∈ range n, S k * 2 ^ (5248 * k)) : ∀ k, k < n → S k = 0 := by
  induction n generalizing S with
  | zero => intro k hk; omega
  | succ n ih =>
    have hsplit (k : ℕ) :
        S (k+1) * (2 : Int) ^ (5248 * (k + 1)) = 2 ^ 5248 * (S (k+1) * 2 ^ (5248 * k)) := by
      rw [Nat.mul_succ, pow_add]
      generalize (2 : Int) ^ 5248 = b
      ring
    rw [sum_range_succ', sum_congr rfl (fun k _ => hsplit k),
      ← mul_sum, Nat.mul_zero, pow_zero, mul_one, show 5248 * (n + 1) = 5248 + 5248 * n by ring,
      pow_add] at hd
    have h0 : S 0 = 0 := by
      have h1 : (2 ^ 5248 : Int) ∣ S 0 := (dvd_add_right (Dvd.intro _ rfl)).1 ((Dvd.intro _
          rfl).trans hd)
      refine Int.eq_zero_of_abs_lt_dvd h1 (lt_trans (h 0 (by omega)) (pow_lt_pow_right₀ (by
          norm_num) (by norm_num)))
    rw [h0, add_zero] at hd
    have h2 := ih (fun k => S (k+1)) (fun k hk => h (k+1) (by omega)) ((mul_dvd_mul_iff_left (by
        positivity)).1 hd)
    intro k hk
    cases k with
    | zero => exact h0
    | succ k => exact h2 k (by omega)

/-- **The certificate is right.** `T` is the table, `Ch` the chain of the checked groups of labels,
`Tw` the total weight of the table: if both end with the same number `s`, then for every label `L`
and every order `k < 24` the sum over ALL terms of the table with the label `L` of coefficient times
multiplier is zero, as an integer. -/
theorem final {T : Tr} {F s : Nat} (h : Ch T F s) (hw : Tw lev T s) (L k : Nat) (hk : k < 24) :
    ∑ p ∈ (allPl T).filter (fun p => p.lab T = L), p.sc T *
        (QED.FourLoop.GroupV.Relations.Next.Pl.z T p k) = 0 := by
  obtain ⟨h1, h2⟩ := all_used h hw L
  generalize hP : (allPl T).filter (fun p => p.lab T = L) = P at *
  have hg : ∀ p ∈ P, GoodD (dat T p.c) ∧ p.r < 32 := fun p hp => by
    rw [← hP] at hp
    exact ⟨hw.good _, (mem_allPl.1 (Finset.mem_filter.1 hp).1).2.2.1⟩
  refine digits_zero 24 (fun k => ∑ p ∈ P, p.sc T * (QED.FourLoop.GroupV.Relations.Next.Pl.z T p k))
      (fun k hk => ?_) ?_ k hk
  · refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    have h3 : ∑ p ∈ P, |p.sc T * (QED.FourLoop.GroupV.Relations.Next.Pl.z T p k)| ≤
        ∑ p ∈ P, (p.co T : Int) * 2 ^ 5230 := by
      refine sum_le_sum fun p hp => ?_
      rw [abs_mul]
      refine mul_le_mul ?_ (z_le (hg p hp).1 (hg p hp).2 k hk) (abs_nonneg _) (Int.natCast_nonneg _)
      unfold Pl.sc; split_ifs <;> simp
    refine lt_of_le_of_lt h3 ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    have h4 : ((∑ p ∈ P, p.co T : Nat) : Int) < 2 ^ 17 := by exact_mod_cast h2
    calc _ < (2 : Int) ^ 17 * 2 ^ 5230 := mul_lt_mul_of_pos_right h4 (by positivity)
      _ = 2 ^ 5247 := by rw [← pow_add]
  · show (2 ^ 125952 : Int) ∣ _
    have h5 : (2 ^ 125952 : Int) ∣ ∑ p ∈ P,
        ((QED.FourLoop.GroupV.Relations.Next.Pl.val T p) - p.sc T *
        ∑ k ∈ range 24, (QED.FourLoop.GroupV.Relations.Next.Pl.z T p
      k) * 2 ^ (5248 *
        k)) := by
      refine Finset.dvd_sum fun p hp => ?_
      have : (QED.FourLoop.GroupV.Relations.Next.Pl.val T p)
          - p.sc T * ∑ k ∈ range 24, (QED.FourLoop.GroupV.Relations.Next.Pl.z T p k)
            * 2 ^ (5248 * k)
          = p.sc T *
        (((vOf T p.c p.g
          p.r / 2 ^ 64 : Nat) : Int)
              - ∑ k ∈ range 24, (QED.FourLoop.GroupV.Relations.Next.Pl.z T p k)
                * 2 ^ (5248 * k)) := by
        unfold Pl.val Pl.sc; ring
      rw [this]; exact Dvd.dvd.mul_left (z_sum (hg p hp).1 (hg p hp).2) _
    rw [sum_sub_distrib] at h5
    have h6 := (dvd_sub_right h1).1 h5
    have e : ∑ k ∈ range 24, (∑ p ∈ P, p.sc T * (QED.FourLoop.GroupV.Relations.Next.Pl.z T p k))
        * 2 ^ (5248 * k) = ∑ p ∈ P, p.sc T
      * ∑ k ∈
        range 24, (QED.FourLoop.GroupV.Relations.Next.Pl.z T p k) * 2 ^ (5248 * k) := by
      simp only [mul_sum, Finset.sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
    rw [e]; exact h6

/-- for every label and every order the sum of coefficient times multiplier over all terms of the
table is zero -/
def Right (T : Tr) : Prop := ∀ L k : Nat, k < 24 → ∑ p ∈ (allPl T).filter (fun p => p.lab T = L),
    p.sc T * (QED.FourLoop.GroupV.Relations.Next.Pl.z T p k) = 0

/-- Certifies coefficient cancellation from the complete sequence of label checks. -/
theorem right {T : Tr} {F s : Nat} (h : Ch T F s) (hw : Tw lev T s) : Right T := fun L k hk => final
    h hw L k hk

end

end QED.FourLoop.GroupV.Relations.Next
