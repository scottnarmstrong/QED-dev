/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.MeanTie
import QED.DimReg.GaussCert.MoveRows
import QED.DimReg.GaussCert.LineLanes

/-!
# The changes of the momenta in the form of the test
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.DimReg QED.DimReg.GaussCert QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (dgt dgt_lt dgt_zero dgt_succ dgt_add_mul dgt_add_ones)
open QED.DimReg.TwoLoopSESector (Irr)

/-- The replay's finite sum packs the selected digits. -/
private theorem tm_sumD_packD (p : ℕ → Bool) (f : ℕ → ℕ) :
    digitSum p f = packD 14 (fun a => bif p a then f a else 0) := by
  rw [digitSum, sum_map_range, packD_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases p a <;> simp

/-- Searching the line pairs is equivalent to searching their projected indices. -/
private theorem tm_any_contains (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (a : ℕ) :
    (l.any fun u => Nat.beq (f u) a) = (l.map f).contains a := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Nat.beq_eq, List.contains_iff_mem, List.mem_map]

/-- The line mask has a full digit at each source line. -/
private theorem tm_la_eq (m : Chg) (w : ℕ) :
    (changeOf m w).la = packD 14 (fun a => if a ∈ m.ls.map Prod.fst then 15 else 0) := by
  simp only [changeOf]
  rw [tm_sumD_packD]
  simp only [tm_any_contains, Bool.cond_eq_ite, List.contains_iff_mem]

/-- The fixed part of the label packs the numerator digits under the source host. -/
private theorem tm_v_eq (m : Chg) (w : ℕ) :
    (changeOf m w).v =
      m.k * 16 ^ 14 + packD 14 (fun a => if a ∈ m.ls.map Prod.fst then 0 else 6 - dgt w a) := by
  change m.k * 16 ^ 14 + digitSum _ _ = _
  rw [tm_sumD_packD]
  simp only [tm_any_contains, Bool.cond_not]
  simp only [Bool.cond_eq_ite, List.contains_iff_mem]

/-- A mask of four ones extracts the low hexadecimal digit. -/
private theorem tm_and_fifteen (x : ℕ) : x &&& 15 = x % 16 :=
  Nat.and_two_pow_sub_one_eq_mod x 4

/-- The line mask preserves the source digits at the listed positions. -/
private theorem tm_masked_digit {m : Chg} {w x a : ℕ} (ha : a < 14) :
    dgt (x &&& (changeOf m w).la) a = if a ∈ m.ls.map Prod.fst then dgt x a else 0 := by
  rw [dgt_land, tm_la_eq, dgt_packD 14 _ (fun b _ => by split <;> decide) a ha]
  by_cases h : a ∈ m.ls.map Prod.fst
  · rw [ite_eq_left h, ite_eq_left h, tm_and_fifteen, Nat.mod_eq_of_lt (dgt_lt x a)]
  · rw [ite_eq_right h, ite_eq_right h, Nat.and_zero]

/-- An accepted label has the specified host and digits at the unlisted positions. -/
private theorem tm_hit_fixed {m : Chg} {w x : ℕ} (hh : (changeOf m w).Hit x) :
    x / 16 ^ 14 = m.k ∧
      ∀ a < 14, a ∉ m.ls.map Prod.fst → dgt x a = 6 - dgt w a := by
  have hvlt (a : ℕ) :
      (if a ∈ m.ls.map Prod.fst then 0 else 6 - dgt w a) < 16 := by
    split <;> omega
  have hv (a : ℕ) (ha : a < 14) :
      dgt (changeOf m w).v a = if a ∈ m.ls.map Prod.fst then 0 else 6 - dgt w a := by
    rw [tm_v_eq, dgt_add_mul _ 14 _ a ha, dgt_packD 14 _ (fun b _ => hvlt b) a ha]
  have hsum (a : ℕ) (ha : a < 14) :
      dgt (changeOf m w).v a + dgt (x &&& (changeOf m w).la) a < 16 := by
    rw [hv a ha, tm_masked_digit ha]
    have hd := dgt_lt x a
    split_ifs <;> omega
  have hvdiv : (changeOf m w).v / 16 ^ 14 = m.k := by
    rw [tm_v_eq, Nat.add_comm (m.k * 16 ^ 14),
      Nat.add_mul_div_right _ _ (by decide : 0 < (16 : ℕ) ^ 14),
      Nat.div_eq_of_lt (packD_lt 14 _ (fun b _ => hvlt b)), zero_add]
  have hmasklt : x &&& (changeOf m w).la < 16 ^ 14 := by
    refine Nat.and_le_right.trans_lt ?_
    rw [tm_la_eq]
    exact packD_lt 14 _ (fun b _ => by split <;> decide)
  have hfixed : (changeOf m w).v + (x &&& (changeOf m w).la) = x := hh.1
  refine ⟨?_, ?_⟩
  · rw [← hfixed, div_add_pow 14 hsum, hvdiv, Nat.div_eq_of_lt hmasklt, add_zero]
  · intro a ha hl
    rw [← hfixed, dgt_add_eq (fun j hj => hsum j (hj.trans_lt ha)), hv a ha, tm_masked_digit ha,
      ite_eq_right hl, ite_eq_right hl, add_zero]

/-- A sum over distinct in-range positions puts one digit at each listed position. -/
private theorem tm_line_mask {l : List ℕ} (hd : l.Nodup) (hl : ∀ a ∈ l, a < 14) :
    (l.map fun a => 8 * 16 ^ a).sum = packD 14 (fun a => if a ∈ l then 8 else 0) := by
  classical
  rw [packD_eq, ← List.sum_toFinset _ hd]
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun a => ?_) fun _ _ => rfl
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨hl a h, h⟩, And.right⟩

/-- The high-bit test after adding one forces every listed digit to be at least seven. -/
private theorem tm_hit_lines {m : Chg} {w x : ℕ} (hd : (m.ls.map Prod.fst).Nodup)
    (hb : ∀ a ∈ m.ls.map Prod.fst, a < 14) (hg : DigitsLe x) (hh : (changeOf m w).Hit x) :
    ∀ a < 14, a ∈ m.ls.map Prod.fst → 7 ≤ dgt x a := by
  have hli : (changeOf m w).li = packD 14 (fun a => if a ∈ m.ls.map Prod.fst then 8 else 0) := by
    simpa only [changeOf, List.map_map, Function.comp_def] using tm_line_mask hd hb
  intro a ha hl
  have hdigit : dgt (changeOf m w).li a = 8 := by
    rw [hli, dgt_packD 14 _ (fun b _ => by split <;> decide) a ha, ite_eq_left hl]
  have hmask := congrArg (fun n => dgt n a) hh.2
  change dgt ((x + QED.Algebra.CompactCert.onesN 14) &&& (changeOf m w).li) a =
    dgt (changeOf m w).li a at hmask
  rw [dgt_land, hdigit, dgt_add_ones 14 x hg a ha] at hmask
  have hle : (dgt x a + 1) &&& 8 ≤ dgt x a + 1 := Nat.and_le_left
  omega

/-- One replay move extracts a source digit and shifts it to its target position. -/
private theorem tm_shift_digit (x a b : ℕ) :
    Nat.shiftLeft (Nat.shiftRight (Nat.land x (15 * 16 ^ a)) (4 * a)) (4 * b) =
      dgt x a * 16 ^ b := by
  change ((x &&& (15 * 16 ^ a)) >>> (4 * a)) <<< (4 * b) = (x / 16 ^ a % 16) * 16 ^ b
  have hp (i : ℕ) : (2 : ℕ) ^ (4 * i) = 16 ^ i := by rw [pow_mul]; rfl
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.and_div_two_pow, hp, hp,
    Nat.mul_div_cancel 15 (by positivity), tm_and_fifteen]

/-- The replay base is its fixed part plus the relocated line digits. -/
private theorem tm_bas_fold (c x : ℕ) (l : List (ℕ × ℕ)) :
    moveBase c x (l.foldr (fun u p => .c (15 * 16 ^ u.1) (4 * u.1) (4 * u.2) p) .z) =
      c + (l.map fun u => dgt x u.1 * 16 ^ u.2).sum := by
  induction l with
  | nil => simp [moveBase]
  | cons u l ih =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons]
    change Nat.shiftLeft (Nat.shiftRight (Nat.land x (15 * 16 ^ u.1)) (4 * u.1)) (4 * u.2) +
      moveBase c x (l.foldr (fun v p => .c (15 * 16 ^ v.1) (4 * v.1) (4 * v.2) p) .z) = _
    rw [tm_shift_digit, ih]
    ac_rfl

/-- The replay and analytic constructions give the same base label. -/
private theorem tm_bas_eq {m : Chg} (hd : (m.ls.map Prod.snd).Nodup)
    (hb : ∀ u ∈ m.ls, u.2 < 14) (w x : ℕ) :
    moveBase (changeOf m w).c0 x (changeOf m w).pm = m.base 14 x := by
  simp only [changeOf]
  rw [tm_bas_fold, tm_sumD_packD, Chg.base, base_digs m x hd hb]
  simp only [tm_any_contains, Bool.cond_not, Nat.add_assoc]

/-- The base fills unlisted positions with six and copies the accepted line digits. -/
private theorem tm_base_bounds {m : Chg} {x : ℕ}
    (hb : ∀ a ∈ m.ls.map Prod.fst, a < 14) (hg : DigitsLe x)
    (hl : ∀ a < 14, a ∈ m.ls.map Prod.fst → 7 ≤ dgt x a) (b : ℕ) :
    6 ≤ m.dig x b ∧ m.dig x b ≤ 14 := by
  rw [Chg.dig]
  cases he : m.ls.find? (fun u => decide (u.2 = b)) with
  | none =>
    change 6 ≤ 6 ∧ 6 ≤ 14
    decide
  | some u =>
    have hm := List.mem_map_of_mem (f := Prod.fst) (List.mem_of_find?_eq_some he)
    exact ⟨(by decide : 6 ≤ 7).trans (hl u.1 (hb _ hm) hm), hg u.1 (hb _ hm)⟩

/-- The inferred numerator powers agree with the replay powers at every used digit. -/
private theorem tm_num_digit {m : Chg} {w x : ℕ}
    (hw : ∀ a < 14, a ∈ m.ls.map Prod.fst → dgt w a = 0) (hr : digSum 14 w ≤ 6)
    (hx : ∀ a < 14, a ∉ m.ls.map Prod.fst → dgt x a = 6 - dgt w a) :
    ∀ a < 14, dgt (m.num 14 x) a = dgt w a := by
  intro a ha
  rw [Chg.num, dgt_packD 14 _ (fun b _ => by split <;> omega) a ha]
  by_cases h : a ∈ m.ls.map Prod.fst
  · rw [ite_eq_left h, hw a ha h]
  · rw [ite_eq_right h, hx a ha h]
    have hd := (dgt_le_digSum 14 w a ha).trans hr
    omega

/-- An expansion reads one digit for each form. -/
private theorem tm_expn_congr {fs : List (List (ℕ × ℤ))} {u v : ℕ}
    (h : ∀ a < fs.length, dgt u a = dgt v a) : expn fs u = expn fs v := by
  induction fs generalizing u v with
  | nil => rfl
  | cons f fs ih =>
    have h0 := h 0 (by simp)
    rw [dgt_zero, dgt_zero] at h0
    have ht := ih (u := u / 16) (v := v / 16) fun a ha => by
      simpa only [dgt_succ] using h (a + 1) (Nat.succ_lt_succ ha)
    rw [expn, expn, h0, ht]

/-- Listing the replay's terms exposes the encoding of each expansion term. -/
private theorem tm_list (m : Chg) (w : ℕ) :
    (changeOf m w).l.list = (expn m.fs w).map (fun u =>
      (decide (u.2 < 0), u.2.natAbs, 40 * (u.1 % 16), u.1 / 16)) := by
  simp only [changeOf]
  induction expn m.fs w with
  | nil => rfl
  | cons u l ih => simp only [List.foldr_cons, MoveTerms.list, List.map_cons, ih]

/-- The sign and absolute value of the stored coefficient recover its integer value. -/
private theorem tm_signed_abs (n : ℤ) :
    (if decide (n < 0) then (-1 : ℂ) else 1) * (n.natAbs : ℂ) = (n : ℂ) := by
  by_cases hn : n < 0
  · have he : (n.natAbs : ℂ) = -(n : ℂ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (fun a : ℤ => (a : ℂ)) (Int.ofNat_natAbs_of_nonpos hn.le)
    simp [hn, he]
  · have he : (n.natAbs : ℂ) = (n : ℂ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun a : ℤ => (a : ℂ)) (Int.ofNat_natAbs_of_nonneg (le_of_not_gt hn))
    simp [hn, he]

/-- The replay sum evaluates the expansion with the decoded powers and distances. -/
private theorem tm_val_eq (F : ℕ → ℂ) (z : ℂ) (m : Chg) (w y : ℕ) :
    (changeOf m w).l.val F z y =
      ((expn m.fs w).map fun u => (u.2 : ℂ) * z ^ (u.1 % 16) * F (y - u.1 / 16)).sum := by
  rw [MoveTerms.val, tm_list, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  simp only [Function.comp_apply, Nat.mul_div_cancel_left _ (by decide : 0 < 40), tm_signed_abs]

/-- The expansion lowers each base digit by at most six, so it preserves good labels. -/
private theorem tm_good_of_keys {m : Chg} {w x : ℕ} (hr : digSum 14 w ≤ 6)
    (hkeys : KeysLe 14 (digSum 14 w) (expn m.fs w))
    (hdig : ∀ b, 6 ≤ m.dig x b ∧ m.dig x b ≤ 14) :
    ∀ u ∈ (changeOf m w).l.list, DigitsLe (m.base 14 x - u.2.2.2) := by
  intro u hu
  rw [tm_list] at hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hdist, hlt⟩ := hkeys v hv
  have hlt' : v.1 / 16 < 16 ^ 14 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by
    simpa only [pow_succ] using hlt)
  obtain ⟨_, _, hsub⟩ := label_sub 14 (m.base 14 x) (v.1 / 16) hlt' fun a ha => by
    have hda := hdist (a + 1) (by omega)
    rw [dgt_succ] at hda
    rw [m.dgt_base 14 x ha]
    exact hda.trans (hr.trans (hdig a).1)
  intro a ha
  change dgt (m.base 14 x - v.1 / 16) a ≤ 14
  rw [hsub a ha, m.dgt_base 14 x ha]
  exact (Nat.sub_le _ _).trans (hdig a).2

/-- The packed analytic identity applies to the numerator powers inferred from the label. -/
private theorem tm_move_val {k k' : Fin 17} {m : Chg} {w x : ℕ} {d z : ℝ}
    (hk : m.k = k) (hk' : m.k' = k') (hm : prob.ChgOk m)
    (hK : (prob.sec m.k).K = 14) (hd : Irr d) (h0 : 0 < d) (hz0 : 0 ≤ z) (hz : z < 1)
    (hw : ∀ a < 14, a ∈ m.ls.map Prod.fst → dgt w a = 0) (hr : digSum 14 w ≤ 6)
    (hx : x / 16 ^ 14 = m.k) (hoff : ∀ a < 14, a ∉ m.ls.map Prod.fst → dgt x a = 6 - dgt w a)
    (hline : ∀ a < 14, a ∈ m.ls.map Prod.fst → 7 ≤ dgt x a)
    (hbase : moveBase (changeOf m w).c0 x (changeOf m w).pm = m.base 14 x) :
    ((changeOf m w).D : ℂ) * prob.packVal 14 d z x =
      (changeOf m w).l.val (prob.packVal 14 d z) z (moveBase (changeOf m w).c0 x (changeOf m
          w).pm) := by
  have hnum := tm_num_digit hw hr hoff
  have hsum : digSum 14 (m.num 14 x) = digSum 14 w := by
    rw [digSum_eq, digSum_eq]
    exact Finset.sum_congr rfl fun a _ => hnum a a.isLt
  have hlen : m.fs.length = 14 := by rw [Chg.fs, List.length_map, hm.len, hK]
  have hexp : expn m.fs (m.num 14 x) = expn m.fs w :=
    tm_expn_congr fun a ha => hnum a (ha.trans_eq hlen)
  have hl (a : ℕ) (ha : a < 14) (hla : a ∈ m.ls.map Prod.fst) :
      digSum 14 (m.num 14 x) ≤ dgt x a := by
    rw [hsum]
    exact hr.trans ((by decide : 6 ≤ 7).trans (hline a ha hla))
  have hn (a : ℕ) (ha : a < 14) (hna : a ∉ m.ls.map Prod.fst) : dgt x a ≤ 6 :=
    (hoff a ha hna).trans_le (Nat.sub_le _ _)
  have hv := GroupV.move_pack hd h0 hz0 hz hk hk' hm (hx.trans hk) hl hn (hsum.trans_le hr)
  rw [hsum, hexp] at hv
  rw [hbase, tm_val_eq]
  simpa only [changeOf, Nat.cast_pow] using hv

/-- Every accepted replay change agrees with the packed integral identity. -/
theorem momentumChangeSound : MomentumChangeSound := by
  intro k k' m w T hk hk' hm hT hok d z hd h0 hz0 hz
  subst T
  simp only [checkNumerators, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq] at hok
  obtain ⟨hw, hr, hpos, hle, hnorm, hbits⟩ := hok
  have hK : (prob.sec m.k).K = 14 := hk ▸ sec_K k
  have hK' : (prob.sec m.k').K = 14 := hk' ▸ sec_K k'
  have hb (u : ℕ × ℕ) (hu : u ∈ m.ls) : u.1 < 14 ∧ u.2 < 14 :=
    ⟨((hm.line u hu).1.trans_le (Nat.le_add_right _ _)).trans_eq hK,
      ((hm.line u hu).2.1.trans_le (Nat.le_add_right _ _)).trans_eq hK'⟩
  have hsrc (a : ℕ) (ha : a ∈ m.ls.map Prod.fst) : a < 14 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact (hb u hu).1
  have hw0 (a : ℕ) (ha : a < 14) (hla : a ∈ m.ls.map Prod.fst) : dgt w a = 0 := by
    have hs : (m.ls.any fun u => Nat.beq u.1 a) = true :=
      (tm_any_contains _ _ _).trans (List.contains_iff_mem.mpr hla)
    simpa [hs] using hw a ha
  have hkeys := (prob.expn_keys (t := 0) hm (fun a ha => hw0 a (hsrc a ha) ha)
    (by rw [hK]; omega)).2
  rw [hK, hK'] at hkeys
  have hbase := tm_bas_eq hm.snd (fun u hu => (hb u hu).2) w
  refine ⟨hpos, hle, hnorm, ?_, ?_, ?_⟩
  · intro u hu
    refine ⟨?_, hbits u hu⟩
    rw [tm_list] at hu
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    change (40 * (v.1 % 16)) % 40 = 0
    omega
  · intro x hg hh
    rw [hbase x]
    exact tm_good_of_keys hr hkeys (tm_base_bounds hsrc hg (tm_hit_lines hm.fst hsrc hg hh))
  · intro x hg hh
    obtain ⟨hx, hoff⟩ := tm_hit_fixed hh
    exact tm_move_val hk hk' hm hK hd h0 hz0 hz hw0 hr hx hoff
      (tm_hit_lines hm.fst hsrc hg hh) (hbase x)

end QED.FourLoop.GroupV.Path

end
