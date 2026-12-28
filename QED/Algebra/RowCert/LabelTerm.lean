/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelTable

/-!
# The terms of the tables

An entry of the table of terms is a constructor of `ByLabel.Term` with numerals. For each
constructor this file has the description and the two properties which `reduces_of_tables` needs:
`TermD.Runs`, the program does what the description says, and `TermD.Good`, the number of the term
stands for the product of coefficient and multiplier.

* `TermD.con` (`cp`, `cn`, `sp`, `sn`): a constant coefficient, with the label counted from the
  image of the seed or from the seed;
* `TermD.dig` (`dp`, `dn`): a multiple of a digit minus `6`;
* `TermD.dif` (`ga`): the difference of two linear forms in the digits;
* `TermD.wrd` (`gw`): a coefficient that depends on the variables, given by its word;
* `TermD.blk` (`bk`): a term of a block, with any polynomial as coefficient;
* `smul_tplF_block`: the template of a block.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (rec_eq)
open ByLabel (Digs Term dg)

/-! ### The descriptions -/

/-- A constant coefficient `a`, or `-a` if `neg`. -/
noncomputable def TermD.con (o : ℕ) (img : Bool) (sh : ℤ) (neg : Bool) (a : ℕ) : TermD where
  o := o
  img := img
  sh := sh
  wt _ := 1
  num _ y y' := a * if neg then y' else y
  pol _ := (((if neg then -a else a : ℤ)) : Pol2)

/-- The coefficient `x (n - 6)`, or `-x (n - 6)` if `neg`, with the digit `n` of the seed at the bit
`b`. -/
noncomputable def TermD.dig (o : ℕ) (sh : ℤ) (neg : Bool) (b x : ℕ) : TermD where
  o := o
  img := false
  sh := sh
  wt κ := (dg κ b - 6) + (6 - dg κ b)
  num κ y y' := if 6 ≤ dg κ b then x * (dg κ b - 6) * (if neg then y' else y) else
    x * (6 - dg κ b) * if neg then y else y'
  pol κ := (((if neg then -(x * ((dg κ b : ℤ) - 6)) else x * ((dg κ b : ℤ) - 6) : ℤ)) : Pol2)

/-- The coefficient `a + A - (b + B)`, with linear forms `A` and `B` in the digits of the seed. -/
noncomputable def TermD.dif (o : ℕ) (sh : ℤ) (A B : Digs) (a b : ℕ) : TermD where
  o := o
  img := false
  sh := sh
  wt _ := 1
  num κ y y' := (a + A.ev κ - (b + B.ev κ)) * y + (b + B.ev κ - (a + A.ev κ)) * y'
  pol κ := ((((a + A.ev κ : ℕ) : ℤ) - (b + B.ev κ : ℕ) : ℤ) : Pol2)

/-- The coefficient with the word `w + A - B`. The label is counted from the image of the seed. -/
noncomputable def TermD.wrd (c : Cfg) (o : ℕ) (sh : ℤ) (w : ℕ) (A B : Digs) : TermD where
  o := o
  img := true
  sh := sh
  wt _ := 1
  num κ y y' := c.mulc (w + A.ev κ - B.ev κ) y y'
  pol κ := wordPol (w + A.ev κ - B.ev κ)

/-- A term of a block with the polynomial `p`. -/
noncomputable def TermD.blk (P : Box) (o : ℕ) (sh : ℤ) (p : Poly) : TermD where
  o := o
  img := false
  sh := sh
  wt _ := 1 + (normP posI p + normP negI p) / 4096
  num _ y y' := mulp (P.cfg.value posI p) (normP posI p) y +
    mulp (P.cfg.value negI p) (normP negI p) y'
  pol _ := polP posI p - polP negI p

/-! ### The program agrees with the descriptions -/

section Runs

variable {c : Cfg} {o : ℕ} {sh : ℤ} {a b x d : ℕ}

theorem runs_cp (h : (TermD.con o true sh false a).d = d) :
    (TermD.con o true sh false a).Runs c (.cp d a) := by
  subst h; exact fun _ _ _ _ _ _ _ _ _ _ hr => hr

theorem runs_cn (h : (TermD.con o true sh true a).d = d) :
    (TermD.con o true sh true a).Runs c (.cn d a) := by
  subst h; exact fun _ _ _ _ _ _ _ _ _ _ hr => hr

theorem runs_sp (h : (TermD.con o false sh false a).d = d) :
    (TermD.con o false sh false a).Runs c (.sp d a) := by
  subst h; exact fun _ _ _ _ _ _ _ _ _ _ hr => hr

theorem runs_sn (h : (TermD.con o false sh true a).d = d) :
    (TermD.con o false sh true a).Runs c (.sn d a) := by
  subst h; exact fun _ _ _ _ _ _ _ _ _ _ hr => hr

theorem runs_dp (h : (TermD.dig o sh false b x).d = d) :
    (TermD.dig o sh false b x).Runs c (.dp d b x) := by
  intro κ K K' y y' L ih e m v hr
  have hr' : ByLabel.addDp d b x κ K K' y y' L ih e m v = true := hr
  rw [ByLabel.addDp, rec_eq] at hr'
  rw [h]
  simp only [TermD.dig]
  split_ifs at hr' with h1
  · have h2 : 6 ≤ dg κ b := Nat.le_of_ble_eq_true h1
    rw [ite_eq_left h2, show 6 - dg κ b = 0 by omega, add_zero]
    exact hr'
  · have h2 : ¬ 6 ≤ dg κ b := fun h3 => h1 (Nat.ble_eq_true_of_le h3)
    rw [ite_eq_right h2, show dg κ b - 6 = 0 by omega, zero_add]
    exact hr'

theorem runs_dn (h : (TermD.dig o sh true b x).d = d) :
    (TermD.dig o sh true b x).Runs c (.dn d b x) := by
  intro κ K K' y y' L ih e m v hr
  have hr' : ByLabel.addDn d b x κ K K' y y' L ih e m v = true := hr
  rw [ByLabel.addDn, rec_eq] at hr'
  rw [h]
  simp only [TermD.dig]
  split_ifs at hr' with h1
  · have h2 : 6 ≤ dg κ b := Nat.le_of_ble_eq_true h1
    rw [ite_eq_left h2, show 6 - dg κ b = 0 by omega, add_zero]
    exact hr'
  · have h2 : ¬ 6 ≤ dg κ b := fun h3 => h1 (Nat.ble_eq_true_of_le h3)
    rw [ite_eq_right h2, show dg κ b - 6 = 0 by omega, zero_add]
    exact hr'

theorem runs_ga {A B : Digs} (h : (TermD.dif o sh A B a b).d = d) :
    (TermD.dif o sh A B a b).Runs c (.ga d A B a b) := by
  subst h; exact fun _ _ _ _ _ _ _ _ _ _ hr => hr

theorem runs_gw {A B : Digs} {w : ℕ} (h : (TermD.wrd c o sh w A B).d = d) :
    (TermD.wrd c o sh w A B).Runs c (.gw d w A B) := by
  subst h; exact fun _ _ _ _ _ _ _ _ _ _ hr => hr

/-- The numbers `v`, `v'` have the values of the two parts of the polynomial above their lowest 64
bits, and `q`, `q'` are the sums of the coefficients. -/
theorem runs_bk {P : Box} {p : Poly} {q q' v v' : ℕ} (h : (TermD.blk P o sh p).d = d)
    (hv : v >>> 64 = P.cfg.value posI p) (hq : q = normP posI p)
    (hv' : v' >>> 64 = P.cfg.value negI p) (hq' : q' = normP negI p) :
    (TermD.blk P o sh p).Runs c (.bk d v q v' q') := by
  subst h hq hq'
  intro κ K K' y y' L ih e m s hr
  have hr' : ih (e ||| ((K + (TermD.blk P o sh p).d) ^^^ L))
      (m + (normP posI p + normP negI p) >>> 12 + 1)
      (s + (mulp (v >>> 64) (normP posI p) y + mulp (v' >>> 64) (normP negI p) y')) = true := hr
  rw [hv, hv', Nat.shiftRight_eq_div_pow, add_assoc, add_comm (_ / _) 1] at hr'
  exact hr'

end Runs

/-! ### The numbers of the terms -/

section Good

variable {P : Box} {o : ℕ} {sh : ℤ}

/-- A multiple of a multiplier with a factor of at most `2^12 w`. -/
theorem IsMul.nsmul_tag (hP : P.ok = true) {y : ℕ} {f : Pol2} (hy : IsMul P y f) {n w : ℕ}
    (hn : n ≤ 2 ^ 12 * w) (hw : w ≤ 2 ^ 24) :
    IsNum P (n * y) ((n : ℤ) * f) ∧ (n * y) % T64 ≤ tagT * w := by
  obtain ⟨h1, h2⟩ := hy.nsmul (Box.dims hP).2.2.2.2.1 (n := n) (by omega)
  exact ⟨h1, h2.trans (by rw [tagT]; omega)⟩

theorem neg_cast_mul (n : ℤ) (f : Pol2) : ((-n : ℤ) : Pol2) * f = (n : Pol2) * -f := by
  push_cast; ring

theorem good_con (hP : P.ok = true) {img neg : Bool} {a : ℕ} (ho : o < 2 ^ 20)
    (hs : |sh| < 2 ^ 62) (ha : a ≤ 2 ^ 12) : (TermD.con o img sh neg a).Good P where
  num_lt := ho
  sh_lt := hs
  zero _ h := absurd h one_ne_zero
  num _ y f hy := by
    simp only [TermD.con]
    cases neg with
    | false => exact hy.nsmul_tag hP (by omega) (by norm_num)
    | true =>
      have h := hy.neg.nsmul_tag hP (n := a) (w := 1) (by omega) (by norm_num)
      rw [← neg_cast_mul] at h
      exact h

theorem dg_lt (κ b : ℕ) : dg κ b < 16 := Nat.mod_lt _ (by norm_num)

theorem good_dig (hP : P.ok = true) {neg : Bool} {b x : ℕ} (ho : o < 2 ^ 20)
    (hs : |sh| < 2 ^ 62) (hx : x ≤ 2 ^ 12) : (TermD.dig o sh neg b x).Good P where
  num_lt := ho
  sh_lt := hs
  zero κ h := by
    have h1 : (dg κ b - 6) + (6 - dg κ b) = 0 := h
    have h2 : dg κ b = 6 := by omega
    simp [TermD.dig, h2]
  num κ y f hy := by
    have h16 := dg_lt κ b
    simp only [TermD.dig]
    by_cases h6 : 6 ≤ dg κ b
    · rw [ite_eq_left h6]
      have e : ((x * (dg κ b - 6) : ℕ) : ℤ) = x * ((dg κ b : ℤ) - 6) := by
        rw [Nat.cast_mul, Nat.cast_sub h6]; rfl
      have hn : x * (dg κ b - 6) ≤ 2 ^ 12 * ((dg κ b - 6) + (6 - dg κ b)) :=
        Nat.mul_le_mul hx (by omega)
      rw [← e]
      cases neg with
      | false => exact hy.nsmul_tag hP hn (by omega)
      | true =>
        have h := hy.neg.nsmul_tag hP hn (by omega)
        rw [← neg_cast_mul] at h
        exact h
    · rw [ite_eq_right h6]
      have e : x * ((dg κ b : ℤ) - 6) = -((x * (6 - dg κ b) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
      have hn : x * (6 - dg κ b) ≤ 2 ^ 12 * ((dg κ b - 6) + (6 - dg κ b)) :=
        Nat.mul_le_mul hx (by omega)
      rw [e]
      cases neg with
      | false =>
        have h := hy.neg.nsmul_tag hP hn (by omega)
        rw [← neg_cast_mul] at h
        exact h
      | true =>
        have h := hy.nsmul_tag hP hn (by omega)
        rw [← neg_neg ((x * (6 - dg κ b) : ℕ) : ℤ)] at h
        exact h

/-- The sum of the factors of a linear form. -/
noncomputable def cap (A : Digs) : ℕ := Digs.rec 0 (fun _ x _ ih => x + ih) A

theorem ev_le (κ : ℕ) (A : Digs) : A.ev κ ≤ 15 * cap A := by
  induction A with
  | nil => exact Nat.zero_le _
  | cons b x r ih =>
    have h := Nat.mul_le_mul_left x (Nat.le_of_lt_succ (dg_lt κ b))
    have e1 : (Digs.cons b x r).ev κ = x * dg κ b + r.ev κ := rfl
    have e2 : cap (.cons b x r) = x + cap r := rfl
    omega

theorem good_dif (hP : P.ok = true) {A B : Digs} {a b : ℕ} (ho : o < 2 ^ 20) (hs : |sh| < 2 ^ 62)
    (ha : a + 15 * cap A ≤ 2 ^ 12) (hb : b + 15 * cap B ≤ 2 ^ 12) :
    (TermD.dif o sh A B a b).Good P where
  num_lt := ho
  sh_lt := hs
  zero _ h := absurd h one_ne_zero
  num κ y f hy := by
    simp only [TermD.dif]
    have h1 := ev_le κ A
    have h2 := ev_le κ B
    set u := a + A.ev κ
    set v := b + B.ev κ
    rcases le_total v u with h | h
    · rw [show v - u = 0 by omega, zero_mul, add_zero, ← Nat.cast_sub h]
      exact hy.nsmul_tag hP (by omega) (by norm_num)
    · rw [show u - v = 0 by omega, zero_mul, zero_add]
      have h3 := hy.neg.nsmul_tag hP (n := v - u) (w := 1) (by omega) (by norm_num)
      refine ⟨?_, h3.2⟩
      convert h3.1 using 1
      rw [Nat.cast_sub h]
      push_cast
      ring

theorem good_wrd (hP : P.ok = true) {A B : Digs} {w : ℕ} (ho : o < 2 ^ 20) (hs : |sh| < 2 ^ 62)
    (hw : ∀ κ, wordOk (w + A.ev κ - B.ev κ) = true ∧
      (digX (w + A.ev κ - B.ev κ) = 32768 ∨ P.D + 1 ≤ P.S)) :
    (TermD.wrd P.cfg o sh w A B).Good P where
  num_lt := ho
  sh_lt := hs
  zero _ h := absurd h one_ne_zero
  num κ _ _ hy := by
    obtain ⟨h1, h2⟩ := hy.mulc (Box.dims hP).2.2.2.2.1 (hw κ).1 (hw κ).2
    exact ⟨h1, h2.trans (by simp [TermD.wrd, tagT])⟩

theorem good_blk (hP : P.ok = true) {p : Poly} (ho : o < 2 ^ 20) (hs : |sh| < 2 ^ 62)
    (hp : ∀ u ∈ p, P.D + u.1 ≤ P.S) (hn : normP posI p + normP negI p ≤ 2 ^ 36) :
    (TermD.blk P o sh p).Good P where
  num_lt := ho
  sh_lt := hs
  zero _ h := by simp [TermD.blk] at h
  num _ y f hy := by
    have hk : P.D + (P.S - P.D) ≤ P.S := by have := (Box.dims hP).2.2.2.2.1; omega
    have hd : ∀ u ∈ p, u.1 ≤ P.S - P.D := fun u hu => by have := hp u hu; omega
    obtain ⟨h1, h2⟩ := hy.mulp (Op.polP posI p hd) hk (by omega)
      (by rw [large_polP]) (polP_eq_zero P posI p)
    obtain ⟨h3, h4⟩ := hy.neg.mulp (Op.polP negI p hd) hk (by omega)
      (by rw [large_polP]) (polP_eq_zero P negI p)
    have ht : mulp (P.cfg.value posI p) (normP posI p) y % T64 +
        mulp (P.cfg.value negI p) (normP negI p) (P.cfg.M2 - y) % T64 < T64 := by
      rw [T64_eq] at *
      omega
    simp only [TermD.blk]
    refine ⟨?_, ?_⟩
    · convert h1.add h3 ht using 1
      ring
    · rw [tag_add ht, tagT]
      omega

end Good

/-- **The template of a block.** If the terms with the number `o` are those of the block, in this
order, then the polynomials of the template are those of the block. -/
theorem smul_tplF_block {P : Box} {td : ℕ → TermD} {Q : Finset ℕ} {o κ κ' q₀ g : ℕ} {s : Side}
    (hQ : (Q.filter fun q => (td q).o = o) = Finset.Ico q₀ (q₀ + s.length))
    (h : ∀ (i : ℕ) (hi : i < s.length),
      td (q₀ + i) = TermD.blk P o ((s[i].1 : ℤ) - κ) s[i].2) :
    P.pol g • tplF td Q o κ κ' = blockF P [(g, s)] := by
  rw [blockF, List.map_singleton, List.sum_singleton]
  congr 1
  rw [tplF, hQ, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, list_sum_range _ (0, [])]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [h i hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  simp [TermD.lab, TermD.blk]

end QED.Algebra.RowCert

end
