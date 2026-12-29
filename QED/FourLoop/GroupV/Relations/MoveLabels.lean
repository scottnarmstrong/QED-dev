/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveTemplateChecks

/-!
# Move Labels

How to decode integral labels before and after a change of variables.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveRowProof

/-- Packs the host index and the four-bit exponent digits. -/
def packedLabel (k : ℕ) (v : ℕ → ℕ) : ℕ := k * 16 ^ 14 + packD 14 v

/-- The part above the 14 digits of a packed label is the host index. -/
theorem packedLabel_div (k : ℕ) {v : ℕ → ℕ} (hv : ∀ i < 14, v i < 16) :
    packedLabel k v / 16 ^ 14 = k := by
  rw [packedLabel, add_comm, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (packD_lt _ _ hv), zero_add]

/-- The digit `i` of a packed label is the exponent digit `v i`. -/
theorem packedLabel_digit (k : ℕ) {v : ℕ → ℕ} (hv : ∀ i < 14, v i < 16) (i : ℕ) (hi : i < 14) :
    dgt (packedLabel k v) i = v i := by
  rw [packedLabel, dgt_add_mul _ 14 _ i hi, dgt_packD _ _ hv _ hi]

/-- A number whose part above the 14 digits is `k` is the packed label of `k` and its digits. -/
theorem packedLabel_eq (x k : ℕ) (h : x / 16 ^ 14 = k) :
    packedLabel k (dgt x) = x := by
  have hd (i : ℕ) (hi : i < 14) : digit 4 (x % 16 ^ 14) i = dgt x i := by
    rw [digit4, dgt, dgt]
    have he : 14 = i + (14 - i) := by omega
    have hdv : 16 ∣ 16 ^ (14 - i) := by
      simpa only [pow_one] using pow_dvd_pow 16 (by omega : 1 ≤ 14 - i)
    conv_lhs => rw [he, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdv]
  have hb : x % 16 ^ 14 < 2 ^ (4 * 14) := by
    rw [pow_mul]
    exact Nat.mod_lt _ (by positivity)
  rw [packedLabel, packD_eq, ← pack_congr 4 14 hd, pack_unique 4 14 _ hb, ← h, mul_comm]
  exact Nat.div_add_mod _ _

/-- The numerator part of the label of a seed row is the word `w`, if `w` vanishes on the lines
of the change. -/
theorem seed_num {m : Chg} {w f c : ℕ} {a : Dat} (s : Seed m w f c a)
    (hw : w < 16 ^ 14) (hW : digSum 14 w ≤ 6)
    (hline : ∀ i < 14, i ∈ m.ls.map Prod.fst → dgt w i = 0) (r : ℕ) :
    m.num 14 (packedLabel m.k (s.value r)) = w := by
  rw [Chg.num, packD_eq]
  refine Eq.trans (pack_congr 4 14 (g := digit 4 w) ?_) (pack_unique 4 14 w hw)
  intro i hi
  rw [digit4, packedLabel_digit _ (s.value_lt r) _ hi]
  by_cases hn : i ∈ m.ls.map Prod.fst
  · rw [ite_eq_left hn, hline i hi hn]
  · rw [ite_eq_right hn, s.nonline r i hi hn]
    have := w_digit_le 14 w i hi
    omega

private theorem dig_line {P : Prob} {m : Chg} (h : P.ChgOk m) {a b : ℕ} (hab : (a, b) ∈ m.ls)
    (k : ℕ) :
    m.dig k b = dgt k a := by
  rw [Chg.dig]
  cases he : m.ls.find? (fun w => decide (w.2 = b)) with
  | none => exact absurd (decide_eq_true (rfl : b = b)) (List.find?_eq_none.1 he _ hab)
  | some v =>
    have hb : v.2 = b := by simpa using List.find?_some he
    have := List.inj_on_of_nodup_map h.snd (List.mem_of_find?_eq_some he) hab hb
    rw [this]

/-- The digit of an index that is not the image of a line is `6`. -/
theorem dig_nonline {m : Chg} {b : ℕ} (hb : b ∉ m.ls.map Prod.snd) (k : ℕ) :
    m.dig k b = 6 := by
  rw [Chg.dig]
  cases he : m.ls.find? (fun w => decide (w.2 = b)) with
  | none => rfl
  | some v =>
    have h : v.2 = b := by simpa using List.find?_some he
    exact (hb (h ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some he))).elim

/-- The indices of the lines of an admissible change in a sector with 14 variables are below
`14`. -/
theorem line_index {P : Prob} {m : Chg} (h : P.ChgOk m) (hK : (P.sec m.k).K = 14)
    {i : ℕ} (hi : i ∈ m.ls.map Prod.fst) : i < 14 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
  exact (((h.line p hp).1).trans_le (Nat.le_add_right _ _)).trans_eq hK

/-- The digits of the label of an image are at least the digit sum of the numerator word. -/
theorem dig_lower {P : Prob} {m : Chg} (hm : P.ChgOk m) (hK : (P.sec m.k).K = 14)
    {w f c : ℕ} {a : Dat} (s : Seed m w f c a) (hW : digSum 14 w ≤ 6)
    {r : ℕ} (hr : r < a.n) (b : ℕ) :
    digSum 14 w ≤ m.dig (packedLabel m.k (s.value r)) b := by
  by_cases hb : b ∈ m.ls.map Prod.snd
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    have hline : p.1 ∈ m.ls.map Prod.fst := List.mem_map_of_mem hp
    have hi := line_index hm hK hline
    rw [dig_line hm (by simpa using hp), packedLabel_digit _ (s.value_lt r) _ hi]
    exact s.line_lower r hr _ hi hline
  · rw [dig_nonline hb]
    exact hW

private theorem src_lt {grp : List Group} {a b : ℕ} (ha : a ∈ srcs grp b) : a < 14 := by
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.1 ha
  exact List.mem_range.1 (List.mem_filter.1 hu).1

/-- The packed row for the original integral. -/
def ownRow {m : Chg} {w f c : ℕ} {a : Dat} (s : Seed m w f c a) (r : ℕ) : ℕ :=
  if r < a.n then rowWord (s.value r) f (32 * c + r) else 0

/-- The packed row for the image integral before applying the lane shift. -/
def imageRow {m : Chg} {w f c : ℕ} {a : Dat} (s : Seed m w f c a) (f₀ gb r : ℕ) : ℕ :=
  if r < a.n then rowWord (m.dig (packedLabel m.k (s.value r))) f₀ (32 * c + r) else gb

/-- The packed image of the chunk contains the calculated image row at each index. -/
theorem image_sound {P : Prob} {m : Chg} {w f c f₀ gb : ℕ} {a : Dat} {A B : ℤ}
    {grp : List Group} {gs : List (List LnM)}
    (s : Seed m w f c a) (h : TemplateOk m w A B f₀ gb grp a.st gs a.s)
    (hm : P.ChgOk m) (hc : c < NC) (hst : 0 < a.st) :
    imF a.st gb grp a.U = pack (192 * a.st) 32 (imageRow s f₀ gb) := by
  let v (r b : ℕ) := if r < a.n then s.value r b else 0
  let F (r : ℕ) := if r < a.n then f else 0
  let j (r : ℕ) := if r < a.n then 32 * c + r else 0
  have hX : a.U = pack (192 * a.st) 32 (fun r => rowWord (v r) (F r) (j r)) := by
    rw [s.u_eq, pack_pad _ _ 32 _ s.n_le]
    exact pack_congr _ _ fun r _ => by by_cases hr : r < a.n <;> simp [v, F, j, hr, rowWord_zero]
  rw [hX, image_word (hY := by omega) h.group h.gb_eq
    (fun r _ i hi => by dsimp [v]; split; exact (s.value_lt r i hi).trans (by decide); decide)
    (fun r _ => by dsimp [F]; split; exact s.f_lt.trans (by decide); decide)
    (fun r hr => by dsimp [j]; split; exact (rowId_lt c r hc hr).trans (by decide); decide),
    h.stationary_count]
  have he (r) (hr : r < a.n) (b) (hb : b < 14) :
      rawByte gb b + ((srcs grp b).map (s.value r)).sum = m.dig (packedLabel m.k (s.value r)) b :=
          by
    have hs := h.sources b hb
    cases hbs : srcs grp b with
    | nil =>
      rw [hbs] at hs
      simp [hs.1, dig_nonline hs.2]
    | cons x xs =>
      cases xs with
      | nil =>
        rw [hbs] at hs
        have hx := src_lt (show x ∈ srcs grp b by rw [hbs]; simp)
        simp only [List.map_singleton, List.sum_singleton, hs.1, zero_add]
        rcases hs.2 with hl | ⟨h₁, h₂, h₃⟩
        · rw [dig_line hm hl, packedLabel_digit _ (s.value_lt r) _ hx]
        · rw [dig_nonline h₂, s.nonline r x hx h₁, h₃, Nat.sub_zero]
      | cons y ys => simp [hbs] at hs
  apply pack_congr
  intro r _
  by_cases hr : r < a.n
  · simp only [imageRow, v, j, ite_eq_left hr, one_mul]
    exact rowWord_congr (he r hr)
  · simp only [imageRow, v, j, ite_eq_right hr, one_mul]
    conv_rhs => rw [h.gb_eq]
    apply rowWord_congr
    intro b _
    simp

/-- Encodes the family and exponent bytes of a table label. -/
def labelWord (v : ℕ → ℕ) (f : ℕ) : ℕ := pack 8 14 v + f * 2 ^ 112

/-- A table label of bytes and a family below `32` is below `2 ^ 117`. -/
theorem labelWord_lt {v : ℕ → ℕ} {f : ℕ}
    (hv : ∀ i < 14, v i < 256) (hf : f < 32) : labelWord v f < 2 ^ 117 := by
  have hb := pack_lt 8 14 v hv
  unfold labelWord
  norm_num at hb ⊢
  omega

/-- Unpacking a table label gives the packed label of the host of the family, with each digit
reduced by `2`. -/
theorem unp_label {v : ℕ → ℕ} {f : ℕ} {fam : List ℕ}
    (hv : ∀ i < 14, v i < 256) :
    unp fam (labelWord v f) = packedLabel (fam.getD f 0) (fun i => v i - 2) := by
  rw [unp, packedLabel, packD_eq]
  have h := pack_lt 8 14 v hv
  have htop : labelWord v f / 2 ^ 112 = f := by
    rw [labelWord, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]
  rw [htop]
  apply congrArg (fun x => fam.getD f 0 * 16 ^ 14 + x)
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.1 hi
  have he : labelWord v f / 2 ^ (8 * i) % 256 = v i := by
    have hs : 112 = 8 * i + 8 + (112 - (8 * i + 8)) := by omega
    unfold labelWord
    conv => lhs; rw [hs, pow_add, pow_add]
    rw [show f * (2 ^ (8 * i) * 2 ^ 8 * 2 ^ (112 - (8 * i + 8))) =
      (f * 2 ^ (112 - (8 * i + 8))) * 2 ^ 8 * 2 ^ (8 * i) by ac_rfl,
      Nat.add_mul_div_right _ _ (by positivity)]
    change (_ + _ * 2 ^ 8) % 2 ^ 8 = _
    rw [Nat.add_mul_mod_self_right]
    exact (digit_pack 8 14 v hv i).trans (ite_eq_left hi')
  rw [he, show (16 : ℕ) ^ i = 2 ^ (4 * i) by rw [pow_mul]; rfl]

end QED.FourLoop.GroupV.Relations.MoveRowProof
