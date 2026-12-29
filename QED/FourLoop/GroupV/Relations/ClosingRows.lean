/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CertificateFiles

/-!
# Closing Rows

How checked closing rows recover their integral labels and satisfy the exponent bounds.
-/

@[expose] public section

open Finset QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations

open RelationRowProof


private theorem labIn_bounds {N : ℕ} {fam : List ℕ} {L : ℕ} (h : labIn N fam L = true) :
    L < 2 ^ 117 ∧ L / 2 ^ 112 < fam.length ∧
      ∀ a < 14, 3 ≤ digit 8 L a ∧ digit 8 L a ≤ if a < N then 16 else 8 := by
  simp only [labIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The fixed template for a segment of closing rows. -/
private def closeSegment : Sg := .I 1 (ones 384 32) 0 0 0

/-- The single lane carrying the label of a closing row. -/
private def closeLane (c r L : ℕ) : ℕ := code 1 L ((32 * c + r) * 2 ^ 13) false

private theorem closeFields {c r L : ℕ} (hc : c < NC) (hr : r < 32) (hL : L < 2 ^ 117) :
    closeLane c r L < 2 ^ 191 ∧ closeLane c r L % 2 ^ 16 = 1 ∧
      closeLane c r L / 2 ^ 16 % 2 ^ 117 = L ∧ (closeLane c r L).testBit 190 = false :=
  fields (by decide) hL (by simpa only [zero_add] using meta_lt hc hr (j := 0) (by decide))

private theorem closeGrid {N : ℕ} {fam : List ℕ} {c : ℕ} {a : Dat} {Ls : List ℕ}
    (hc : c < NC) (h : closeOk N fam c a Ls = true) :
    a.s = [closeSegment] ∧ a.st = 2 ∧ Ls.length = a.n ∧
      (∀ r < a.n, labIn N fam (Ls.getD r 0) = true) ∧
      (∀ r < a.n, closeLane c r (Ls.getD r 0) < 2 ^ 191) ∧
      cells a 0 = pack (192 * a.st) a.n
        (fun r => pack 192 a.st (once 0 (closeLane c r (Ls.getD r 0)))) := by
  simp only [closeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hseg, hst⟩, h6⟩, hD⟩, hlen⟩, hn⟩, hU⟩, hLabs⟩ := h
  have hLab (r : ℕ) (hr : r < a.n) : labIn N fam (Ls.getD r 0) = true := by
    have hi : r < Ls.length := hlen.symm ▸ hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hLabs _ (List.getElem_mem hi)
  have hb r hr := (closeFields hc (hr.trans_le hn) (labIn_bounds (hLab r hr)).1).1
  refine ⟨hseg, hst, hlen, hLab, hb, ?_⟩
  have hs : a.s[0]? = some closeSegment := by rw [hseg]; rfl
  rw [cells_at a 0 hs, hst, h6, hD]
  change (a.U + 0 - 0) * 1 + ones 384 32 % 2 ^ (384 * a.n) +
      ((a.U * 0 &&& 0) + (0 * 0 &&& 0)) = _
  simp only [Nat.add_zero, Nat.sub_zero, Nat.mul_one, Nat.mul_zero, Nat.and_zero]
  rw [ones_pack (by decide : 0 < 384), pack_cut hn _ (fun _ _ => by
    exact one_lt_pow₀ (by decide) (by decide))]
  rw [list_range_sum] at hU
  rw [hU, ← show pack 384 a.n (fun r => Ls.getD r 0 * 2 ^ 16 + (32 * c + r) * 2 ^ 146) =
    ∑ r ∈ range a.n, (Ls.getD r 0 * 2 ^ 16 + (32 * c + r) * 2 ^ 146) * 2 ^ (384 * r) from rfl,
    ← pack_add]
  apply pack_congr
  intro r _
  rw [pack_once (by decide : 0 < 2), Nat.mul_zero, pow_zero, mul_one]
  unfold closeLane code
  rw [show (2 : ℕ) ^ 146 = 2 ^ 13 * 2 ^ 133 by rw [← pow_add]]
  simp only [Bool.false_eq_true, ite_false, add_zero]
  ring

private theorem closeX {T : Tr} {c r t N : ℕ} {fam Ls : List ℕ}
    (hc : c < NC) (ht : t < (dat T c).st) (h : closeOk N fam c (dat T c) Ls = true) :
    Pl.x T ⟨c,0,r,t⟩ =
      if r < (dat T c).n ∧ t = 0 then closeLane c r (Ls.getD r 0) else 0 := by
  obtain ⟨_, _, _, _, hb, hgrid⟩ := closeGrid hc h
  rw [x_grid hgrid (fun i hi j _ => once_lt (hb i hi) j) ht]
  simp only [once, ite_and]

/-- A checked closing row evaluates to its listed label, or to zero if absent. -/
theorem close_row {T : Tr} {c r : ℕ} (hc : c < NC) (hr : r < 32) {N : ℕ}
    {fam Ls : List ℕ} (h : closeOk N fam c (dat T c) Ls = true) (V : ℕ → ℂ) (e : ℂ) :
    rowSum T V e c r = (Ls[r]?).elim 0 V := by
  obtain ⟨hs, ht, hlen, hLab, _, _⟩ := closeGrid hc h
  have hlength : (dat T c).s.length = 1 := congrArg List.length hs
  rw [sum_row hc hr, hlength, ht, sum_range_one, sum_range_succ, sum_range_one]
  have ht0 : 0 < (dat T c).st := by rw [ht]; decide
  have ht1 : 1 < (dat T c).st := by rw [ht]; decide
  have hx0 := closeX (r := r) hc ht0 h
  have hx1 := closeX (r := r) hc ht1 h
  rw [ite_eq_right (fun hp => Nat.one_ne_zero hp.2)] at hx1
  rw [value_zero (p := ⟨c,0,r,1⟩) (by rw [Pl.co, hx1, Nat.zero_mod]), add_zero]
  by_cases hn : r < (dat T c).n
  · have hi : r < Ls.length := hlen.symm ▸ hn
    rw [ite_eq_left ⟨hn, rfl⟩] at hx0
    have hF := closeFields hc hr (labIn_bounds (hLab r hn)).1
    have he : segE T c 0 = false := by rw [segE, hs]; rfl
    unfold valueAt Pl.sc Pl.co Pl.lab Pl.neg
    rw [hx0, hF.2.1, hF.2.2.1, hF.2.2.2, he, List.getElem?_eq_getElem hi]
    simp only [Bool.false_eq_true, ite_false, Int.natCast_one, one_mul, Int.cast_one, mul_one,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Option.elim_some]
  · rw [ite_eq_right (fun hp => hn hp.1)] at hx0
    rw [value_zero (p := ⟨c,0,r,0⟩) (by rw [Pl.co, hx0, Nat.zero_mod]),
      List.getElem?_eq_none (by omega)]
    rfl

/-- Reads the host number and all fourteen exponents from an in-range table label. -/
theorem labIn_reads {N : ℕ} {fam : List ℕ} {L : ℕ} (h : labIn N fam L = true) :
    fam[L / 2 ^ 112]? = some (unp fam L / 16 ^ 14) ∧
      ∀ a < 14, (dgt (unp fam L) a : ℤ) - 6 = (L / 2 ^ (8 * a) % 256 : ℕ) - 8 := by
  obtain ⟨_, hf, hd⟩ := labIn_bounds h
  have hpack : unp fam L = packed (fam.getD (L / 2 ^ 112) 0) (fun a => digit 8 L a - 2) := by
    rw [unp, packed, pack]
    congr 1
  have hb a (ha : a < 14) : digit 8 L a - 2 < 16 := by
    have := (hd a ha).2
    split at this <;> omega
  rw [hpack, packed_div hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf,
      Option.getD_some]
  refine ⟨rfl, fun a ha => ?_⟩
  rw [packed_digit hb ha]
  have := (hd a ha).1
  change ((digit 8 L a - 2 : ℕ) : ℤ) - 6 = (digit 8 L a : ℤ) - 8
  omega

/-- Nonzero terms of a closing row have labels satisfying the host bounds. -/
theorem close_labOk {T : Tr} {c : ℕ} (hc : c < NC) {fam : List ℕ}
    (hfam : ∀ k ∈ fam, k < 17) {Ls : List ℕ} (h : closeOk 11 fam c (dat T c) Ls = true) :
    ∀ p ∈ allPl T, p.c = c → p.co T ≠ 0 → LabOk (unp fam (p.lab T)) := by
  obtain ⟨hs, _, _, hLab, _, _⟩ := closeGrid hc h
  rintro ⟨c',g,r,t⟩ hp hpc hco
  change c' = c at hpc
  subst c'
  obtain ⟨_, hg, hr, ht⟩ := mem_allPl.mp hp
  change g < (dat T c).s.length at hg
  rw [hs] at hg
  have hg0 : g = 0 := Nat.lt_one_iff.mp hg
  subst g
  have hx := closeX (r := r) hc ht h
  have hn : r < (dat T c).n ∧ t = 0 := by
    by_contra h0
    exact hco (by rw [Pl.co, hx, ite_eq_right h0, Nat.zero_mod])
  rw [ite_eq_left hn] at hx
  have hL := hLab r hn.1
  have hF := closeFields hc hr (labIn_bounds hL).1
  rw [Pl.lab, hx, hF.2.2.1]
  obtain ⟨hf, hd⟩ := labIn_reads hL
  refine ⟨hfam _ (List.mem_of_getElem? hf), fun a ha hOff => ?_⟩
  have hbyte := (labIn_bounds hL).2.2 a ha
  rw [ite_eq_right (Nat.not_lt.mpr hOff)] at hbyte
  have he := hd a ha
  change _ = (digit 8 (Ls.getD r 0) a : ℤ) - 8 at he
  omega

end QED.FourLoop.GroupV.Relations
