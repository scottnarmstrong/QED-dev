/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CertificateFiles
public import QED.FourLoop.GroupV.Relations.ChangeOfVariablesRows

/-!
# Move Label Bounds

Why the labels with nonzero coefficients in a change-of-variables row satisfy the host bounds.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV Finset QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations
open MoveRowProof

/-- Nonzero terms of a change-of-variables row have labels satisfying the host bounds. -/
theorem move_labOk {T : Tr} {c : ℕ} (hc : c < NC) {fam : List ℕ} {m : Chg} {w : ℕ} {A B : ℤ} {f1 f0
    gb : ℕ} {grp : List (ℕ × ℕ × ℕ)} {gs : List (List LnM)}
    (hm : prob.ChgOk m) (hk : m.k < 17) (hk' : m.k' < 17)
    (hf : fam.getD f1 0 = m.k) (hf' : fam.getD f0 0 = m.k') (him : (dat T c).im = imF (dat T c).st
        gb grp)
    (h1 : moveOk m w A B f0 gb grp (dat T c).st gs (dat T c).s = true) (h2 : seedM m w f1 c (dat T
        c) = true) :
    ∀ p ∈ allPl T, p.c = c → p.co T ≠ 0 → LabOk (unp fam (p.lab T)) := by
  rintro ⟨c', g, r, t⟩ hp hpc hco
  change c' = c at hpc
  subst c'
  obtain ⟨_, hg, hr, ht⟩ := mem_allPl.mp hp
  let a := dat T c
  have hst : 0 < a.st := Nat.zero_lt_of_lt ht
  have h := move_check h1
  have hK : (prob.sec m.k).K = 14 := sec_K ⟨m.k, hk⟩
  obtain ⟨s⟩ := seed_sound hst h.order h2
  have hX : a.U = pack (192 * a.st) 32 (ownRow s) := by
    rw [s.u_eq, pack_pad _ _ 32 _ s.n_le]
    rfl
  have hI : a.im a.U = pack (192 * a.st) 32 (imageRow s f0 gb) := by
    rw [him]
    exact image_sound s h hm hc hst
  have hglen : a.s.length = gs.length := by rw [h.segs]; simp
  have hsegment (g : ℕ) (hg : g < gs.length) :
      a.s[g]'(hglen.symm ▸ hg) = encM a.st (32 * g) gs[g] := by
    rw [List.getElem_of_eq h.segs, List.getElem_map, List.getElem_zipIdx, zero_add]
  have lane (g : ℕ) (hg : g < gs.length) (t : ℕ) (ht : t < gs[g].length) :
      LaneOk w gs[g][t] :=
    h.lanes _ (List.getElem_mem hg) _ (List.getElem_mem ht)
  have slot (g : ℕ) (hg : g < gs.length) (t : ℕ) (ht : t < gs[g].length) :
      32 * g + t < 2 ^ 11 := by
    have := h.seg_count
    have := (h.lane_count _ (List.getElem_mem hg)).2
    norm_num
    omega
  have hgb := inactive_lane (v := rawByte gb) (fun _ _ => Nat.mod_lt _ (by decide)) h.fam
  rw [← h.gb_eq] at hgb
  have ha (r : ℕ) (hr : r < 32) (ha : r < a.n)
      (g : ℕ) (hg : g < gs.length) (t : ℕ) (ht : t < gs[g].length) :
      let u := gs[g][t]
      let κ := packedLabel m.k (s.value r)
      let v := if u.own then s.value r else m.dig κ
      let f := if u.own then f1 else f0
      let x := rowWord v f (32 * c + r) + laneConst (32 * g) t u
      laneValue (32 * g) a.n gs[g] (ownRow s) (imageRow s f0 gb) r t = x ∧
      x < 2 ^ 191 ∧ x % 2 ^ 16 = u.c ∧
      x / 2 ^ 16 % 2 ^ 117 = labelWord (shifted v u.sh) f ∧ x.testBit 190 = u.neg := by
    simp only [laneValue, getD_eq_getElem _ _ _ ht, ownRow, imageRow, ite_eq_left ha]
    have ho := lane g hg t ht
    have hz := h.lane_nonneg g hg t ht
    have hj := rowId_lt c r hc hr
    have hslot := slot g hg t ht
    cases hu : gs[g][t].own <;> simp only [Bool.false_eq_true, ite_false, ite_true, true_and]
    · exact active_lane ho (fun i _ => m.dig_lt _ i)
        (fun i _ => by
          have := (shift_bounds ho i).1
          have := dig_lower hm hK s h.order ha i
          omega) h.fam hj hslot hz
    · exact active_lane ho (s.value_lt r)
        (fun i _ => by rw [ownShift_zero ho hu]; omega)
        s.f_lt hj hslot hz
  have hi (J r : ℕ) (hn : ¬ r < a.n) (l : List LnM) (t : ℕ) :
      let x := laneValue J a.n l (ownRow s) (imageRow s f0 gb) r t
      x < 2 ^ 191 ∧ x % 2 ^ 16 = 0 := by
    simp only [laneValue, ite_eq_right hn, ownRow, imageRow, add_zero]
    split
    · exact ⟨by positivity, Nat.zero_mod _⟩
    · exact hgb
  have hx (g : ℕ) (hg : g < gs.length) (t : ℕ) (ht : t < a.st) :
      (Pl.mk c g r t).x T = if t < gs[g].length then
        laneValue (32 * g) a.n gs[g] (ownRow s) (imageRow s f0 gb) r t else 0 := by
    have hz (i : ℕ) (hi : i < gs[g].length) : 0 ≤ laneZ (32 * g) i (gs[g].getD i default) := by
      rw [getD_eq_getElem _ _ _ hi]
      exact h.lane_nonneg g hg i hi
    have hl := (h.lane_count _ (List.getElem_mem hg)).1
    have hcells := cells_pack (hglen.symm ▸ hg) (hsegment g hg) hst s.n_le
      ⟨s.c6_zero, s.d_zero⟩ hX hI hz hl (fun i hi => by
        have := laneConst_bound (lane g hg i hi) (slot g hg i hi) (h.lane_nonneg g hg i hi)
        rw [getD_eq_getElem _ _ _ hi]
        exact this.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))
    apply place_value hcells ht hl hr
    intro r' hr' t' ht'
    by_cases hnr : r' < a.n
    · have hh := ha r' hr' hnr g hg t' ht'
      exact hh.1 ▸ hh.2.1
    · exact (hi (32 * g) r' hnr gs[g] t').1
  have hg' : g < gs.length := hglen ▸ hg
  have hxt := hx g hg' t ht
  have ht' : t < gs[g].length := by
    by_contra hnot
    exact hco (by rw [Pl.co, hxt, ite_eq_right hnot, Nat.zero_mod])
  rw [ite_eq_left ht'] at hxt
  have hnr : r < a.n := by
    by_contra hnot
    exact hco (by rw [Pl.co, hxt, (hi (32 * g) r hnot gs[g] t).2])
  let u := gs[g][t]
  let κ := packedLabel m.k (s.value r)
  rw [Pl.lab, hxt, (ha r hr hnr g hg' t ht').1, (ha r hr hnr g hg' t ht').2.2.2.1]
  change LabOk (unp fam
    (labelWord (shifted (if u.own then s.value r else m.dig κ) u.sh) (if u.own then f1 else f0)))
  have hu : LaneOk w u := lane g hg' t ht'
  cases ho : u.own
  · simp only [Bool.false_eq_true, ite_false]
    have hlow (i : ℕ) (_ : i < 14) : -(m.dig κ i : ℤ) ≤ u.sh.getD i 0 := by
      have hd : digSum 14 w ≤ m.dig κ i := dig_lower hm hK s h.order hnr i
      have hs : -(digSum 14 w : ℤ) ≤ u.sh.getD i 0 := (shift_bounds hu i).1
      omega
    have hb (i : ℕ) (hi : i < 14) : shifted (m.dig κ) u.sh i < 18 :=
      (shifted_bounds hu (fun i _ => m.dig_lt κ i) hlow i hi).2
    have hd (i : ℕ) (hi : i < 14) : shifted (m.dig κ) u.sh i - 2 < 16 := by
      have hs := hb i hi
      omega
    rw [unp_label (fun i hi => (hb i hi).trans (by decide)), hf']
    refine ⟨(packedLabel_div _ hd).trans_lt hk', fun i hi hoff => ?_⟩
    have hN : (prob.sec m.k').N = 11 := sec_N ⟨m.k', hk'⟩
    have hn : i ∉ m.ls.map Prod.snd := by
      intro hm'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm'
      exact (Nat.not_lt_of_ge hoff) ((hm.line p hp).2.1.trans_eq hN)
    rw [packedLabel_digit _ hd _ hi, shifted, dig_nonline hn]
    have hs : u.sh.getD i 0 ≤ 0 := (shift_bounds hu i).2
    omega
  · simp only [ite_true]
    have hb (i : ℕ) (hi : i < 14) : shifted (s.value r) u.sh i < 256 := by
      rw [shifted_own hu ho]
      have hs : s.value r i < 16 := s.value_lt r i hi
      omega
    have hd (i : ℕ) (hi : i < 14) : shifted (s.value r) u.sh i - 2 < 16 := by
      rw [shifted_own hu ho, Nat.add_sub_cancel]
      exact s.value_lt r i hi
    rw [unp_label hb, hf]
    refine ⟨(packedLabel_div _ hd).trans_lt hk, fun i hi hoff => ?_⟩
    have hN : (prob.sec m.k).N = 11 := sec_N ⟨m.k, hk⟩
    have hn : i ∉ m.ls.map Prod.fst := by
      intro hm'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm'
      exact (Nat.not_lt_of_ge hoff) ((hm.line p hp).1.trans_eq hN)
    rw [packedLabel_digit _ hd _ hi, shifted_own hu ho, Nat.add_sub_cancel, s.nonline r i hi hn]
    exact Nat.sub_le ..


end QED.FourLoop.GroupV.Relations
