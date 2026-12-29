/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CertificateFiles

/-!
# Relation Label Bounds

Why the labels with nonzero coefficients in an integration-by-parts row satisfy the host bounds.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations

open RelationRowProof


private theorem labOk_bytes {fam : List ℕ} {k : Fin 17} {f : ℕ} {v : ℕ → ℕ}
    (hf : fam.getD f 0 = k) (hv : ∀ a < 14, v a ≤ 17)
    (hOff : ∀ a < 14, 11 ≤ a → v a ≤ 8) :
    LabOk (unp fam (label8 f v)) := by
  have hsmall a (ha : a < 14) : v a - 2 < 16 := by have := hv a ha; omega
  rw [unp_label8 fam (fun a ha => (hv a ha).trans_lt (by decide)), hf]
  refine ⟨(packed_div hsmall).trans_lt k.isLt, fun a ha ha' => ?_⟩
  rw [packed_digit hsmall ha]
  have := hOff a ha ha'
  omega

private theorem rel_up_zero {a : Dat} {s r j : ℕ} (hs : s < 2 ^ 11) (hj : 11 ≤ j) :
    upSeed a s r j = 0 := by
  have hb : s.testBit j = false :=
    Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) hj))
  simp only [upSeed, seedU, hb, Bool.false_eq_true, ite_false]

private theorem rel_byte_le {a : Dat} {s r up j : ℕ}
    (h : upAt up j ≤ 1) :
    shiftBytes (upSeed a s r) (downSeed a s r) up j ≤ 17 := by
  change (digit 8 up j : ℤ) - 2 ≤ 1 at h
  have := seedU_le (192 * a.st) s a.U r j
  unfold shiftBytes base upSeed
  omega

private theorem rel_term_off {a : Dat} {s r j : ℕ} {u : Ln}
    (hs : s < 2 ^ 11) (hj : 11 ≤ j) (hd : downSeed a s r j ≤ 5) (hu : upAt u.up j ≤ 1)
    (hc : coeffI s (upSeed a s r) (downSeed a s r) u ≠ 0)
    (h : upAt u.up j ≤ 0 ∨ u.c = 0 ∧ ∀ w ∈ u.f, w.1 = j) :
    shiftBytes (upSeed a s r) (downSeed a s r) u.up j ≤ 8 := by
  have hUp := rel_up_zero (a := a) (r := r) hs hj
  have hb : s.testBit j = false :=
    Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) hj))
  change (digit 8 u.up j : ℤ) - 2 ≤ 1 at hu
  rw [shiftBytes, base, hUp, add_zero]
  rcases h with h | ⟨hC, hF⟩
  · change (digit 8 u.up j : ℤ) - 2 ≤ 0 at h
    omega
  · have hD : downSeed a s r j ≠ 0 := by
      intro hz
      apply hc
      unfold coeffI
      have hw : weighted u.f (fun i => if s.testBit i then upSeed a s r i else downSeed a s r i) =
          weighted u.f (fun _ => 0) :=
        weighted_congr fun w hw => by simp only [hF w hw, hb, Bool.false_eq_true, ite_false, hz]
      rw [hC, hw, weighted_const, mul_zero, add_zero]
    omega

/-- Nonzero integration-by-parts terms have labels satisfying the host bounds. -/
theorem rel_labOk {T : Tr} {c : ℕ} (hc : c < NC) {fam : List ℕ} {k : Fin 17}
    {q : Scal} {i j : ℕ} {A B : ℤ} {s cE f : ℕ} {gs : List (List Ln)} (hf : fam.getD f 0 = k)
    (h1 : relOk prob k q i j A B s (dat T c).st cE gs (dat T c).s = true)
    (h3 : relLab 11 gs = true) (h2 : seedOk s f c (dat T c) = true) :
    ∀ p ∈ allPl T, p.c = c → p.co T ≠ 0 → LabOk (unp fam (p.lab T)) := by
  have ok := templateOk h1
  have H := seeds ok.st_ge h2
  have hs := ok.mask_lt
  rw [sec_N k] at hs
  simp only [relLab, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, or_assoc] at h3
  rintro ⟨c',g,r,t⟩ hp hpc hco
  change c' = c at hpc
  subst c'
  obtain ⟨_, hg, hr, ht⟩ := mem_allPl.mp hp
  change g < (dat T c).s.length at hg
  change t < (dat T c).st at ht
  let a := dat T c
  let U := upSeed a s r
  let D := downSeed a s r
  have nonzero {x : ℕ} (hx : Pl.x T ⟨c,g,r,t⟩ = x) : x % 2 ^ 16 ≠ 0 := by
    simpa only [Pl.co, hx] using hco
  by_cases hI : g < gs.length
  · let l := gs[g]
    have hlmem : l ∈ gs := List.getElem_mem hI
    obtain ⟨hlt, hlen, hl⟩ := ok.lanes l hlmem
    have hJ : 32 * g < 32 * 63 := by have := ok.length_le; omega
    have hseg := get_seg_I ok.segments hI
    have hx := x_grid (cells_I rfl ok.st_ge hc H hseg hlt hlen hJ hl)
      (fun i hi j _ => I_bounds H hc hJ hlen hl i hi j) ht (r := r)
    change Pl.x T ⟨c,g,r,t⟩ = if r < a.n then
      lane l (Krow a s f c r) (fun u j => fullI s (32 * g) u j U D (Krow a s f c r)) t
      else 0 at hx
    by_cases hn : r < a.n
    · rw [ite_eq_left hn] at hx
      cases t with
      | zero =>
        change Pl.x T ⟨c,g,r,0⟩ = Krow a s f c r at hx
        exact (nonzero hx (Krow_mod ..)).elim
      | succ t =>
        simp only [lane] at hx
        by_cases hj : t < l.length
        · let u := l[t]
          have humem : u ∈ l := List.getElem_mem hj
          have hu := hl u humem
          rw [indexed_eq _ _ _ hj, fullI_code hu] at hx
          have hF := fields (coeffI_lt hu (a := a) (s := s) (r := r))
            (label8_lt H.fam_lt (fun b hb => shiftBytes_lt (a := a) (s := s) (r := r) hb
                (hu.shift_bounds b hb)))
            (meta_lt hc hr (j := 32 * g + t) (by omega)) (neg := u.neg)
          have hnco : coeffI s U D u ≠ 0 := by simpa only [hF.2.1] using nonzero hx
          rw [Pl.lab, hx, hF.2.2.1]
          apply labOk_bytes hf (fun b hb => rel_byte_le (hu.shift_bounds b hb).2)
          intro b hb hOff
          have htest := h3 l hlmem u humem b hb
          have hcond := htest.resolve_left (Nat.not_lt.mpr hOff)
          exact rel_term_off hs hOff (H.d_five r hn b hb) (hu.shift_bounds b hb).2 hnco hcond
        · rw [indexed_none _ _ _ (by omega)] at hx
          exact (nonzero hx (Nat.zero_mod _)).elim
    · rw [ite_eq_right hn] at hx
      exact (nonzero hx (Nat.zero_mod _)).elim
  · rw [segments_len ok.segments] at hg
    have hE : cE ≠ 0 := by
      intro hz
      rw [ite_eq_left hz, add_zero] at hg
      exact hI hg
    rw [ite_eq_right hE] at hg
    have heq : g = gs.length := by omega
    subst g
    have hseg := get_seg_E ok.segments hE
    have hx := x_grid (cells_E ok.st_ge hc ok.exchange_lt H hseg)
      (fun i hi j _ => E_bounds H hc ok.exchange_lt i hi j) ht (r := r)
    change Pl.x T ⟨c,gs.length,r,t⟩ =
      if r < a.n then once 1 (Krow a s f c r + Econst cE) t else 0 at hx
    by_cases hn : r < a.n ∧ t = 1
    · rw [ite_eq_left hn.1, once, ite_eq_left hn.2, fullE_code] at hx
      have hF := fields ok.exchange_lt
        (label8_lt H.fam_lt (fun b hb => shiftBytes_lt (a := a) (s := s) (r := r) hb (eUp_ok b hb)))
        (meta_lt hc hr (j := 16 * 63 * 4 + 2) (by decide)) (neg := false)
      rw [Pl.lab, hx, hF.2.2.1]
      apply labOk_bytes hf (fun b hb => rel_byte_le (eUp_ok b hb).2)
      intro b hb hOff
      simp only [shiftBytes, base, rel_up_zero (a := a) (r := r) hs hOff, add_zero, digit_eUp hb]
      omega
    · have hz : Pl.x T ⟨c,gs.length,r,t⟩ = 0 := by
        by_cases hr' : r < a.n
        · rw [hx, ite_eq_left hr', once, ite_eq_right (fun ht' => hn ⟨hr', ht'⟩)]
        · rw [hx, ite_eq_right hr']
      exact (nonzero hz (Nat.zero_mod _)).elim

end QED.FourLoop.GroupV.Relations
