/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ChangeLabelGroups
public import QED.FourLoop.GroupV.Relations.ChangeFormTerms

/-!
# Prepared Changes

Soundness of the structural checks for a prepared change of variables.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert Finset
namespace QED.FourLoop.GroupV.Relations.ChangeProof

private theorem term_key_eq {t : Ft} {i j : Fin 15} (hi : t.kc.1 = keyI i) :
    (t.kc.1 = keyI j ↔ i = j) := by rw [hi]; exact keyI_inj.eq_iff

private theorem formCoef_match (f : List Ft) (h : ∀ t ∈ f, ∃ i : Fin 15, t.kc.1 = keyI i)
    (j : Fin 15) :
    (((f.map Ft.kc).filter fun u => u.1 == keyI j).map Prod.snd).sum =
      fcoef (f.map Ft.gs) (if j.val = 0 then 0 else j.val + 1) := by
  induction f with
  | nil => simp [fcoef, lsum]
  | cons t f ih =>
    obtain ⟨i, hi⟩ := h t List.mem_cons_self
    have hcoef := term_gs t hi
    have hindex : Function.Injective (fun i : Fin 15 => if i.val = 0 then 0 else i.val + 1) := by
      decide
    have hgs : t.gs.1 = (if j.val = 0 then 0 else j.val + 1) ↔ t.kc.1 = keyI j := by
      rw [term_key_eq hi, hcoef]
      exact hindex.eq_iff
    have ht : t.gs.2 = t.kc.2 := by cases t <;> rfl
    have ht' := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    change (((t.kc :: f.map Ft.kc).filter fun u => u.1 == keyI j).map Prod.snd).sum =
      t.gs.2 * (bif Nat.beq t.gs.1 (if j.val = 0 then 0 else j.val + 1) then 1 else 0) +
      fcoef (f.map Ft.gs) (if j.val = 0 then 0 else j.val + 1)
    rw [← ht', ht]
    by_cases he : t.kc.1 = keyI j
    · have hg : Nat.beq t.gs.1 (if j.val = 0 then 0 else j.val + 1) = true := by
        rw [Nat.beq_eq]
        exact hgs.2 he
      rw [hg]
      simp [he]
    · have hg : Nat.beq t.gs.1 (if j.val = 0 then 0 else j.val + 1) = false :=
        beq_eq_false_iff_ne.2 fun h => he (hgs.1 h)
      rw [hg]
      simp [he]

private theorem fcoef_cons (u : ℕ × ℤ) (l : List (ℕ × ℤ)) (i : ℕ) :
    fcoef (u :: l) i = u.2 * (if u.1 = i then 1 else 0) + fcoef l i := by
  by_cases h : u.1 = i <;> simp [fcoef, lsum, h]

/-- The decoded form term list and the original move form give the same coefficients. -/
theorem formTerms_coef (p : PC) {a : ℕ} (ha : a < 14)
    (h : ValidForm 0 40 (p.fs.getD a [])) (j : Fin 15) :
    ((((p.fs.getD a []).map Ft.kc).filter fun u => u.1 == keyI j).map Prod.snd).sum =
      if j.val = 0 then fcoef (p.chg.form a).2 0 + fcoef (p.chg.form a).2 1
      else fcoef (p.chg.form a).2 (j.val + 1) := by
  rw [formCoef_match _ h.keys, chg_form ha]
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj, ite_eq_left hj]
    have hzero : fcoef ((p.fs.getD a []).map Ft.gs) 1 = 0 := by
      unfold fcoef lsum
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
      obtain ⟨i, hi⟩ := h.keys t ht
      rw [term_gs t hi]
      by_cases hh : i.val = 0 <;> simp [hh]
    simp only [formTerms, fcoef_cons, hzero]
    norm_num
    ring
  · rw [ite_eq_right hj, ite_eq_right hj]
    have h0 : 0 ≠ j.val + 1 := by omega
    have h1 : 1 ≠ j.val + 1 := by omega
    simp only [formTerms, fcoef_cons, ite_eq_right h0, ite_eq_right h1, mul_zero, zero_add]

private theorem group_check {ls : List (ℕ × ℕ)} {g : Group} (hg : GroupReady ls g)
    (hls : (ls.map Prod.fst).Nodup) (hb : ∀ a ∈ ls.map Prod.fst, a < 14)
    (ht : ∀ w ∈ ls, w.2 < 14) :
    (g.2.1 = 0 ∨ g.2.2 = 0) ∧ (g.2.1 % 8 = 0 ∧ g.2.2 % 8 = 0) ∧
    g.1 = (((List.range 14).filter fun a =>
      g.1 / 2 ^ (16 + 8 * a) % 256 == 255).map fun a => 255 * 2 ^ (16 + 8 * a)).sum +
        (if g.2.1 = 0 ∧ g.2.2 = 0 then (2 ^ 24 - 1) * 2 ^ 146 else 0) ∧
    ∀ a < 14, g.1 / 2 ^ (16 + 8 * a) % 256 = 0 ∨
      g.2.2 ≤ 8 * a ∧ 8 * a + g.2.1 < 112 + g.2.2 := by
  refine ⟨hg.side, hg.aligned, ?_, ?_⟩
  · have hf : ((List.range 14).filterMap fun a =>
        if a ∈ groupSources ls g then some (255 * 2 ^ (16 + 8 * a)) else none).sum =
        gScale * mask (groupSources ls g) := by
      have hsub := groupSources_sublist ls g
      rw [mask_eq_pack (hls.sublist hsub) (fun a h => hb a (hsub.subset h))]
      rw [show ((List.range 14).filterMap fun a =>
          if a ∈ groupSources ls g then some (255 * 2 ^ (16 + 8 * a)) else none).sum =
          ((List.range 14).map fun a =>
            if a ∈ groupSources ls g then 255 * 2 ^ (16 + 8 * a) else 0).sum by
        induction (List.range 14) with
        | nil => rfl
        | cons a l ih => by_cases h : a ∈ groupSources ls g <;> simp [h, ih]]
      rw [sum_range_eq_fin]
      simp only [pack, Finset.mul_sum, memberBit]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_add, pow_mul]
      change (if _ then 255 * (2 ^ 16 * 256 ^ j.val) else 0) = _
      split <;> ring
    have hactual : (((List.range 14).filter fun a =>
        g.1 / 2 ^ (16 + 8 * a) % 256 == 255).map fun a => 255 * 2 ^ (16 + 8 * a)).sum =
        gScale * mask (groupSources ls g) := by
      rw [← hf, ← List.filterMap_eq_filter, List.map_filterMap]
      congr 1
      apply List.filterMap_congr
      intro a ha
      have hcond : (g.1 / 2 ^ (16 + 8 * a) % 256 == 255) = decide (a ∈ groupSources ls g) := by
        rw [group_digit hg hls hb (List.mem_range.1 ha)]
        by_cases h : a ∈ groupSources ls g <;> simp [memberBit, h]
      by_cases h : a ∈ groupSources ls g <;> simp [Option.guard, hcond, h]
    rw [hactual, hg.word]
    congr 1
    simp [zeroShift, Nat.shiftLeft_eq]
  · intro a ha
    rw [group_digit hg hls hb ha]
    by_cases ham : a ∈ groupSources ls g
    · obtain ⟨w, hw, hs, hwa⟩ := groupSources_mem.1 ham
      have h : 8 * w.1 + g.2.1 = 8 * w.2 + g.2.2 := by simpa [sameShift] using hs
      have hw' := ht w hw
      obtain hh | hh := hg.side
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by simp [memberBit, ham])

/-- The packed value for unmapped lines has the expected byte at each line index. -/
theorem gb_spec {ls : List (ℕ × ℕ)} (hn : (ls.map Prod.snd).Nodup)
    (hb : ∀ b ∈ ls.map Prod.snd, b < 14) {gb f0 : ℕ}
    (h : gb = (6 * (0x0101010101010101010101010101 - lsumN ls (fun w => 256 ^ w.2)) +
      (f0 <<< 112)) <<< 16) :
    gb / 2 ^ 128 = f0 ∧ gb % 2 ^ 16 = 0 ∧
      ∀ b < 14, gb / 2 ^ (16 + 8 * b) % 256 = 6 * (1 - memberBit (ls.map Prod.snd) b) := by
  rw [h, lsumN_mask, mask_eq_pack hn hb, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  let f (j : Fin 14) := 1 - memberBit (ls.map Prod.snd) j
  let g (j : Fin 14) := 6 * f j
  have hg (j : Fin 14) : g j < 256 := by dsimp [g, f]; omega
  have hadd : (0x0101010101010101010101010101 : ℕ) =
      pack 256 (fun j : Fin 14 => memberBit (ls.map Prod.snd) j) + pack 256 f := by
    rw [show (0x0101010101010101010101010101 : ℕ) = pack 256 (fun _ : Fin 14 => 1) by
      decide +kernel]
    simp only [pack, ← Finset.sum_add_distrib, ← add_mul]
    refine sum_congr rfl fun j _ => ?_
    have he := memberBit_le (ls.map Prod.snd) j
    dsimp [f]
    congr 1
    omega
  rw [hadd, Nat.add_sub_cancel_left]
  have he : 6 * pack 256 f = pack 256 g := by simp only [pack, g, Finset.mul_sum, mul_assoc]
  rw [he, Nat.mul_comm f0]
  change ((pack 256 g + 256 ^ 14 * f0) * 2 ^ 16) / 2 ^ 128 = f0 ∧
    ((pack 256 g + 256 ^ 14 * f0) * 2 ^ 16) % 2 ^ 16 = 0 ∧ _
  refine ⟨?_, Nat.mul_mod_left _ _, fun b hb' => ?_⟩
  · rw [show (2 : ℕ) ^ 128 = 2 ^ 16 * 256 ^ 14 by decide +kernel,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 16)]
    exact pack_shift (by decide) g hg f0
  · rw [show (2 : ℕ) ^ (16 + 8 * b) = 2 ^ 16 * 256 ^ b by rw [pow_add, pow_mul]; rfl,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 16)]
    exact pack_digit_shift (by decide) g hg f0 ⟨b, hb'⟩

/-- The packed structural checks imply the original move test. -/
theorem mv_sound {p : PC} {f0 : ℕ} {H H' : HD}
    (hf0 : f0 < 32) (hfs : p.fs.length = 14)
    (hforms : ∀ a < 14, ValidForm 0 40 (p.fs.getD a []))
    (hls : LinesReady H.vs H'.q H'.l p.x p.ls)
    (hl1 : p.l1 = lsumN p.ls fun w => 256 ^ w.1)
    (hgb : p.gb = (6 * (0x0101010101010101010101010101 -
      lsumN p.ls (fun w => 256 ^ w.2)) + (f0 <<< 112)) <<< 16)
    (hg : grpOk p.ls p.grp = true) (hgl : p.grp.length ≤ 60)
    (hs : grpS p.grp = gScale * p.l1 + gMarker) : p.mv.ok f0 = true := by
  classical
  rw [lsumN_mask] at hl1
  have ⟨hfst, hsnd⟩ := line_map_bound hls
  have hgroup := grp_spec hg
  rw [hl1] at hs
  have ⟨hgzero, hgcount⟩ := groupWord_spec hls.fst hfst hgroup hgl hs
  have ⟨hgb₁, hgb₂, hgb₃⟩ := gb_spec hls.snd hsnd hgb
  have hsrc := srcs_mem hls.fst hfst hgroup hgcount
  have hnd := srcs_nodup hls.fst hfst hgroup hgcount
  simp only [Mv.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc]
  have hgz : (p.grp.filter fun u => u.2.1 == 0 && u.2.2 == 0).length = 1 := by
    rw [List.countP_eq_length_filter] at hgzero
    exact hgzero
  refine ⟨rfl, by simp [PC.mv, PC.chg], hfs, hf0, ?_, ?_, ?_, hgb₁, hgb₂, ?_, hgz, ?_, ?_⟩
  · intro a ha
    change ∀ u ∈ (p.chg.form a).2, u.1 < 16
    rw [chg_form ha]
    exact formTerm_index (hforms a ha) (p.ec.getD a (128, 128))
  · intro a ha
    have hv := hforms a ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.map_map, Function.comp_def]
      exact hv.sorted
    · intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
      obtain ⟨i, hi⟩ := hv.keys t ht
      exact List.any_eq_true.2 ⟨i.val, List.mem_range.2 i.isLt, decide_eq_true hi⟩
    · simp only [List.map_map, Function.comp_def]
      exact hv.bound
    · intro i hi
      exact formTerms_coef p ha hv ⟨i, hi⟩
  · change p.l1 =
      ((List.range 14).map fun a => if (p.ls.map Prod.fst).contains a then 256 ^ a else 0).sum
    rw [hl1, mask_eq_pack hls.fst hfst, sum_range_eq_fin]
    simp [pack, memberBit, ite_mul]
  · intro g hgm
    have hh := group_check (hgroup g hgm) hls.fst hfst (fun w hw => (hls.pair w hw).2.1)
    refine ⟨hh.1, hh.2.1.1, hh.2.1.2, hh.2.2.1, fun a ha => ?_⟩
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using
      hh.2.2.2 a ha
  · intro b hb
    change (match srcs p.grp b with
      | [] => decide (p.gb / 2 ^ (16 + 8 * b) % 256 = 6) && !(p.ls.map Prod.snd).contains b
      | [a] => decide (p.gb / 2 ^ (16 + 8 * b) % 256 = 0) && p.ls.contains (a, b)
      | _ => false) = true
    cases he : srcs p.grp b with
    | nil =>
      have hn : b ∉ p.ls.map Prod.snd := by
        intro h
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
        have hmem := (hsrc w.1 w.2).2 (by simpa using hw)
        simp [he] at hmem
      simp [hgb₃ b hb, memberBit, hn]
    | cons a l =>
      have hp : (a,b) ∈ p.ls := (hsrc a b).1 (by simp [he])
      have hn : b ∈ p.ls.map Prod.snd := List.mem_map_of_mem hp
      have hl : l = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro c hc
        have hcp : (c,b) ∈ p.ls := (hsrc c b).1 (by simp [he, hc])
        have hca := List.inj_on_of_nodup_map hls.snd hcp hp rfl
        have hca' : c = a := congrArg Prod.fst hca
        have hnodup := hnd b
        rw [he, List.nodup_cons] at hnodup
        exact hnodup.1 (hca' ▸ hc)
      subst l
      simp [hgb₃ b hb, memberBit, hn, hp]
  · intro w hw
    exact ⟨(hls.pair w hw).1, (hls.pair w hw).2.1⟩

end QED.FourLoop.GroupV.Relations.ChangeProof
