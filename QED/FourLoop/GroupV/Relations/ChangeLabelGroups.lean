/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ChangeLines

/-!
# Change Label Groups

Decoding groups of lines with a common shift and proving their coverage properties.
-/

@[expose] public section

open QED.Algebra.CompactCert Finset
namespace QED.FourLoop.GroupV.Relations.ChangeProof

/-- A packed source mask paired with the two shifts used to compare line indices. -/
abbrev Group := ℕ × ℕ × ℕ
/-- The multiplier used to place the source bits in the packed group word. -/
abbrev gScale : ℕ := 0xff0000
/-- The extra marker stored in the group with zero shift. -/
abbrev gMarker : ℕ := 0xffffff <<< 146
/-- The zero-shift marker expressed in units of the scale above the fourteen source bytes. -/
abbrev gPlace : ℕ := 0x10101 * 2 ^ 18

/-- Tests whether the two line indices agree after applying the group's shifts. -/
def sameShift (g : Group) (w : ℕ × ℕ) : Bool :=
  8 * w.1 + g.2.1 == 8 * w.2 + g.2.2

/-- The source indices of the line pairs belonging to a group. -/
def groupSources (ls : List (ℕ × ℕ)) (g : Group) : List ℕ :=
  (ls.filter (sameShift g)).map Prod.fst

/-- Tests whether both group shifts are zero. -/
def zeroShift (g : Group) : Bool := g.2.1 == 0 && g.2.2 == 0

/-- The source indices of a group form a sublist of the source indices of all line pairs. -/
theorem groupSources_sublist (ls : List (ℕ × ℕ)) (g : Group) :
    (groupSources ls g).Sublist (ls.map Prod.fst) :=
  (List.filter_sublist (p := sameShift g) (l := ls)).map _

private theorem sum_indicator {α : Type*} (l : List α) (p : α → Bool) :
    (l.map fun a => if p a then 1 else 0).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih, Nat.add_comm]

/-- The shift and packed-mask conditions certified for one group. -/
structure GroupReady (ls : List (ℕ × ℕ)) (g : Group) : Prop where
  aligned : g.2.1 % 8 = 0 ∧ g.2.2 % 8 = 0
  side : g.2.1 = 0 ∨ g.2.2 = 0
  word : g.1 = gScale * mask (groupSources ls g) + if zeroShift g then gMarker else 0

private theorem grpOk_cons (ls : List (ℕ × ℕ)) (g : Group) (grp : List Group) :
    grpOk ls (g :: grp) = true ↔
      g.2.1 * g.2.2 = 0 ∧ (g.2.1 + g.2.2) % 8 = 0 ∧
        g.1 = gScale * mask (groupSources ls g) + (if g.2.1 + g.2.2 = 0 then gMarker else 0) ∧
        grpOk ls grp = true := by
  have hmod (n : ℕ) : Nat.land n 7 = n % 8 := land_mod n 3
  have hsum (ls : List (ℕ × ℕ)) : lsumN ls
      (fun w => Bool.rec 0 (Nat.pow 256 w.1)
        (Nat.beq (Nat.mul 8 w.1 + g.2.1) (Nat.mul 8 w.2 + g.2.2))) =
          mask (groupSources ls g) := by
    induction ls with
    | nil => rfl
    | cons w ls ih =>
      change (Bool.rec 0 (Nat.pow 256 w.1) (sameShift g w)) +
          lsumN ls _ = _
      rw [ih]
      cases h : sameShift g w <;> simp [h, mask, groupSources]
  have hm (n : ℕ) : Bool.rec 0 gMarker (Nat.beq n 0) = (if n = 0 then gMarker else 0) := by
    by_cases h : n = 0
    · subst n; rfl
    · have he : Nat.beq n 0 = false := beq_eq_false_iff_ne.2 h
      simp [he, h]
  change andB (Nat.beq (Nat.mul g.2.1 g.2.2) 0)
    (andB (Nat.beq (Nat.land (Nat.add g.2.1 g.2.2) 7) 0)
      (andB (Nat.beq g.1 (Nat.add (Nat.mul gScale
        (lsumN ls fun w => Bool.rec 0 (Nat.pow 256 w.1)
          (Nat.beq (Nat.add (Nat.mul 8 w.1) g.2.1) (Nat.add (Nat.mul 8 w.2) g.2.2))))
        (Bool.rec 0 (Nat.shiftLeft 0xffffff 146) (Nat.beq (Nat.add g.2.1 g.2.2) 0))))
          (grpOk ls grp))) = true ↔ _
  rw [andB_true, andB_true, andB_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, hmod]
  have hh : lsumN ls (fun w => Bool.rec 0 (Nat.pow 256 w.1)
      (Nat.beq (Nat.add (Nat.mul 8 w.1) g.2.1) (Nat.add (Nat.mul 8 w.2) g.2.2))) =
      mask (groupSources ls g) := hsum ls
  rw [hh]
  have hh' : Bool.rec 0 (Nat.shiftLeft 0xffffff 146) (Nat.beq (Nat.add g.2.1 g.2.2) 0) =
      (if g.2.1 + g.2.2 = 0 then gMarker else 0) := hm _
  rw [hh']
  rfl

/-- The group check certifies every group's shifts and packed source mask. -/
theorem grp_spec {ls : List (ℕ × ℕ)} {grp : List Group} (h : grpOk ls grp = true) :
    ∀ g ∈ grp, GroupReady ls g := by
  induction grp with
  | nil => simp
  | cons u grp ih =>
    obtain ⟨hp, hm, hword, ht⟩ := (grpOk_cons ..).1 h
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · have hor := Nat.mul_eq_zero.mp hp
      refine ⟨?_, hor, ?_⟩
      · rcases hor with hh | hh <;> simp_all
      · simpa [zeroShift, Nat.add_eq_zero_iff] using hword
    · exact ih ht g hg

/-- Recovers a source membership digit from the packed group word. -/
theorem group_digit {ls : List (ℕ × ℕ)} {g : Group} (hg : GroupReady ls g)
    (hls : (ls.map Prod.fst).Nodup) (hb : ∀ a ∈ ls.map Prod.fst, a < 14) {a : ℕ} (ha : a < 14) :
    g.1 / 2 ^ (16 + 8 * a) % 256 = 255 * memberBit (groupSources ls g) a := by
  have hsub := groupSources_sublist ls g
  have hn := hls.sublist hsub
  have hr : gMarker = gScale * (256 ^ 14 * gPlace) := by decide +kernel
  rw [hg.word, hr, mask_eq_pack hn (fun a ha => hb a (hsub.subset ha))]
  have he : (2 : ℕ) ^ (16 + 8 * a) = 2 ^ 16 * 256 ^ a := by
    rw [pow_add, pow_mul]
    rfl
  let f (j : Fin 14) := 255 * memberBit (groupSources ls g) j
  let m := if zeroShift g then 255 * gPlace else 0
  have hw : gScale * pack 256 (fun j : Fin 14 => memberBit (groupSources ls g) j) +
      (if zeroShift g = true then gScale * (256 ^ 14 * gPlace) else 0) =
        (pack 256 f + 256 ^ 14 * m) * 2 ^ 16 := by
    have hp : pack 256 f = 255 * pack 256 (fun j : Fin 14 => memberBit (groupSources ls g) j) := by
      simp only [pack, f, Finset.mul_sum, mul_assoc]
    rw [hp]
    unfold m
    split <;> ring
  rw [hw, he, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 16)]
  exact pack_digit_shift (by decide : 0 < 256) f (fun j => by
    have := memberBit_le (groupSources ls g) j
    change 255 * memberBit (groupSources ls g) j < 256
    omega) m ⟨a, ha⟩

/-- The summed group word gives one zero-shift group and the count for each source line. -/
theorem groupWord_spec {ls : List (ℕ × ℕ)} {grp : List Group}
    (hls : (ls.map Prod.fst).Nodup) (hb : ∀ a ∈ ls.map Prod.fst, a < 14)
    (hg : ∀ g ∈ grp, GroupReady ls g) (hlen : grp.length ≤ 60)
    (hs : grpS grp = gScale * mask (ls.map Prod.fst) + gMarker) :
    grp.countP zeroShift = 1 ∧ ∀ a < 14,
      grp.countP (fun g => decide (a ∈ groupSources ls g)) = memberBit (ls.map Prod.fst) a := by
  let f (j : Fin 14) := grp.countP (fun g => decide (j.val ∈ groupSources ls g))
  let f' (j : Fin 14) := memberBit (ls.map Prod.fst) j
  have hbase : 0 < (256 : ℕ) := by decide
  have hfb (j : Fin 14) : f j < 256 := (List.countP_le_length.trans hlen).trans_lt (by decide)
  have hf'b (j : Fin 14) : f' j < 256 := (memberBit_le _ _).trans_lt (by decide)
  have hr : gMarker = gScale * (256 ^ 14 * gPlace) := by decide +kernel
  have he : grpS grp = gScale * (pack 256 f + 256 ^ 14 * (gPlace * grp.countP zeroShift)) := by
    rw [grpS_eq]
    have hlocal (g : Group) (h : g ∈ grp) : g.1 =
        gScale * (pack 256 (fun j : Fin 14 => memberBit (groupSources ls g) j) +
          256 ^ 14 * (gPlace * (if zeroShift g then 1 else 0))) := by
      have hsub := groupSources_sublist ls g
      rw [(hg g h).word, mask_eq_pack (hls.sublist hsub) (fun a ha => hb a (hsub.subset ha)), hr]
      split <;> ring
    rw [List.map_congr_left hlocal, List.sum_map_mul_left]
    simp only [List.sum_map_add, List.sum_map_mul_left, pack_sum, sum_indicator, f]
    have hc (j : Fin 14) :
        (grp.map fun g => memberBit (groupSources ls g) j).sum =
          grp.countP (fun g => decide (j.val ∈ groupSources ls g)) := by
      simpa [memberBit] using sum_indicator grp (fun g => decide (j.val ∈ groupSources ls g))
    simp only [hc]
  rw [he, hr, ← Nat.mul_add, mask_eq_pack hls hb] at hs
  have hword := Nat.eq_of_mul_eq_mul_left (by decide : 0 < gScale) hs
  have hm := congrArg (· / 256 ^ 14) hword
  change (pack 256 f + 256 ^ 14 * (gPlace * grp.countP zeroShift)) / 256 ^ 14 =
    (pack 256 f' + 256 ^ 14 * gPlace) / 256 ^ 14 at hm
  rw [pack_shift hbase f hfb, pack_shift hbase f' hf'b] at hm
  refine ⟨Nat.eq_of_mul_eq_mul_left (by decide : 0 < gPlace) (hm.trans (mul_one _).symm), ?_⟩
  intro a ha
  have hh := congrArg (fun n => n / 256 ^ a % 256) hword
  change (pack 256 f + 256 ^ 14 * (gPlace * grp.countP zeroShift)) / 256 ^ a % 256 =
    (pack 256 f' + 256 ^ 14 * gPlace) / 256 ^ a % 256 at hh
  rw [show a = (⟨a, ha⟩ : Fin 14).val from rfl,
    pack_digit_shift hbase f hfb, pack_digit_shift hbase f' hf'b] at hh
  exact hh

/-- An index is a source of a group if and only if it is the source of a line pair with the shift
of the group. -/
theorem groupSources_mem {ls : List (ℕ × ℕ)} {g : Group} {a : ℕ} :
    a ∈ groupSources ls g ↔ ∃ w ∈ ls, sameShift g w = true ∧ w.1 = a := by
  simp [groupSources, List.mem_map, and_assoc]

/-- If the groups are ready and each line index lies in exactly one group, then `a` is moved to
`b` by the groups if and only if `(a, b)` is a line pair. -/
theorem srcs_mem {ls : List (ℕ × ℕ)} {grp : List Group}
    (hls : (ls.map Prod.fst).Nodup) (hb : ∀ a ∈ ls.map Prod.fst, a < 14)
    (hg : ∀ g ∈ grp, GroupReady ls g)
    (hc : ∀ a < 14, grp.countP (fun g => decide (a ∈ groupSources ls g)) =
      memberBit (ls.map Prod.fst) a) (a b : ℕ) :
    a ∈ srcs grp b ↔ (a, b) ∈ ls := by
  constructor
  · intro ha
    obtain ⟨g, hgm, ha⟩ := List.mem_flatMap.1 ha
    have h := List.mem_filter.1 ha
    have hab : a < 14 := List.mem_range.1 h.1
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hd, hs⟩ := h.2
    rw [group_digit (hg g hgm) hls hb hab] at hd
    have hmem : a ∈ groupSources ls g := by by_contra hn; simp [memberBit, hn] at hd
    obtain ⟨w, hw, hwshift, hwa⟩ := groupSources_mem.1 hmem
    have : 8 * w.1 + g.2.1 = 8 * w.2 + g.2.2 := by simpa [sameShift] using hwshift
    have hw₂ : w.2 = b := by omega
    have : w = (a, b) := Prod.ext hwa hw₂
    exact this ▸ hw
  · intro hab
    have ham : a ∈ ls.map Prod.fst := List.mem_map_of_mem hab
    have ha := hb a ham
    have hex : ∃ g ∈ grp, a ∈ groupSources ls g := by
      have hh := hc a ha
      rw [memberBit, ite_eq_left ham] at hh
      have hh' := List.countP_pos_iff.1 (by omega : 0 < grp.countP
        (fun g => decide (a ∈ groupSources ls g)))
      simpa using hh'
    obtain ⟨g, hgm, hga⟩ := hex
    obtain ⟨w, hw, hws, hwa⟩ := groupSources_mem.1 hga
    have he : w = (a, b) := List.inj_on_of_nodup_map hls hw hab hwa
    subst w
    refine List.mem_flatMap.2 ⟨g, hgm, List.mem_filter.2 ⟨List.mem_range.2 ha, ?_⟩⟩
    rw [group_digit (hg g hgm) hls hb ha]
    simpa [memberBit, hga, sameShift] using hws

/-- The checked group masks use distinct source indices. -/
theorem srcs_nodup {ls : List (ℕ × ℕ)} {grp : List Group}
    (hls : (ls.map Prod.fst).Nodup) (hb : ∀ a ∈ ls.map Prod.fst, a < 14)
    (hg : ∀ g ∈ grp, GroupReady ls g)
    (hc : ∀ a < 14, grp.countP (fun g => decide (a ∈ groupSources ls g)) =
      memberBit (ls.map Prod.fst) a) (b : ℕ) :
    (srcs grp b).Nodup := by
  rw [List.nodup_iff_count_of_mem]
  intro a ha
  have hp := (srcs_mem hls hb hg hc a b).1 ha
  have ham : a ∈ ls.map Prod.fst := List.mem_map_of_mem hp
  have ha14 := hb a ham
  have hrec := List.count_flatMap (x := a)
    (l := grp) (f := fun u => (List.range 14).filter fun a =>
      u.1 / 2 ^ (16 + 8 * a) % 256 == 255 && 8 * a + u.2.1 == 8 * b + u.2.2)
  rw [srcs, hrec]
  have he (g : Group) (hh : g ∈ grp) :
      ((List.range 14).filter fun i =>
        g.1 / 2 ^ (16 + 8 * i) % 256 == 255 && 8 * i + g.2.1 == 8 * b + g.2.2).count a =
          if a ∈ groupSources ls g then 1 else 0 := by
    have hx : (g.1 / 2 ^ (16 + 8 * a) % 256 == 255 && 8 * a + g.2.1 == 8 * b + g.2.2)
        = decide (a ∈ groupSources ls g) := by
      rw [group_digit (hg g hh) hls hb ha14]
      by_cases h : a ∈ groupSources ls g
      · obtain ⟨w, hw, hs, hwa⟩ := groupSources_mem.1 h
        have : w = (a, b) := List.inj_on_of_nodup_map hls hw hp hwa
        subst w
        simpa [memberBit, h, sameShift] using hs
      · simp [memberBit, h]
    by_cases h : a ∈ groupSources ls g
    · rw [ite_eq_left h]
      rw [List.count_filter (a := a) (p := fun i =>
        g.1 / 2 ^ (16 + 8 * i) % 256 == 255 && 8 * i + g.2.1 == 8 * b + g.2.2)
        (hx.trans (decide_eq_true h))]
      exact List.nodup_iff_count_of_mem.1 List.nodup_range a (List.mem_range.2 ha14)
    · rw [ite_eq_right h, List.count_eq_zero]
      simp [hx, h]
  simp only [Function.comp_def]
  have hsum : (grp.map fun g => if a ∈ groupSources ls g then 1 else 0).sum =
      grp.countP (fun g => decide (a ∈ groupSources ls g)) := by
    simpa using sum_indicator grp (fun g => decide (a ∈ groupSources ls g))
  rw [List.map_congr_left he, hsum, hc a ha14]
  simp [memberBit, ham]

end QED.FourLoop.GroupV.Relations.ChangeProof
