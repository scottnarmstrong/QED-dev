/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveImages

/-!
# Move Template Checks

How the packed template checks certify the coefficients for changes of variables.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveRowProof

/-- The signed coefficients attached to the original integral in the template. -/
def ownEnts (gs : List (List LnM)) : List ℤ :=
  ((gs.flatten.filter (·.own)).map fun u => sgn u.neg * u.c)

/-- The terms attached to shifted image integrals by the template. -/
def imageEnts (gs : List (List LnM)) : List Ent :=
  (gs.flatten.filter fun u => !u.own).map fun u => (u.sh, 14, false, sgn u.neg * u.c)

/-- The terms of the polynomial expansion for the change of variables. -/
def expEnts (m : Chg) (w : ℕ) : List Ent :=
  (expn m.fs w).map fun u => ((List.range 14).map fun b => -(dgt (u.1 / 16) b : ℤ), 14, false, u.2)

/-- The integer word containing the constant fields of a template lane. -/
def laneZ (J t : ℕ) (u : LnM) : ℤ :=
  ((digs (2 ^ 14 - 1) 2 + (J + t) * 2 ^ 133 : ℕ) : ℤ) + shB u.sh * 2 ^ 16

/-- The checks on a lane of a packed template. -/
structure LaneOk (w : ℕ) (u : LnM) : Prop where
  len : u.sh.length = 14
  coeff : u.c < 2 ^ 16
  own : u.own = true → u.sh = List.replicate 14 0
  nonpos : ∀ z ∈ u.sh, z ≤ 0
  sum : -u.sh.sum ≤ digSum 14 w

/-- The checks relating the packed segments to their readable template. -/
structure TemplateOk (m : Chg) (w : ℕ) (A B : ℤ) (f₀ gb : ℕ)
    (grp : List Group) (st : ℕ) (gs : List (List LnM)) (S : List Sg) : Prop where
  segs : S = gs.zipIdx.map fun u => encM st (32 * u.2) u.1
  scale : A ≠ 0
  word : w < 16 ^ 14
  order : digSum 14 w ≤ 6
  fam : f₀ < 32
  line : ∀ i < 14, i ∈ m.ls.map Prod.fst → dgt w i = 0
  seg_count : gs.length ≤ 63
  lane_count : ∀ l ∈ gs, l.length ≤ st ∧ l.length ≤ 32
  lanes : ∀ l ∈ gs, ∀ u ∈ l, LaneOk w u
  lane_nonneg : ∀ (g) (hg : g < gs.length) (t) (ht : t < gs[g].length),
    0 ≤ laneZ (32 * g) t gs[g][t]
  gb_eq : gb = rowWord (rawByte gb) f₀ 0
  group : ∀ u ∈ grp, GroupOk u
  stationary_count : (grp.filter stationary).length = 1
  sources : ∀ b < 14, match srcs grp b with
    | [] => rawByte gb b = 6 ∧ b ∉ m.ls.map Prod.snd
    | [a] => rawByte gb b = 0 ∧
        ((a, b) ∈ m.ls ∨
          a ∉ m.ls.map Prod.fst ∧ b ∉ m.ls.map Prod.snd ∧ dgt w a = 0)
    | _ => False
  own_coeff : A * (ownEnts gs).sum = B * (m.D : ℤ) ^ digSum 14 w
  image_coeff : sameL (-A) B (imageEnts gs) (expEnts m w) = true

/-- A successful move check certifies the template and its coefficient identities. -/
theorem move_check {m : Chg} {w : ℕ} {A B : ℤ} {f₀ gb : ℕ} {grp : List Group}
    {st : ℕ} {gs : List (List LnM)} {S : List Sg}
    (h : moveOk m w A B f₀ gb grp st gs S = true) : TemplateOk m w A B f₀ gb grp st gs S := by
  simp only [moveOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hS, hA, hw, hW, hF, hwL, hgs, hls, hnon, hgb, hgbl, hgrp, hcnt, hsrc, hown, him⟩ := h
  refine ⟨hS, hA, hw, hW, hF, ?_, hgs, ?_, ?_, ?_, gb_word hgb hF hgbl, ?_, hcnt, ?_, hown, him⟩
  · intro i hi hil
    have hh := List.all_eq_true.1 hwL i (List.mem_range.2 hi)
    simpa [List.contains_iff_mem, hil] using hh
  · intro l hl
    have hh := List.all_eq_true.1 hls l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hh
    exact ⟨hh.1, hh.2.1⟩
  · intro l hl u hu
    have hlist := List.all_eq_true.1 hls l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hlist
    have hh := List.all_eq_true.1 hlist.2.2 u hu
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hh
    refine ⟨hh.1, hh.2.1, ?_, ?_, hh.2.2.2.2⟩
    · intro ho
      simpa [ho] using hh.2.2.1
    · intro z hz
      exact of_decide_eq_true (List.all_eq_true.1 hh.2.2.2.1 z hz)
  · intro g hg t ht
    have hmg : (gs[g], g) ∈ gs.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hg)
    have hmt : (gs[g][t], t) ∈ gs[g].zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem ht)
    have hh := List.all_eq_true.1 (List.all_eq_true.1 hnon _ hmg) _ hmt
    change decide (0 ≤ laneZ (32 * g) t gs[g][t]) = true at hh
    exact of_decide_eq_true hh
  · intro u hu
    have hh := List.all_eq_true.1 hgrp u hu
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hh
    refine ⟨⟨hh.2.1, hh.2.2.1⟩, ?_, ?_⟩
    · have hsum : (((List.range 14).filter (selected u)).map (fun a => 255 * 2 ^ (16 + 8 * a))).sum
        =
          pack 8 14 (fun a => if selected u a then 255 else 0) * 2 ^ 16 := by
        rw [filter_sum, ← pack_range, ← List.sum_map_mul_right]
        apply congrArg List.sum
        exact List.map_congr_left fun i _ => by
          rw [pow_add]
          split <;> simp [*]
          ac_rfl
      have he := hh.2.2.2.1
      change u.1 = (((List.range 14).filter (selected u)).map (fun a => 255 * 2 ^ (16 + 8 * a))).sum
          +
        (if u.2.1 = 0 ∧ u.2.2 = 0 then (2 ^ 24 - 1) * 2 ^ 146 else 0) at he
      rw [hsum] at he
      refine he.trans ?_
      simp only [rowWord, zero_mul, add_zero, stationary, Bool.and_eq_true, beq_iff_eq, ite_mul]
    · intro a ha hs
      have hsel : u.1 / 2 ^ (16 + 8 * a) % 256 = 255 := by simpa [selected] using hs
      have h := List.all_eq_true.1 hh.2.2.2.2 a (List.mem_range.2 ha)
      simpa [hsel] using h
  · intro b hb
    have hh := List.all_eq_true.1 hsrc b (List.mem_range.2 hb)
    rw [rawByte_eq _ _ hb]
    cases hs : srcs grp b with
    | nil => simpa [hs, List.contains_iff_mem, Bool.and_eq_true] using hh
    | cons a l =>
      cases l with
      | nil =>
        simpa [hs, List.contains_iff_mem, Bool.and_eq_true, Bool.or_eq_true, and_assoc] using hh
      | cons b' l => simp [hs] at hh

/-- The shift, index and dimension flag that identify a linear term. -/
abbrev Key := List ℤ × ℕ × Bool

/-- The key of a linear term. -/
def entKey (u : Ent) : Key := (u.1, u.2.1, u.2.2.1)
/-- The integer coefficient of a linear term. -/
def coeff (u : Ent) : ℤ := u.2.2.2
/-- The sum of coefficients of the terms with the given key. -/
def keyTotal (l : List Ent) (k : Key) : ℤ := total l k.1 k.2.1 k.2.2

private theorem keyTotal_cons (u : Ent) (l : List Ent) (k : Key) :
    keyTotal (u :: l) k = (if entKey u = k then coeff u else 0) + keyTotal l k := by
  have h : ((u.1 == k.1) && (u.2.1 == k.2.1) && (u.2.2.1 == k.2.2)) =
      decide (entKey u = k) := by
    apply Bool.eq_iff_iff.2
    simp [entKey, Prod.ext_iff, and_assoc]
  simp only [keyTotal, total, List.filter_cons, h]
  by_cases hh : entKey u = k <;> simp [coeff, hh]

private theorem sum_key (F : Key → ℂ) (l : List Ent) (s : Finset Key)
    (hs : ∀ u ∈ l, entKey u ∈ s) :
    (l.map fun u => (coeff u : ℂ) * F (entKey u)).sum =
      ∑ k ∈ s, (keyTotal l k : ℂ) * F k := by
  induction l with
  | nil => simp [keyTotal, total]
  | cons u l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))]
    simp only [keyTotal_cons, Int.cast_add, add_mul, sum_add_distrib, Int.cast_ite, Int.cast_zero]
    congr 1
    rw [Finset.sum_eq_single (entKey u)]
    · simp
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb), zero_mul]
    · exact fun h => (h (hs u List.mem_cons_self)).elim

/-- If the test `sameL` passes, then `A` times the value of the first list of terms is `B` times
that of the second. -/
theorem sameL_eval {A B : ℤ} {l m : List Ent} (h : sameL A B l m = true) (F : Key → ℂ) :
    (A : ℂ) * (l.map fun u => (coeff u : ℂ) * F (entKey u)).sum =
      (B : ℂ) * (m.map fun u => (coeff u : ℂ) * F (entKey u)).sum := by
  classical
  let s := ((l ++ m).map entKey).toFinset
  have hs (u) (hu : u ∈ l ++ m) : entKey u ∈ s :=
    List.mem_toFinset.2 (List.mem_map_of_mem hu)
  rw [sum_key F l s (fun u hu => hs u (List.mem_append_left _ hu)),
    sum_key F m s (fun u hu => hs u (List.mem_append_right _ hu)), Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
  have hu' := List.all_eq_true.1 h u hu
  have he : A * keyTotal l (entKey u) = B * keyTotal m (entKey u) := by
    simpa [keyTotal, entKey] using hu'
  rw [← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, he]

end QED.FourLoop.GroupV.Relations.MoveRowProof
