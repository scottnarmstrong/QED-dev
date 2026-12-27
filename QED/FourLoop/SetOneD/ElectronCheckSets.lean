/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronCheck
import Mathlib.Data.List.GetD

/-!
# Checks for a table with any number of parameters

The conditions `Fan.SetsOK` on a table with `N` parameters of lines concern the rays of all proper
and not empty sets of `N + 2` items, and all nested pairs of them. This file has the checks of
`ElectronCheck` for any `N`, radius `p / q` and margin `a / b₀`.

* `triv`, `sgn`, `grp`, `side`: the functions with values that the kernel can evaluate.
* `setsOK_of_checks`: the checks give `Fan.SetsOK`.
* `sign_of_rows`: the masks of the signs may be checked in rows.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast

namespace QED.FourLoop.QuenchedLoop.Electron.Fan.Check

open Electron.Check (mn il exs nest used mn_spec mn_attained maskOf_spec getD_mn il_eq repOK_succ
  ordT_table nest_spec testBit_mask)

/-! ### The checks -/

/-- The margin holds on the ray of the set `b`, and all monomials of the terms that are not flat
have positive order, so that no cancellation is needed. -/
noncomputable def triv (N p q a b₀ : ℕ) (S : Data) (b : ℕ) : Bool :=
  il (bv N b) fun v => il (S.P.map fun p => mn v p) fun oP => il (S.atoms.map fun a => mn v a.1)
    fun oN =>
    let r : Ray := ⟨v, oP, [], oN, [], []⟩
    (tabO S r).strict fun T => S.margOK p q a b₀ r && S.terms.all fun X => r.flat X ||
      is (idot S.nu v - 2 * oP.getD X.u 0) fun p => X.num.all fun m => decide (0 < ordT 0 T p m.2)

/-- The positive and the negative exponent pieces on the ray of the set `b`, as two bit masks. -/
def sgn (N : ℕ) (S : Data) (ex : List (ℕ × ℕ)) (b : ℕ) : ℕ × ℕ := let v := bv N b
  let o := ex.map fun e => mn v (S.p e.1) - mn v (S.p e.2)
  (o.foldr (fun x s => 2 * s + if 0 < x then 1 else 0) 0,
    o.foldr (fun x s => 2 * s + if x < 0 then 1 else 0) 0)

/-- The masks of all pieces on the ray of the set `b`; no digit for the empty and the full set. -/
def sgnT (N : ℕ) (S : Data) (b : ℕ) : ℕ × ℕ :=
  if b == 0 || b + 1 == 2 ^ (N + 2) then (0, 0) else sgn N S (exs S) b

/-- If `b` and `c` are nested, then the terms of each class in `g` are all flat or all not flat on
the ray of `c`, and their first polynomials have the same order there. -/
def grp (N : ℕ) (S : Data) (b : ℕ) (g : List (List ℕ)) (c : ℕ) : Bool :=
  !(Nat.land b c == b || Nat.land b c == c) || c == 0 || c + 1 == 2 ^ (N + 2) ||
    let v := bv N c; let r : Ray := ⟨v, S.P.map fun p => mn v p, [], [], [], []⟩
    g.all fun g => let X := S.tm (g.headD 0); g.all fun i =>
      r.flat (S.tm i) == r.flat X && r.oP.getD (S.tm i).u 0 == r.oP.getD X.u 0

/-- Sizes of all polynomials, the exchange property of the polynomials that no term uses, and the
link between the list `crit` and the tables of its rays: the rays and classes agree, the orders are
the least ones and are attained, and the classes contain each term that is not flat exactly
once. -/
def side (N : ℕ) (S : Data) (rays : List Ray) (crit : List (ℕ × List (List ℕ))) : Bool :=
  let u := used S
  (S.P.all fun p => !p.isEmpty && p.all fun m => m.1.length == N + 1) &&
  ((List.range S.P.length).all fun k => u.contains k || exch N (S.p k)) &&
  ((rays.map fun r => (r.v, r.cls)) == crit.map fun c => (bv N c.1, c.2)) &&
  rays.all fun r => r.ms.all (· != 0) && (r.oP == S.P.map (mn r.v)) &&
    r.cls.flatten.isPerm ((List.range S.terms.length).filter fun i => !r.flat (S.tm i))

/-! ### The rays without cancellation -/

/-- The ray of the set `b` with the least orders; each class is one term that is not flat. -/
def free (N : ℕ) (S : Data) (b : ℕ) : Ray :=
  let r : Ray := ⟨bv N b, S.P.map (mn (bv N b)), [], [], [], []⟩
  ⟨bv N b, S.P.map (mn (bv N b)), S.P.map fun p => (maskOf (bv N b) (mn (bv N b) p) p).getD 0,
    S.atoms.map fun a => mn (bv N b) a.1, (List.range S.atoms.length).map (· + 1),
    ((List.range S.terms.length).filter fun i => !r.flat (S.tm i)).map fun i => [i]⟩

theorem free_rayF (N : ℕ) (S : Data) (b : ℕ) : S.rayF (free N S b) = true := by
  refine Bool.and_eq_true_iff.2 ⟨?_, ?_⟩
  · change masksOK (bv N b) S.P (S.P.map (mn (bv N b)))
      (S.P.map fun p => (maskOf (bv N b) (mn (bv N b) p) p).getD 0) = true
    induction S.P with
    | nil => rfl
    | cons p P ih =>
      obtain ⟨k, h, -⟩ := maskOf_spec (bv N b) _ p (mn_spec (bv N b) p).1
      simp only [List.map_cons, masksOK, ih, h, Option.getD_some, beq_self_eq_true,
        Bool.and_true]
  · change ordsOK (bv N b) S.atoms (S.atoms.map fun a => mn (bv N b) a.1) = true
    induction S.atoms with
    | nil => rfl
    | cons p P ih =>
      simp only [List.map_cons, ordsOK, ih, Bool.and_true, ordOK, List.all_eq_true,
        decide_eq_true_eq]
      exact (mn_spec (bv N b) p.1).1

theorem free_ms (N : ℕ) (S : Data) (b : ℕ) (h : ∀ p ∈ S.P, p ≠ []) : 0 ∉ (free N S b).ms := by
  intro h0
  obtain ⟨p, hp, e⟩ := List.mem_map.1 h0
  obtain ⟨k, h1, h2⟩ := maskOf_spec (bv N b) _ p (mn_spec (bv N b) p).1
  rw [h1] at e
  exact h2 (mn_attained _ (h p hp)) e

theorem free_cls (N : ℕ) (S : Data) (b : ℕ) : (free N S b).cls.flatten =
    (List.range S.terms.length).filter fun i => !(free N S b).flat (S.tm i) :=
  (List.flatMap_def ..).symm.trans (List.flatMap_singleton' _)

theorem free_of_triv {N p q a b₀ : ℕ} {S : Data} (hw : S.wfOK (N + 1) = true)
    {b : ℕ} (h : triv N p q a b₀ S b = true) :
    S.rayV (free N S b) = true ∧ S.margOK p q a b₀ (free N S b) = true := by
  simp only [triv, il_eq, Tab.strict_eq, is_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : ∀ X ∈ S.terms, (free N S b).flat X = true ∨
      ∀ m ∈ X.num, 0 < S.oM (free N S b) X m.2 := by
    intro X hX
    refine (Bool.or_eq_true_iff.1 (List.all_eq_true.1 h2 X hX)).imp id fun h m hm => ?_
    have h4 := of_decide_eq_true (List.all_eq_true.1 h m hm)
    simp only [Data.wfOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    refine h4.trans_eq ((ordT_table (r := free N S b) X m.2
      ((hw.2 X hX).2 m hm)))
  refine ⟨?_, h1⟩
  simp only [Data.rayV, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨fun X hX => (h3 X hX).imp id fun h m hm => (h m hm).le, ?_⟩, ?_⟩, ?_⟩
  · simp [free]
  · have := repOK_succ S (free N S b) S.atoms.length 0
    rwa [← List.range_eq_range'] at this
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hi, hf⟩ := List.mem_filter.1 hi
    have hi : i < S.terms.length := List.mem_range.1 hi
    have hX : S.tm i ∈ S.terms := by
      rw [Data.tm, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hf : (free N S b).flat (S.tm i) = false := by
      rw [Bool.not_eq_true'] at hf; exact hf
    rcases h3 _ hX with h | h
    · rw [hf] at h; cases h
    · refine Bool.or_eq_true_iff.2 (.inl ?_)
      simp only [List.all_cons, List.all_nil, Bool.and_true, List.isEmpty_iff, Data.crit,
        List.filter_eq_nil_iff, beq_iff_eq]
      intro m hm e
      have := h m hm
      omega

/-! ### The signs of the exponent pieces -/

/-- If the masks of `b` and `c` have no common digit, then no piece has both signs. -/
theorem piece_sign {N : ℕ} {S : Data} {b c : ℕ}
    (h1 : (sgn N S (exs S) b).1 &&& (sgn N S (exs S) c).2 = 0)
    (h2 : (sgn N S (exs S) b).2 &&& (sgn N S (exs S) c).1 = 0) {e : ℕ × ℕ} (he : e ∈ exs S) :
    0 ≤ (mn (bv N b) (S.p e.1) - mn (bv N b) (S.p e.2)) *
      (mn (bv N c) (S.p e.1) - mn (bv N c) (S.p e.2)) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have no : ∀ x y : ℕ, x &&& y = 0 → x.testBit i = true → y.testBit i = true → False := by
    intro x y h hx hy
    have := congrArg (Nat.testBit · i) h
    simp [Nat.testBit_and, hx, hy] at this
  by_contra hn
  rcases mul_neg_iff.1 (not_le.1 hn) with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact no _ _ h1 (testBit_mask (p := (0 < ·)) _ i (by simpa using hi) (by simpa using h))
      (testBit_mask (p := (· < 0)) _ i (by simpa using hi) (by simpa using h'))
  · exact no _ _ h2 (testBit_mask (p := (· < 0)) _ i (by simpa using hi) (by simpa using h))
      (testBit_mask (p := (0 < ·)) _ i (by simpa using hi) (by simpa using h'))

/-! ### All rays -/

/-- The ray of the set `b`: the table in `rays` if `b` is in the list `crit`. -/
def rayOf (N : ℕ) (S : Data) (rays : List Ray) (crit : List (ℕ × List (List ℕ))) (b : ℕ) : Ray :=
  match (crit.zip rays).find? fun x => x.1.1 == b with
  | some x => x.2
  | none => free N S b

theorem zip_spec {g : ℕ → List ℤ} {rays : List Ray}
    {crit : List (ℕ × List (List ℕ))}
    (h : (rays.map fun r => (r.v, r.cls)) = crit.map fun c => (g c.1, c.2)) :
    (∀ x ∈ crit.zip rays, x.2.v = g x.1.1 ∧ x.2.cls = x.1.2) ∧
      ∀ c ∈ crit, ∃ r, (c, r) ∈ crit.zip rays := by
  induction crit generalizing rays with
  | nil => simp
  | cons c crit ih =>
    cases rays with
    | nil => simp at h
    | cons r rays =>
      rw [List.map_cons, List.map_cons, List.cons_eq_cons, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := ih h.2
      rw [List.zip_cons_cons]
      refine ⟨fun x hx => ?_, fun d hd => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        exacts [h.1, h1 x hx]
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨r, List.mem_cons_self⟩
        · obtain ⟨r', h3⟩ := h2 d hd
          exact ⟨r', List.mem_cons_of_mem _ h3⟩

/-- **The checks of a table give all conditions on its rays.** The list `rays` contains the tables
of the rays that need a cancellation, and `crit` contains their sets and classes in the same
order. The rays of the sets that are not in `crit` are checked in `n` blocks of `w` sets. -/
theorem setsOK_of_checks {N p q a b₀ : ℕ} {S : Data} {rays : List Ray}
    {crit : List (ℕ × List (List ℕ))} (w n : ℕ) (hwn : w * n = 2 ^ (N + 2))
    (hwf : S.wfOK (N + 1) = true)
    (hexch : ((used S).dedup.all fun k => exch N (S.p k)) = true)
    (hside : side N S rays crit = true)
    (hcrit : (rays.all fun r => S.rayF r && rayVF S r && S.margOK p q a b₀ r) = true)
    (hall : ∀ i < n, ((List.range w).all fun k => (crit.any fun c => c.1 == w * i + k) ||
      w * i + k == 0 || w * i + k + 1 == 2 ^ (N + 2) || triv N p q a b₀ S (w * i + k)) = true)
    (hgrp : (crit.all fun c => (List.range (2 ^ (N + 2))).all (grp N S c.1 c.2)) = true)
    (hsgn : nest (Tab.of ((List.range (2 ^ (N + 2))).map (sgnT N S))) (N + 2) 0 0 = true) :
    SetsOK N p q a b₀ S (rayOf N S rays crit) := by
  simp only [side, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    List.mem_range, List.isPerm_iff, bne_iff_ne] at hside
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hside
  obtain ⟨z1, z2⟩ := zip_spec s3
  have hP : ∀ p ∈ S.P, p ≠ [] := fun p hp e => by have := (s1 p hp).1; simp [e] at this
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at hwn
    exact (Nat.two_pow_pos (N + 2)).ne hwn
  -- the two kinds of rays
  have kind : ∀ b, 0 < b → b + 1 < 2 ^ (N + 2) →
      (∃ x ∈ crit.zip rays, x.1.1 = b ∧ rayOf N S rays crit b = x.2) ∨
        rayOf N S rays crit b = free N S b ∧ triv N p q a b₀ S b = true := by
    intro b h0 h1
    rcases hf : (crit.zip rays).find? fun x => x.1.1 == b with _ | x
    · refine .inr ⟨by rw [rayOf, hf], ?_⟩
      have h2 := List.all_eq_true.1 (hall (b / w) (Nat.div_lt_of_lt_mul (by omega))) (b % w)
        (List.mem_range.2 (Nat.mod_lt _ hw0))
      rw [Nat.div_add_mod] at h2
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h2
      rcases h2 with ((⟨c, hc, e⟩ | h2) | h2) | h2
      · obtain ⟨r, hr⟩ := z2 c hc
        have := List.find?_eq_none.1 hf _ hr
        simp [e] at this
      · omega
      · omega
      · exact h2
    · exact .inl ⟨x, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf,
        by rw [rayOf, hf]⟩
  have oP : ∀ b, 0 < b → b + 1 < 2 ^ (N + 2) →
      (rayOf N S rays crit b).oP = S.P.map (mn (bv N b)) := by
    intro b h0 h1
    rcases kind b h0 h1 with ⟨x, hx, rfl, e⟩ | ⟨e, -⟩
    · rw [e, (s4 _ (List.of_mem_zip hx).2).1.2, (z1 x hx).1]
    · rw [e]; rfl
  have flat : ∀ b, 0 < b → b + 1 < 2 ^ (N + 2) → ∀ X, (rayOf N S rays crit b).flat X =
      (⟨bv N b, S.P.map fun p => mn (bv N b) p, [], [], [], []⟩ : Ray).flat X := by
    intro b h0 h1 X
    simp only [Ray.flat, Ray.pc, oP b h0 h1]
    rfl
  refine ⟨hwf, fun p hp => ⟨hP p hp, (s1 p hp).2, ?_⟩, fun b h0 h1 => ?_, fun b h0 h1 => ?_, ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have e : S.p k = S.P[k] := List.getD_eq_getElem _ _ hk
    rcases s2 k hk with h | h
    · exact e ▸ List.all_eq_true.1 hexch k (List.mem_dedup.2 (List.contains_iff_mem.1 h))
    · exact e ▸ h
  · rcases kind b h0 h1 with ⟨x, hx, rfl, e⟩ | ⟨e, ht⟩ <;> rw [e]
    · have hr := (List.of_mem_zip hx).2
      have h := List.all_eq_true.1 hcrit _ hr
      simp only [Bool.and_eq_true] at h
      exact ⟨(z1 x hx).1, h.1.1, rayV_of_rayVF h.1.2, h.2, fun h => (s4 _ hr).1.1 0 h rfl⟩
    · obtain ⟨h2, h3⟩ := free_of_triv hwf ht
      exact ⟨rfl, free_rayF N S b, h2, h3, free_ms N S b hP⟩
  · rcases kind b h0 h1 with ⟨x, hx, rfl, e⟩ | ⟨e, -⟩ <;> rw [e]
    · exact (s4 _ (List.of_mem_zip hx).2).2
    · exact .of_eq (free_cls N S b)
  · -- signs
    have key : ∀ b c, 0 < b → b + 1 < 2 ^ (N + 2) → 0 < c → c + 1 < 2 ^ (N + 2) →
        b &&& c = b → ∀ e ∈ exs S,
        0 ≤ (mn (bv N b) (S.p e.1) - mn (bv N b) (S.p e.2)) *
          (mn (bv N c) (S.p e.1) - mn (bv N c) (S.p e.2)) := by
      intro b c b0 b1 c0 c1 hbc e he
      have h := nest_spec _ (N + 2) 0 0 hsgn b c hbc (Nat.div_eq_of_lt (by omega))
        (Nat.div_eq_of_lt (by omega))
      have g : ∀ b, 0 < b → b + 1 < 2 ^ (N + 2) →
          ((List.range (2 ^ (N + 2))).map (sgnT N S)).getD b (0, 0) =
          sgn N S (exs S) b := by
        intro b b0 b1
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega),
          List.getElem_map, List.getElem_range, sgnT, ite_eq_right]
        simp only [Bool.or_eq_true, beq_iff_eq]; omega
      rw [Tab.get_of, Tab.get_of, g b b0 b1, g c c0 c1] at h
      exact piece_sign h.1 h.2 he
    intro b c b0 b1 c0 c1 hbc X hX e he
    have he' : e ∈ exs S := List.mem_dedup.2 (List.mem_flatMap.2 ⟨X, hX, he⟩)
    simp only [Ray.pc, oP b b0 b1, oP c c0 c1, getD_mn]
    rcases hbc with h | h
    · exact key b c b0 b1 c0 c1 h e he'
    · rw [mul_comm]
      exact key c b c0 c1 b0 b1 ((Nat.and_comm c b).trans h) e he'
  · -- classes
    intro b c b0 b1 c0 c1 hbc g hg i hi j hj
    rcases kind b b0 b1 with ⟨x, hx, rfl, e⟩ | ⟨e, -⟩ <;> rw [e] at hg
    · rw [(z1 x hx).2] at hg
      have h := List.all_eq_true.1 (List.all_eq_true.1 hgrp _ (List.of_mem_zip hx).1) c
        (List.mem_range.2 (by omega))
      simp only [grp, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_iff_eq,
        beq_eq_false_iff_ne, List.all_eq_true, Bool.and_eq_true] at h
      rcases h with ((h | h) | h) | h
      · exact (hbc.elim h.1 h.2).elim
      · omega
      · omega
      · have h3 := h g hg i hi
        have h4 := h g hg j hj
        simp only [flat c c0 c1, oP c c0 c1]
        exact ⟨h3.1.trans h4.1.symm, h3.2.trans h4.2.symm⟩
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
      rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj]
      exact ⟨rfl, rfl⟩

/-! ### The signs in rows -/

/-- The table of the masks may be given in `n` rows of `w` entries that are checked one by one. -/
theorem sign_of_rows {N w n : ℕ} (hwn : w * n = 2 ^ (N + 2)) {S : Data}
    (rows : List (List (ℕ × ℕ))) (hl : rows.length = n)
    (h : ∀ i < n, ((List.range w).map fun k => sgnT N S (w * i + k)) = rows.getD i [])
    (hn : nest (Tab.of rows.flatten) (N + 2) 0 0 = true) :
    nest (Tab.of ((List.range (2 ^ (N + 2))).map (sgnT N S))) (N + 2) 0 0 = true := by
  have key : ∀ m ≤ n, (List.range (w * m)).map (sgnT N S) = (rows.take m).flatten := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hm' : m < rows.length := hl ▸ hm
      rw [Nat.mul_succ, List.range_add, List.map_append, ih (Nat.le_of_succ_le hm), List.map_map,
        List.take_succ_eq_append_getElem hm', List.flatten_append, List.flatten_singleton,
        ← List.getD_eq_getElem _ [] hm', ← h m hm]
      rfl
  rw [← hwn, key n le_rfl, ← hl, List.take_length]
  exact hn

end QED.FourLoop.QuenchedLoop.Electron.Fan.Check
