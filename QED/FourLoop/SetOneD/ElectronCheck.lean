/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronFan
public import QED.ThreeLoopE.SetEThmRFastV
import Mathlib.Data.List.GetD

/-!
# Checks for a table on the rays of all sets

The conditions `BraidOK` on a table concern the rays of all 1022 proper and not empty sets of ten
items, and all nested pairs of them. This file has functions with values in `Bool` that the kernel
can evaluate, and proves that they imply `BraidOK`.

* `triv`: on the ray of a set all terms are flat or have positive orders. For such a set the ray
  `free` is computed from the table, and each of its classes is one term.
* `rayVF`, for the other sets: their rays are given as tables in a list `rays`, and `crit` is the
  list of these sets with their classes.
* `nest`: the signs of the pieces of the exponents on nested sets.
* `grp`: the classes of the sets in `crit` on all nested sets.
* `side`: sizes of the polynomials, and the link between `crit` and `rays`.
* `braidOK_of_checks`: the checks give `BraidOK`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast

namespace QED.FourLoop.QuenchedLoop.Electron

namespace Check

/-! ### The checks -/

/-- The least order of a monomial of `p` on the ray `v`; `0` for the empty polynomial. -/
def mn (v : List ℤ) (p : Poly) : ℤ := match p with
  | [] => 0
  | m :: p => p.foldl (fun s m => min s (idot m.1 v)) (idot m.1 v)

/-- Apply `f` to a list whose entries are evaluated. -/
noncomputable def il {β : Type} (l : List ℤ) (f : List ℤ → β) : β := match l with
  | [] => f []
  | a :: l => is a fun a => il l fun l => f (a :: l)

/-- The margin holds on the ray of the set `b`, and all monomials of the terms that are not flat
have positive order, so that no cancellation is needed. -/
noncomputable def triv (S : Data) (b : ℕ) : Bool :=
  il (bv b) fun v => il (S.P.map fun p => mn v p) fun oP => il (S.atoms.map fun a => mn v a.1)
    fun oN =>
    let r : Ray := ⟨v, oP, [], oN, [], []⟩
    (tabO S r).strict fun T => S.margOK 1 6 1 34 r && S.terms.all fun X => r.flat X ||
      is (idot S.nu v - 2 * oP.getD X.u 0) fun p => X.num.all fun m => decide (0 < ordT 0 T p m.2)

/-- The positive and the negative exponent pieces on the ray of the set `b`, as two bit masks. -/
def sgn (S : Data) (ex : List (ℕ × ℕ)) (b : ℕ) : ℕ × ℕ := let v := bv b
  let o := ex.map fun e => mn v (S.p e.1) - mn v (S.p e.2)
  (o.foldr (fun x s => 2 * s + if 0 < x then 1 else 0) 0,
    o.foldr (fun x s => 2 * s + if x < 0 then 1 else 0) 0)

/-- All exponent pieces of a table. -/
def exs (S : Data) : List (ℕ × ℕ) := (S.terms.flatMap fun X => X.ex).dedup

/-- No exponent piece has both signs on two nested sets, for all sets whose digits above the lowest
`n` are those of `b` and of `c`. -/
noncomputable def nest (T : Tab (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, b, c => let x := T.get (0, 0) b; let y := T.get (0, 0) c
    Nat.beq (Nat.land x.1 y.2) 0 && Nat.beq (Nat.land x.2 y.1) 0
  | n + 1, b, c => nest T n (2 * b) (2 * c) && nest T n (2 * b) (2 * c + 1) &&
    nest T n (2 * b + 1) (2 * c + 1)

/-- If `b` and `c` are nested, then the terms of each class in `g` are all flat or all not flat on
the ray of `c`, and their first polynomials have the same order there. -/
def grp (S : Data) (b : ℕ) (g : List (List ℕ)) (c : ℕ) : Bool :=
  !(Nat.land b c == b || Nat.land b c == c) || c == 0 || c == 1023 ||
    let v := bv c; let r : Ray := ⟨v, S.P.map fun p => mn v p, [], [], [], []⟩
    g.all fun g => let X := S.tm (g.headD 0); g.all fun i =>
      r.flat (S.tm i) == r.flat X && r.oP.getD (S.tm i).u 0 == r.oP.getD X.u 0

/-- The numbers of the polynomials that occur in a term or as the denominator of an atom. -/
def used (S : Data) : List ℕ :=
  (S.terms.flatMap fun X => X.u :: X.ex.flatMap fun e => [e.1, e.2]) ++ S.atoms.map Prod.snd

/-- What the other checks leave open: sizes of all polynomials, the exchange property of the
polynomials that no term uses, and the link between the list `crit` and the tables of its rays:
the rays and classes agree, the orders are the least ones and are attained, and the classes contain
each term that is not flat exactly once. -/
def side (S : Data) (rays : List Ray) (crit : List (ℕ × List (List ℕ))) : Bool :=
  let u := used S
  (S.P.all fun p => !p.isEmpty && p.all fun m => m.1.length == 9) &&
  ((List.range S.P.length).all fun k => u.contains k || exch (S.p k)) &&
  ((rays.map fun r => (r.v, r.cls)) == crit.map fun c => (bv c.1, c.2)) &&
  rays.all fun r => r.ms.all (· != 0) && (r.oP == S.P.map (mn r.v)) &&
    r.cls.flatten.isPerm ((List.range S.terms.length).filter fun i => !r.flat (S.tm i))

/-! ### The least order -/

theorem mn_spec (v : List ℤ) (p : Poly) : (∀ m ∈ p, mn v p ≤ idot m.1 v) ∧
    (p ≠ [] → ∃ m ∈ p, idot m.1 v = mn v p) := by
  have key : ∀ (p : Poly) (a : ℤ),
      (p.foldl (fun s m => min s (idot m.1 v)) a ≤ a ∧
        ∀ m ∈ p, p.foldl (fun s m => min s (idot m.1 v)) a ≤ idot m.1 v) ∧
      (p.foldl (fun s m => min s (idot m.1 v)) a = a ∨
        ∃ m ∈ p, idot m.1 v = p.foldl (fun s m => min s (idot m.1 v)) a) := by
    intro p
    induction p with
    | nil => simp
    | cons m p ih =>
      intro a
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih (min a (idot m.1 v))
      rw [List.foldl_cons]
      refine ⟨⟨h1.trans (min_le_left _ _), fun q hq => ?_⟩, ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        exacts [h1.trans (min_le_right _ _), h2 q hq]
      · rcases h3 with h3 | ⟨q, hq, h3⟩
        · rcases min_choice a (idot m.1 v) with h | h
          · exact .inl (h3.trans h)
          · exact .inr ⟨m, List.mem_cons_self, (h3.trans h).symm⟩
        · exact .inr ⟨q, List.mem_cons_of_mem _ hq, h3⟩
  cases p with
  | nil => simp
  | cons m p =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := key p (idot m.1 v)
    refine ⟨fun q hq => ?_, fun _ => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      exacts [h1, h2 q hq]
    · rcases h3 with h3 | ⟨q, hq, h3⟩
      exacts [⟨m, List.mem_cons_self, h3.symm⟩, ⟨q, List.mem_cons_of_mem _ hq, h3⟩]

/-- **The least order is attained.** -/
theorem mn_attained (v : List ℤ) {p : Poly} (h : p ≠ []) : ∃ m ∈ p, idot m.1 v = mn v p :=
  (mn_spec v p).2 h

/-- The mask of a lower bound exists, and it is not `0` if the bound is attained. -/
theorem maskOf_spec (v : List ℤ) (o : ℤ) (p : Poly) (h : ∀ m ∈ p, o ≤ idot m.1 v) :
    ∃ k, maskOf v o p = some k ∧ ((∃ m ∈ p, idot m.1 v = o) → k ≠ 0) := by
  induction p with
  | nil => exact ⟨0, rfl, by simp⟩
  | cons m p ih =>
    obtain ⟨k, h1, h2⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    by_cases hm : idot m.1 v = o
    · exact ⟨2 * k + 1, by simp [maskOf, h1, hm], fun _ => by omega⟩
    · have h3 : o < idot m.1 v := lt_of_le_of_ne (h m List.mem_cons_self) (Ne.symm hm)
      refine ⟨2 * k, by simp [maskOf, h1, hm, h3], fun ⟨q, hq, e⟩ => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact (hm e).elim
      · have := h2 ⟨q, hq, e⟩; omega

theorem getD_mn (S : Data) (v : List ℤ) (k : ℕ) :
    (S.P.map (mn v)).getD k 0 = mn v (S.p k) := by
  simp only [Data.p, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases S.P[k]? <;> rfl

/-! ### The rays without cancellation -/

theorem il_eq {β : Type} (l : List ℤ) : ∀ f : List ℤ → β, il l f = f l := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih => exact fun f => by rw [il, is_eq, ih]

/-- The ray of the set `b` with the least orders; each class is one term that is not flat. -/
def free (S : Data) (b : ℕ) : Ray :=
  let r : Ray := ⟨bv b, S.P.map (mn (bv b)), [], [], [], []⟩
  ⟨bv b, S.P.map (mn (bv b)), S.P.map fun p => (maskOf (bv b) (mn (bv b) p) p).getD 0,
    S.atoms.map fun a => mn (bv b) a.1, (List.range S.atoms.length).map (· + 1),
    ((List.range S.terms.length).filter fun i => !r.flat (S.tm i)).map fun i => [i]⟩

theorem free_rayF (S : Data) (b : ℕ) : S.rayF (free S b) = true := by
  refine Bool.and_eq_true_iff.2 ⟨?_, ?_⟩
  · change masksOK (bv b) S.P (S.P.map (mn (bv b)))
      (S.P.map fun p => (maskOf (bv b) (mn (bv b) p) p).getD 0) = true
    induction S.P with
    | nil => rfl
    | cons p P ih =>
      obtain ⟨k, h, -⟩ := maskOf_spec (bv b) _ p (mn_spec (bv b) p).1
      simp only [List.map_cons, masksOK, ih, h, Option.getD_some, beq_self_eq_true,
        Bool.and_true]
  · change ordsOK (bv b) S.atoms (S.atoms.map fun a => mn (bv b) a.1) = true
    induction S.atoms with
    | nil => rfl
    | cons p P ih =>
      simp only [List.map_cons, ordsOK, ih, Bool.and_true, ordOK, List.all_eq_true,
        decide_eq_true_eq]
      exact (mn_spec (bv b) p.1).1

theorem free_ms (S : Data) (b : ℕ) (h : ∀ p ∈ S.P, p ≠ []) : 0 ∉ (free S b).ms := by
  intro h0
  obtain ⟨p, hp, e⟩ := List.mem_map.1 h0
  obtain ⟨k, h1, h2⟩ := maskOf_spec (bv b) _ p (mn_spec (bv b) p).1
  rw [h1] at e
  exact h2 (mn_attained _ (h p hp)) e

theorem free_cls (S : Data) (b : ℕ) : (free S b).cls.flatten =
    (List.range S.terms.length).filter fun i => !(free S b).flat (S.tm i) :=
  (List.flatMap_def ..).symm.trans (List.flatMap_singleton' _)

theorem repOK_succ (S : Data) (r : Ray) (n : ℕ) : ∀ a,
    S.repOK r a ((List.range' a n).map (· + 1)) = true := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro a
    rw [List.range'_succ, List.map_cons, Data.repOK, ih, beq_self_eq_true]; rfl

theorem ordT_table {S : Data} {r : Ray} (X : Term)
    (m : List (ℕ × ℕ)) (hm : ∀ p ∈ m, p.1 < S.atoms.length) :
    ordT 0 (tabO S r) (idot S.nu r.v - 2 * r.oP.getD X.u 0) m = S.oM r X m := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    have h1 : Tab.get 0 (tabO S r) p.1 = S.oA r p.1 := by
      rw [tabO, Tab.get_of, List.getD_eq_getElem _ _ (by simpa using hm p List.mem_cons_self)]
      simp
    change (p.2 : ℤ) * Tab.get 0 (tabO S r) p.1 + ordT 0 (tabO S r) _ m =
      (p.2 : ℤ) * S.oA r p.1 + S.oM r X m
    rw [ih fun q hq => hm q (List.mem_cons_of_mem _ hq), h1]

theorem free_of_triv {S : Data} (hw : S.wfOK 9 = true) {b : ℕ} (h : triv S b = true) :
    S.rayV (free S b) = true ∧ S.margOK 1 6 1 34 (free S b) = true := by
  simp only [triv, il_eq, Tab.strict_eq, is_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : ∀ X ∈ S.terms, (free S b).flat X = true ∨
      ∀ m ∈ X.num, 0 < S.oM (free S b) X m.2 := by
    intro X hX
    refine (Bool.or_eq_true_iff.1 (List.all_eq_true.1 h2 X hX)).imp id fun h m hm => ?_
    have h4 := of_decide_eq_true (List.all_eq_true.1 h m hm)
    simp only [Data.wfOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    refine h4.trans_eq ((ordT_table (r := free S b) X m.2
      ((hw.2 X hX).2 m hm)))
  refine ⟨?_, h1⟩
  simp only [Data.rayV, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨fun X hX => (h3 X hX).imp id fun h m hm => (h m hm).le, ?_⟩, ?_⟩, ?_⟩
  · simp [free]
  · have := repOK_succ S (free S b) S.atoms.length 0
    rwa [← List.range_eq_range'] at this
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hi, hf⟩ := List.mem_filter.1 hi
    have hi : i < S.terms.length := List.mem_range.1 hi
    have hX : S.tm i ∈ S.terms := by
      rw [Data.tm, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hf : (free S b).flat (S.tm i) = false := by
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

theorem nest_spec (T : Tab (ℕ × ℕ)) (n : ℕ) : ∀ b c, nest T n b c = true →
    ∀ x y : ℕ, x &&& y = x → x / 2 ^ n = b → y / 2 ^ n = c →
      (T.get (0, 0) x).1 &&& (T.get (0, 0) y).2 = 0 ∧
        (T.get (0, 0) x).2 &&& (T.get (0, 0) y).1 = 0 := by
  induction n with
  | zero =>
    intro b c h x y _ hx hy
    rw [pow_zero, Nat.div_one] at hx hy
    subst hx hy
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
  | succ n ih =>
    intro b c h x y hxy hx hy
    simp only [nest, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hx' : x / 2 ^ n / 2 = b := by rw [Nat.div_div_eq_div_mul, ← pow_succ, hx]
    have hy' : y / 2 ^ n / 2 = c := by rw [Nat.div_div_eq_div_mul, ← pow_succ, hy]
    have hb : (x / 2 ^ n) % 2 = 1 → (y / 2 ^ n) % 2 = 1 := by
      have e : (x &&& y).testBit n = x.testBit n := by rw [hxy]
      rw [Nat.testBit_and] at e
      simp only [Nat.testBit_eq_decide_div_mod_eq] at e
      intro h; simpa [h] using e
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with a | a
    · rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ n) with a' | a'
      · exact ih _ _ h1 x y hxy (by omega) (by omega)
      · exact ih _ _ h2 x y hxy (by omega) (by omega)
    · have a' := hb a
      exact ih _ _ h3 x y hxy (by omega) (by omega)

theorem testBit_mask {p : ℤ → Prop} [DecidablePred p] (o : List ℤ) : ∀ i, (hi : i < o.length) →
    p o[i] → (o.foldr (fun x s => 2 * s + if p x then 1 else 0) 0).testBit i = true := by
  induction o with
  | nil => exact fun i hi => (Nat.not_lt_zero _ hi).elim
  | cons a o ih =>
    intro i hi h
    rw [List.foldr_cons]
    cases i with
    | zero => rw [List.getElem_cons_zero] at h; rw [ite_eq_left h, Nat.testBit_zero]; simp
    | succ i =>
      rw [List.getElem_cons_succ] at h
      rw [Nat.testBit_succ, ← ih i (Nat.lt_of_succ_lt_succ hi) h]
      congr 1
      split <;> omega

/-- If the masks of `b` and `c` have no common digit, then no piece has both signs. -/
theorem piece_sign {S : Data} {b c : ℕ}
    (h1 : (sgn S (exs S) b).1 &&& (sgn S (exs S) c).2 = 0)
    (h2 : (sgn S (exs S) b).2 &&& (sgn S (exs S) c).1 = 0) {e : ℕ × ℕ} (he : e ∈ exs S) :
    0 ≤ (mn (bv b) (S.p e.1) - mn (bv b) (S.p e.2)) *
      (mn (bv c) (S.p e.1) - mn (bv c) (S.p e.2)) := by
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
def rayOf (S : Data) (rays : List Ray) (crit : List (ℕ × List (List ℕ))) (b : ℕ) : Ray :=
  match (crit.zip rays).find? fun x => x.1.1 == b with
  | some x => x.2
  | none => free S b

theorem zip_spec {rays : List Ray} {crit : List (ℕ × List (List ℕ))}
    (h : (rays.map fun r => (r.v, r.cls)) = crit.map fun c => (bv c.1, c.2)) :
    (∀ x ∈ crit.zip rays, x.2.v = bv x.1.1 ∧ x.2.cls = x.1.2) ∧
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
order. -/
theorem braidOK_of_checks {S : Data} {rays : List Ray} {crit : List (ℕ × List (List ℕ))}
    (hwf : S.wfOK 9 = true)
    (hexch : ((used S).dedup.all fun k => exch (S.p k)) = true)
    (hside : side S rays crit = true)
    (hcrit : (rays.all fun r => S.rayF r && rayVF S r && S.margOK 1 6 1 34 r) = true)
    (hall : ∀ i < 16, ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * i + k) ||
      64 * i + k == 0 || 64 * i + k == 1023 || triv S (64 * i + k)) = true)
    (hgrp : (crit.all fun c => (List.range 1023).all (grp S c.1 c.2)) = true)
    (hsgn : (let T := Tab.of ((List.range 1024).map fun b =>
      if b == 0 || b == 1023 then (0, 0) else sgn S (exs S) b); nest T 10 0 0) = true) :
    BraidOK S (rayOf S rays crit) := by
  simp only [side, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    List.mem_range, List.isPerm_iff, bne_iff_ne] at hside
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hside
  obtain ⟨z1, z2⟩ := zip_spec s3
  have hP : ∀ p ∈ S.P, p ≠ [] := fun p hp e => by have := (s1 p hp).1; simp [e] at this
  -- the two kinds of rays
  have kind : ∀ b, 0 < b → b < 1023 →
      (∃ x ∈ crit.zip rays, x.1.1 = b ∧ rayOf S rays crit b = x.2) ∨
        rayOf S rays crit b = free S b ∧ triv S b = true := by
    intro b h0 h1
    rcases hf : (crit.zip rays).find? fun x => x.1.1 == b with _ | x
    · refine .inr ⟨by rw [rayOf, hf], ?_⟩
      have h2 := List.all_eq_true.1 (hall (b / 64) (by omega)) (b % 64)
        (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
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
  have oP : ∀ b, 0 < b → b < 1023 → (rayOf S rays crit b).oP = S.P.map (mn (bv b)) := by
    intro b h0 h1
    rcases kind b h0 h1 with ⟨x, hx, rfl, e⟩ | ⟨e, -⟩
    · rw [e, (s4 _ (List.of_mem_zip hx).2).1.2, (z1 x hx).1]
    · rw [e]; rfl
  have flat : ∀ b, 0 < b → b < 1023 → ∀ X, (rayOf S rays crit b).flat X =
      (⟨bv b, S.P.map fun p => mn (bv b) p, [], [], [], []⟩ : Ray).flat X := by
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
      exact ⟨rfl, free_rayF S b, h2, h3, free_ms S b hP⟩
  · rcases kind b h0 h1 with ⟨x, hx, rfl, e⟩ | ⟨e, -⟩ <;> rw [e]
    · exact (s4 _ (List.of_mem_zip hx).2).2
    · exact .of_eq (free_cls S b)
  · -- signs
    have key : ∀ b c, 0 < b → b < 1023 → 0 < c → c < 1023 → b &&& c = b → ∀ e ∈ exs S,
        0 ≤ (mn (bv b) (S.p e.1) - mn (bv b) (S.p e.2)) *
          (mn (bv c) (S.p e.1) - mn (bv c) (S.p e.2)) := by
      intro b c b0 b1 c0 c1 hbc e he
      have h := nest_spec _ 10 0 0 hsgn b c hbc (Nat.div_eq_of_lt (by omega))
        (Nat.div_eq_of_lt (by omega))
      have g : ∀ b, 0 < b → b < 1023 → ((List.range 1024).map fun b =>
          if b == 0 || b == 1023 then (0, 0) else sgn S (exs S) b).getD b (0, 0) =
          sgn S (exs S) b := by
        intro b b0 b1
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega),
          List.getElem_map, List.getElem_range, ite_eq_right]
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
        (List.mem_range.2 c1)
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

/-! ### The signs in blocks -/

/-- The masks of the pieces on the ray of the set `b`; no digit for the empty and the full set. -/
def sgnT (S : Data) (b : ℕ) : ℕ × ℕ :=
  if b == 0 || b == 1023 then (0, 0) else sgn S (exs S) b

/-- The check of the signs on nested sets, for masks in 16 rows of 64 entries. The rows are checked
one by one, and the pairs of nested sets are divided by their two highest digits. -/
theorem sign_of_rows {S : Data} (rows : List (List (ℕ × ℕ))) (hl : rows.length = 16)
    (h : ∀ i < 16, ((List.range 64).map fun k => sgnT S (64 * i + k)) = rows.getD i [])
    (hn : ∀ p ∈ [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 3), (2, 2), (2, 3), (3, 3)],
      nest (Tab.of rows.flatten) 8 p.1 p.2 = true) :
    (let T := Tab.of ((List.range 1024).map fun b =>
      if b == 0 || b == 1023 then (0, 0) else sgn S (exs S) b); nest T 10 0 0) = true := by
  have e1 : (List.range 1024).map (sgnT S) = ((List.range 16).map fun i =>
      (List.range 64).map fun k => sgnT S (64 * i + k)).flatten := by
    have e : List.range 1024 = ((List.range 16).map fun i =>
        (List.range 64).map fun k => 64 * i + k).flatten := by decide +kernel
    rw [e, List.map_flatten, List.map_map]
    refine congrArg _ (List.map_congr_left fun i _ => ?_)
    rw [Function.comp_apply, List.map_map]; rfl
  have e2 : ((List.range 16).map fun i =>
      (List.range 64).map fun k => sgnT S (64 * i + k)) = rows := by
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, h i (hl ▸ h2), List.getD_eq_getElem _ _ h2]
  change nest (Tab.of ((List.range 1024).map (sgnT S))) 10 0 0 = true
  rw [e1, e2]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hn
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hn
  have j : ∀ (T : Tab (ℕ × ℕ)) (n b c : ℕ), nest T n (2 * b) (2 * c) = true →
      nest T n (2 * b) (2 * c + 1) = true → nest T n (2 * b + 1) (2 * c + 1) = true →
      nest T (n + 1) b c = true := fun T n b c a b' c' => by
    rw [nest, a, b', c']; rfl
  exact j _ 9 0 0 (j _ 8 0 0 h0 h1 h4) (j _ 8 0 1 h2 h3 h5) (j _ 8 1 1 h6 h7 h8)

end Check

end QED.FourLoop.QuenchedLoop.Electron
