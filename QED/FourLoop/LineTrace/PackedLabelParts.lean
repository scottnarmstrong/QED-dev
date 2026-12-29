/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabelStarts
public import QED.FourLoop.LineTrace.PackedLabelTests

/-! # The change from scalar products to labels: several parts

The claims of the stored registers stand in a book, a list of registers with claims. A part takes
the claims of its first registers out of the book; it can take a piece of a claim, and the rest
stays there. The claims of the registers at the end of the part come into the book.

* `labParts`: the run through the parts;
* `parts_value`: **the sum of the values in the book stays the same**. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace (Data Gram linOf dataAt)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Mv LP Blk)
open PackedTest.Lab
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high

/-! ### Pieces of a claim -/

variable {K : Type*} [CommRing K] {δ : K} {two : Kˣ} {u : ℕ → Kˣ} {P : Par}

/-- A claim and its two parts. -/
def Halves (δ : K) (two : Kˣ) (u : ℕ → Kˣ) (P : Par) (c c' d : Cl) : Prop := ∀ k, ok c k → ok c' k ∧
    ok d k ∧
  val δ two u P c k = val δ two u P c' k + val δ two u P d k
theorem halves_opn {Q Q' : List ℕ} (h : ∀ q ∈ Q', q ∈ Q) (a : ℕ) :
    tval u P (.opn Q) a = tval u P (.opn Q') a + tval u P (.opn (Q.filter (· ∉ Q'))) a := by
  rw [tval, tval, tval]
  split_ifs
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    have h1 : q ∈ Q.filter (· ∉ Q') ↔ q ∈ Q ∧ q ∉ Q' := by rw [List.mem_filter, decide_eq_true_eq]
    by_cases h2 : q ∈ Q'
    · rw [ite_eq_left (h q h2), ite_eq_left h2, ite_eq_right fun h3 => (h1.mp h3).2 h2, add_zero]
    · by_cases h3 : q ∈ Q
      · rw [ite_eq_left h3, ite_eq_right h2, ite_eq_left (h1.mpr ⟨h3, h2⟩), zero_add]
      · rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right fun h4 => h3 (h1.mp h4).1, zero_add]
  · rw [zero_add]
theorem halves_fv {Q Q' : List ℕ} (h : ∀ q ∈ Q', q ∈ Q) (F : List (ℕ × ℕ)) (a : ℕ) :
    fv u P (.opn Q) F a = fv u P (.opn Q') F a + fv u P (.opn (Q.filter (· ∉ Q'))) F a := by
  induction F generalizing a with
  | nil => exact halves_opn h a
  | cons x F ih => rw [fv, fv, fv, ih, mul_add]
theorem filter_sub {Q Q' : List ℕ} : ∀ q ∈ Q.filter (· ∉ Q'), q ∈ Q := fun _ h =>
    (List.mem_filter.mp h).1

theorem left_spec {c c' d : Cl} (h : left c c' = some d) : Halves δ two u P c c' d := by
  rw [left] at h
  split_ifs at h with h0
  · obtain rfl := Option.some.inj h
    subst h0
    exact fun k hk => ⟨hk, trivial, (add_zero _).symm⟩
  unfold split at h
  split at h
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    obtain ⟨rfl, h1⟩ := hc
    intro k ⟨k1, k2, k3, k4, k5⟩
    exact ⟨⟨k1, k2.trans (lim6_sub h1), k3, k4, k5⟩, ⟨k1, k2.trans (lim6_sub filter_sub), k3, k4,
        k5⟩, by
      rw [val, val, val, halves_opn h1, mul_add]⟩
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    obtain ⟨rfl, rfl, rfl, h1⟩ := hc
    intro k hk
    refine ⟨hk, hk, ?_⟩
    obtain ⟨b, d, e, hd, he, rfl, -, -⟩ := fld_form hk
    rw [fld_val hd he, fld_val hd he, fld_val hd he, digs_some, digs_some]
    generalize digsOf _ _ = A at h1 ⊢
    have h2 {J' : List ℕ} : d ∈ A.filter (· ∉ J') ↔ d ∈ A ∧ d ∉ J' := by
      rw [List.mem_filter, decide_eq_true_eq]
    rename_i J' _
    by_cases h3 : d ∈ J'
    · rw [ite_eq_left (h1 d h3), ite_eq_left h3, ite_eq_right fun h4 => (h2.mp h4).2 h3, add_zero]
    · by_cases h4 : d ∈ A
      · rw [ite_eq_left h4, ite_eq_right h3, ite_eq_left (h2.mpr ⟨h4, h3⟩), zero_add]
      · rw [ite_eq_right h4, ite_eq_right h3, ite_eq_right fun h5 => h4 (h2.mp h5).1, zero_add]
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    obtain ⟨rfl, rfl, rfl, h1⟩ := hc
    intro k ⟨k1, k2, k3, k4⟩
    refine ⟨⟨k1, k2, k3.trans (lim6_sub h1), ?_⟩, ⟨k1, k2, k3.trans (lim6_sub filter_sub), ?_⟩, ?_⟩
    · exact k4
    · exact k4
    · rw [val, val, val, halves_fv h1]
      split_ifs
      · rw [mul_add]
      · rw [add_zero]
  · cases h
theorem left_state {c c' d : Cl} (h : left c c' = some d) {S : St} (hS : Keyed (ok c) S) : Keyed
    (ok c') S ∧ Keyed (ok d) S ∧
    vl δ two u P c S = vl δ two u P c' S + vl δ two u P d S := by
  have h1 := left_spec (δ := δ) (two := two) (u := u) (P := P) h
  refine ⟨keyed_mono (fun k hk => (h1 k hk).1) hS, keyed_mono (fun k hk => (h1 k hk).2.1) hS, ?_⟩
  rw [vl, vl, vl, ← Lf_add]
  exact Lf_congr _ fun k hk => (h1 k (hS.at k hk)).2.2

/-- Nothing is left. -/
theorem spent_zero {c : Cl} (h : spent c = true) (S : St) : vl δ two u P c S = 0 := by
  have h0 (a : ℕ) : tval u P (.opn []) a = 0 := by
    rw [tval]; split_ifs
    · exact sum_eq_zero fun q _ => ite_eq_right List.not_mem_nil
    · rfl
  have key (h : ∀ k, val δ two u P c k = 0) : vl δ two u P c S = 0 := by
    rw [vl, Lf_congr _ fun k _ => h k, Lf_zero]
  refine key fun k => ?_
  unfold spent at h
  split at h
  · rfl
  · rw [val, h0, mul_zero]
  · rw [val, fv, h0, mul_zero, ite_self]
  · rw [val]; exact ite_eq_right (by rw [hd]; exact List.not_mem_nil)
  · cases h

/-! ### The book -/

/-- The value of the register `r` with the claim `c`. -/
noncomputable def rv (δ : K) (two : Kˣ) (u : ℕ → Kˣ) (P : Par) (T : Table) (x : ℕ × Cl) : K :=
  vl δ two u P x.2 (st (T.reg x.1).2.2)
/-- The sum of the values in the book. -/
noncomputable def bval (δ : K) (two : Kˣ) (u : ℕ → Kˣ) (P : Par) (T : Table) (B : Book) : K :=
    (B.map (rv δ two u P T)).sum
/-- A register of the table can be used in the packed test, and its keys are as the claim says. -/
def Claimed (T : Table) (x : ℕ × Cl) : Prop := ((T.reg x.1).1 < 30 ∧ (T.reg x.1).2.1 < 7 ∧
  ∃ M, StOk M (2 ^ (T.reg x.1).1) (T.reg x.1).2.1 (T.reg x.1).2.2) ∧
      Keyed (ok x.2) (st (T.reg x.1).2.2)

theorem take_spec {T : Table} {r : ℕ} {c : Cl} {B B' : Book} (h : take r c B = some B')
    (hB : ∀ x ∈ B, Claimed T x) :
    Claimed T (r, c) ∧ (∀ x ∈ B', Claimed T x) ∧ bval δ two u P T B = rv δ two u P T (r, c) +
        bval δ two u P T B' := by
  induction B generalizing B' with
  | nil => cases h
  | cons x B ih =>
    have hx := hB x List.mem_cons_self
    have hB' : ∀ y ∈ B, Claimed T y := fun y hy => hB y (List.mem_cons_of_mem _ hy)
    rw [take] at h
    split at h
    · next c' hc =>
      obtain rfl := Option.some.inj h
      split_ifs at hc with hr
      subst hr
      obtain ⟨h1, h2, h3⟩ := left_state (δ := δ) (two := two) (u := u) (P := P) hc hx.2
      refine ⟨⟨hx.1, h1⟩, fun y hy => ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hx.1, h2⟩
        · exact hB' y hy
      · rw [bval, bval, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, rv, h3, rv, rv]
        ring
    · obtain ⟨B1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h2, h3, h4⟩ := ih h1 hB'
      refine ⟨h2, fun y hy => ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact h3 y hy
      · rw [bval, List.map_cons, List.sum_cons, ← bval, h4, bval, bval, List.map_cons,
            List.sum_cons]
        ring
theorem takes_spec {T : Table} {l : List ℕ} {R : List Cl} {B B' : Book} (h : takes l R B = some B')
    (hB : ∀ x ∈ B, Claimed T x) :
    EnvFrom (envOf T l) ∧ Claims R (sts (envOf T l)) ∧ (∀ x ∈ B', Claimed T x) ∧
      bval δ two u P T B = total δ two u P R (sts (envOf T l)) + bval δ two u P T B' := by
  induction l generalizing R B with
  | nil =>
    cases R with
    | nil => obtain rfl := Option.some.inj h; exact ⟨trivial, trivial, hB, (zero_add _).symm⟩
    | cons c R => cases h
  | cons r l ih =>
    cases R with
    | nil => cases h
    | cons c R =>
      obtain ⟨B1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨h3, h4, h5⟩ := take_spec (δ := δ) (two := two) (u := u) (P := P) h1 hB
      obtain ⟨h6, h7, h8, h9⟩ := ih h2 h4
      refine ⟨⟨h3.1, h6⟩, ⟨h3.2, h7⟩, h8, ?_⟩
      rw [h5, h9]
      change _ = rv δ two u P T (r, c) + _ + _
      ring

theorem gather_spec {T : Table} {l : List (ℕ × ℕ)} {R : List Cl} {B : Book} (h : gather l R =
    some B) {L : List St}
    (hL : Claims R L) (hT : ∀ x ∈ l, ((T.reg x.2).1 < 30 ∧ (T.reg x.2).2.1 < 7 ∧
      ∃ M, StOk M (2 ^ (T.reg x.2).1) (T.reg x.2).2.1 (T.reg x.2).2.2) ∧ st (T.reg x.2).2.2 =
          L.getD x.1 0) :
    (∀ x ∈ B, Claimed T x) ∧ total δ two u P R L = bval δ two u P T B := by
  induction l generalizing R B with
  | nil =>
    rw [gather] at h
    split_ifs at h with hs
    obtain rfl := Option.some.inj h
    refine ⟨fun x hx => absurd hx List.not_mem_nil, ?_⟩
    change _ = (0 : K)
    clear h hT
    induction R generalizing L with
    | nil => cases L <;> rfl
    | cons c R ih =>
      cases L with
      | nil => rfl
      | cons S L =>
        rw [List.all_cons, Bool.and_eq_true] at hs
        rw [total, spent_zero hs.1, ih hL.2 hs.2, add_zero]
  | cons x l ih =>
    rw [gather] at h
    split at h
    · cases h
    · next c hc =>
      obtain ⟨B1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h2, h3⟩ := hT x List.mem_cons_self
      obtain ⟨h4, h5, h6⟩ := claims_set (δ := δ) (two := two) (u := u) (P := P) hL hc (c' := .dead)
        (x := vl δ two u P c (L.getD x.1 0)) fun hk => ⟨keyed_mono (fun _ _ => trivial) hk, by
          rw [spent_zero (c := .dead) rfl, zero_add]⟩
      obtain ⟨h7, h8⟩ := ih h1 h5 fun y hy => hT y (List.mem_cons_of_mem _ hy)
      refine ⟨fun y hy => ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨h2, by rw [h3]; exact h4⟩
        · exact h7 y hy
      · rw [h6, h8, bval, bval, List.map_cons, List.sum_cons, rv, h3, add_comm]

/-- **One part.** -/
theorem part_value (hn : Nums δ two u P) {T : Table} {p : LabPart} {B B' : Book}
    (h : labPart P p B = some B')
    (ht : PackedTest.testP p.part.N p.part.prog (envOf T p.part.start)
        (endOf T p.part.first p.part.ends) = true)
    (hB : ∀ x ∈ B, Claimed T x) : (∀ x ∈ B', Claimed T x) ∧ bval δ two u P T B =
        bval δ two u P T B' := by
  rw [labPart] at h
  split_ifs at h with hN
  obtain ⟨B1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨R, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B2, h3, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨k1, k2, k3, k4⟩ := takes_spec (δ := δ) (two := two) (u := u) (P := P) h1 hB
  obtain ⟨hl, H⟩ := cif_true ht
  have h4 := packed_layouts hN hl k1 H
  obtain ⟨h5, h6⟩ := claims_run hn h2 k2
  obtain ⟨h7, h8⟩ := gather_spec (δ := δ) (two := two) (u := u) (P := P) (T := T) h3 h5 fun x hx =>
      h4.at (endOf_at T hx)
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (h7 x) (k3 x), ?_⟩
  rw [k4, h6, h8, bval, bval, bval, List.map_append, List.sum_append]
/-- **The parts.** -/
theorem parts_value (hn : Nums δ two u P) {T : Table} {ps : List LabPart} {B B' : Book}
    (h : labParts P ps B = some B')
    (ht : Tested T (ps.map (·.part))) (hB : ∀ x ∈ B, Claimed T x) :
    (∀ x ∈ B', Claimed T x) ∧ bval δ two u P T B = bval δ two u P T B' := by
  induction ps generalizing B with
  | nil => obtain rfl := Option.some.inj h; exact ⟨hB, rfl⟩
  | cons p l ih =>
    obtain ⟨B1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h3, h4⟩ := part_value hn h1 ht.1 hB
    obtain ⟨h5, h6⟩ := ih h2 ht.2 h3
    exact ⟨h5, h4.trans h6⟩
end QED.FourLoop.LineTrace.PackedSound
