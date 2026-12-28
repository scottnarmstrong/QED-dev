/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelRows
public import QED.Algebra.RowCert.LabelTerm

/-!
# A certificate by labels proves a reduction

The tests of a certificate by labels are

* the test of the table of rows (`ByLabel.rowsOk`) and of the rows of the blocks
  (`ByLabel.blocksOk`);
* the test of the table of terms after its last entry (`ByLabel.termsOk`);
* for each template a comparison of its terms with a relation, or with a block of the target
  (`IsTpl`). The terms of the template `o` are the entries `q o, q o + 1, …` of the table of
  terms, and there are `k o` of them;
* the pieces of the list of labels (`ByLabel.check`).

`reduces_of_label_checks` joins them. The ranges of two templates are disjoint because a term
contains the number of its template, so the lengths `k o` add up to the number of terms only if
every term belongs to a template.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (rec_eq)
open ByLabel (Labs check R0 R20 Term)

/-! ### The table of terms after its last entry -/

/-- The entry is no term. -/
noncomputable def ByLabel.Term.isNone (t : Term) : Bool :=
  Term.rec (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ _ => false)
    (fun _ _ _ _ _ => false) true t

/-- The entries of the table of terms from the number `n` on are no terms. -/
noncomputable def ByLabel.termsOk (t : BT Term) (n : ℕ) : Bool :=
  cif Nat.ble n (nat_lit 1048576) then
    t.run (entryRun (fun _ K j s => K (Nat.succ j) s) Term.isNone n) n (nat_lit 12)
      (fun _ s => Nat.beq s (nat_lit 0)) (nat_lit 0) (nat_lit 0) else false

theorem ByLabel.Term.eq_none {t : Term} (h : t.isNone = true) : t = .none := by
  cases t <;> first | rfl | exact absurd h Bool.false_ne_true

theorem ByLabel.termsOk_sound {t : BT Term} {d : B32 (B8 Term)} {n : ℕ}
    (hd : ∀ i, blockAt i d = .none) (h : ByLabel.termsOk t n = true) :
    n ≤ 2 ^ 20 ∧ ∀ q, n ≤ q → q < 2 ^ 20 → t.at d 2048 q = .none := by
  rw [ByLabel.termsOk, rec_eq] at h
  split_ifs at h with hn
  have hn' : n ≤ 1048576 := Nat.le_of_ble_eq_true hn
  have h1 := BT.run_sound (p := fun _ _ => True) (w := fun _ _ => 0) (z := fun x => x = .none)
    (n := 12) (W := 0) (fun _ _ _ _ _ hr => ⟨trivial, hr⟩) (fun _ => Term.eq_none) hd
    (by omega) h
  exact ⟨by omega, fun q h2 h3 => h1.2.1 q h2 (by omega)⟩

/-- The block with the same entry `x` at all places. -/
def constBlock {α : Type} (x : α) : B32 (B8 α) :=
  let p {β : Type} (b : β) : Pr β := ⟨b, b⟩
  p (p (p (p (p (p (p (p x)))))))

theorem sel_same {α : Type} (j i : ℕ) (x : α) : sel j i ⟨x, x⟩ = x := by
  rw [sel]
  cases j.testBit i <;> rfl

/-- The hypothesis of `ByLabel.termsOk_sound` for the block of the missing entries. -/
theorem blockAt_constBlock {α : Type} (x : α) (i : ℕ) : blockAt i (constBlock x) = x := by
  rw [blockAt, low8_eq, low32_eq]
  simp only [constBlock, sel_same]

/-! ### Templates -/

/-- The number `s + (2^20 - o) R` of a term, which contains the shift and the template. -/
noncomputable def ByLabel.Term.d (t : Term) : ℕ :=
  Term.rec (fun d _ => d) (fun d _ => d) (fun d _ => d) (fun d _ => d) (fun d _ _ => d)
    (fun d _ _ => d) (fun d _ _ _ _ => d) (fun d _ _ _ => d) (fun d _ _ _ _ => d) 0 t

/-- **The template `o`** has the `n` terms `term q, term (q + 1), …`. At a seed `κ` with `ok κ` its
polynomials are `F κ`, the sum of its weights is `ws κ`, and the image of the seed is `im κ`. -/
def IsTpl (P : Box) (term : ℕ → Term) (o q n : ℕ) (im ws : ℕ → ℕ) (ok : ℕ → Prop)
    (F : ℕ → ℕ →₀ Pol2) : Prop :=
  ∃ D : ℕ → TermD, (∀ i < n, (D i).o = o ∧ (D i).d = (term (q + i)).d ∧
    (D i).Runs P.cfg (term (q + i)) ∧ (D i).Good P) ∧ ∀ κ, ok κ →
      ∑ i ∈ range n, Finsupp.single ((D i).lab κ (im κ)) ((D i).pol κ) = F κ ∧
        ∑ i ∈ range n, (D i).wt κ = ws κ

/-- The number of a term determines its template. -/
theorem TermD.Good.o_eq {P : Box} {t t' : TermD} (h : t.Good P) (h' : t'.Good P)
    (e : t.d = t'.d) : t.o = t'.o := by
  have h1 := h.num_lt
  have h2 := abs_lt.1 h.sh_lt
  have h3 := h'.num_lt
  have h4 := abs_lt.1 h'.sh_lt
  have e1 : (t.d : ℤ) = t.sh + (2 ^ 20 - t.o) * R0 := by
    rw [TermD.d]
    refine Int.toNat_of_nonneg ?_
    simp only [R0]
    omega
  have e2 : (t'.d : ℤ) = t'.sh + (2 ^ 20 - t'.o) * R0 := by
    rw [TermD.d]
    refine Int.toNat_of_nonneg ?_
    simp only [R0]
    omega
  rw [e, e2] at e1
  simp only [R0] at e1
  omega

/-- Templates whose lengths add up to the number of all terms contain every term once. -/
theorem exists_descr {P : Box} {term : ℕ → Term} {nO nT : ℕ} {q k : ℕ → ℕ} {im ws : ℕ → ℕ → ℕ}
    {ok : ℕ → ℕ → Prop} {F : ℕ → ℕ → ℕ →₀ Pol2}
    (tpl : ∀ o < nO, q o + k o ≤ nT ∧ IsTpl P term o (q o) (k o) (im o) (ws o) (ok o) (F o))
    (sum : ∑ o ∈ range nO, k o = nT) :
    ∃ td : ℕ → TermD, (∀ x < nT, (td x).Runs P.cfg (term x) ∧ (td x).Good P) ∧
      ∀ o < nO, ∀ κ, ok o κ → tplF td (range nT) o κ (im o κ) = F o κ ∧
        ∑ x ∈ range nT with (td x).o = o, (td x).wt κ = ws o κ := by
  classical
  have : Inhabited TermD := ⟨⟨0, false, 0, fun _ => 0, fun _ _ _ => 0, fun _ => 0⟩⟩
  choose! hq D hD hF using tpl
  -- the ranges are disjoint
  have hdis : ((range nO : Finset ℕ) : Set ℕ).PairwiseDisjoint fun o => Ico (q o) (q o + k o) := by
    intro o ho o' ho' hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    have ho := mem_range.1 (mem_coe.1 ho)
    have ho' := mem_range.1 (mem_coe.1 ho')
    have hx := mem_Ico.1 hx
    have hx' := mem_Ico.1 hx'
    obtain ⟨a1, a2, -, a4⟩ := hD o ho (x - q o) (by omega)
    obtain ⟨b1, b2, -, b4⟩ := hD o' ho' (x - q o') (by omega)
    rw [Nat.add_sub_cancel' hx.1] at a2
    rw [Nat.add_sub_cancel' hx'.1] at b2
    rw [← a1, ← b1]
    exact a4.o_eq b4 (a2.trans b2.symm)
  have hall : (range nO).biUnion (fun o => Ico (q o) (q o + k o)) = range nT := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨o, ho, hx⟩ := mem_biUnion.1 hx
      have h1 := hq o (mem_range.1 ho)
      have h2 := mem_Ico.1 hx
      exact mem_range.2 (by omega)
    · rw [card_biUnion hdis, card_range]
      simp only [Nat.card_Ico, Nat.add_sub_cancel_left]
      exact sum.ge
  have hex : ∀ x < nT, ∃ o < nO, x ∈ Ico (q o) (q o + k o) := fun x hx => by
    obtain ⟨o, ho, h⟩ := mem_biUnion.1 (hall.symm ▸ mem_range.2 hx)
    exact ⟨o, mem_range.1 ho, h⟩
  choose! O hO hOx using hex
  have hO' {o x : ℕ} (ho : o < nO) (hx : x ∈ Ico (q o) (q o + k o)) : x < nT ∧ O x = o := by
    have h1 := hq o ho
    have h2 := mem_Ico.1 hx
    have h3 : x < nT := by omega
    refine ⟨h3, by_contra fun hne => ?_⟩
    exact disjoint_left.1 (hdis (mem_coe.2 (mem_range.2 (hO x h3))) (mem_coe.2 (mem_range.2 ho))
      hne) (hOx x h3) hx
  have hd {x : ℕ} (hx : x < nT) := hD (O x) (hO x hx) (x - q (O x)) (by
    have := mem_Ico.1 (hOx x hx); omega)
  refine ⟨fun x => D (O x) (x - q (O x)), fun x hx => ?_, fun o ho κ hκ => ?_⟩
  · have h1 := hd hx
    rw [Nat.add_sub_cancel' (mem_Ico.1 (hOx x hx)).1] at h1
    exact h1.2.2
  · have hQ : ((range nT).filter fun x => (D (O x) (x - q (O x))).o = o) =
        Ico (q o) (q o + k o) := by
      ext x
      rw [mem_filter, mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        rw [(hd h1).1] at h2
        exact h2 ▸ hOx x h1
      · intro h1
        obtain ⟨h2, h3⟩ := hO' ho h1
        exact ⟨h2, (hd h2).1.trans h3⟩
    have hs {M : Type} [AddCommMonoid M] (f : TermD → M) :
        ∑ x ∈ Ico (q o) (q o + k o), f (D (O x) (x - q (O x))) = ∑ i ∈ range (k o), f (D o i) := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      rw [(hO' ho (mem_Ico.2 ⟨Nat.le_add_right _ i, by omega⟩)).2, Nat.add_sub_cancel_left]
    obtain ⟨h1, h2⟩ := hF o ho κ hκ
    refine ⟨?_, ?_⟩
    · rw [tplF, hQ, ← h1]
      exact hs fun t => Finsupp.single (t.lab κ (im o κ)) (t.pol κ)
    · rw [hQ, ← h2]
      exact hs fun t => t.wt κ

/-! ### The reduction -/

/-- The multiplier `y` stands for the polynomial of `g` if it agrees with the one for `g` above the
lowest 64 bits. -/
theorem IsMul.of_norm {P B : Box} {c : Cfg} (hc : ∀ g, IsMul P (c.norm g) (B.pol g)) {y g : ℕ}
    {f : Pol2} (hy : IsMul P y f) (h : c.norm g / T64 = y / T64) : IsMul P y (B.pol g) := by
  have h1 := hc g
  have h2 := h1.val
  rw [h] at h2
  exact ⟨hy.pos, hy.lt, hy.tag, hy.tag_le, h2, h1.bound, h1.supp⟩

/-- **A certificate by labels proves a reduction.** There are `n` rows for relations, and then one
row for each block. The templates of the blocks have the numbers `nR, nR + 1, …`. The box `P`
does the arithmetic; the multipliers and the conclusion belong to the box `B`, and `c` is the
configuration for the tests of the multipliers. The hypotheses are:

* `rows`, `weight`: what `ByLabel.rowsOk_sound` gives for the table of rows;
* `blocks`: the test of the rows of the blocks;
* `terms`: what `ByLabel.termsOk_sound` gives for the table of terms;
* `tpl`, `sum`: each template with a number `o < nO` is described correctly, and the templates have
  as many terms as the table;
* `seed`: there are no other templates, and accepted seeds and their images are below `2^62`;
* `rel`: at a seed which is accepted for a row `j < n` the template is a relation;
* `block`: the template of a block is the block;
* `run`, `start`, `stop`, `total`: the pieces of the list of labels, with all weights. -/
theorem reduces_of_label_checks {P B : Box} {S : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ}
    {c : Cfg} (mul : ∀ g, IsMul P (c.norm g) (B.pol g))
    {isZ : ℕ → ℕ → Bool} {D : ℕ → Prop} (test : LabelTest P B S l m R20 isZ D)
    -- the tables
    {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {tr : ℕ} {T : BT Term} {dT : B32 (B8 Term)}
    {inf : ℕ → ByLabel.Inf} {n N Wt nT nR : ℕ}
    (count : N = n + ((List.range m).flatMap l).length)
    (rows : ∀ j < N, ByLabel.RowGood c inf j (R.at dR tr j))
    (weight : ∑ j ∈ range N, (inf (R.at dR tr j).tpl).ws (R.at dR tr j).κ = Wt)
    (blocks : ByLabel.blocksOk c (R.at dR tr) ((List.range m).flatMap l) n nR = true)
    (terms : nT ≤ 2 ^ 20 ∧ ∀ q, nT ≤ q → q < 2 ^ 20 → T.at dT 2048 q = .none)
    -- the templates
    {nO : ℕ} {q k : ℕ → ℕ} {F : ℕ → ℕ → ℕ →₀ Pol2}
    (tpl : ∀ o < nO, q o + k o ≤ nT ∧ IsTpl P (fun x => T.at dT 2048 x) o (q o) (k o)
      (inf o).img (inf o).ws (fun κ => ∃ j, (inf o).ok κ j = true) (F o))
    (sum : ∑ o ∈ range nO, k o = nT)
    (seed : ∀ o κ j, (inf o).ok κ j = true → o < nO ∧ κ < 2 ^ 62 ∧ (inf o).img κ < 2 ^ 62)
    (rel : ∀ o κ, ∀ j < n, (inf o).ok κ j = true → ∃ r, S.ok r κ = true ∧ F o κ = relF S r κ)
    (block : ∀ (i : ℕ) (hi : i < ((List.range m).flatMap l).length),
      ∀ κ, (inf (nR + i)).ok κ (n + i) = true →
        B.pol ((List.range m).flatMap l)[i].1 • F (nR + i) κ =
          blockF B [((List.range m).flatMap l)[i]])
    -- the labels
    {K : ℕ} {b W : ℕ → ℕ} {ls : ℕ → List Labs}
    (run : ∀ i < K, ByLabel.checkBy (ByLabel.act P.cfg R dR tr T dT) isZ (ByLabel.zeroR S.zero)
      ((N + 1) * 2 ^ 20) (b i) (b (i + 1)) (W i) (ls i) = true)
    (start : R20 ≤ b 0 + 1) (stop : b K < R20 + 2 ^ 64) (total : Wt ≤ ∑ i ∈ range K, W i) :
    ReducesIn B S (fun L => RemS S l m L ∧ D L ∧ Listed R20 K ls L) l m := by
  classical
  obtain ⟨td, h1, h2⟩ := exists_descr tpl sum
  subst count
  have hb := ByLabel.blocksOk_sound blocks
  have h3 : ∀ j < n + ((List.range m).flatMap l).length, (R.at dR tr j).tpl < nO ∧
      (R.at dR tr j).κ < 2 ^ 62 ∧ (inf (R.at dR tr j).tpl).img (R.at dR tr j).κ < 2 ^ 62 :=
    fun j hj => seed _ _ _ (rows j hj).ok
  have h4 : ∀ j, ∃ r, j < n → S.ok r (R.at dR tr j).κ = true ∧
      F (R.at dR tr j).tpl (R.at dR tr j).κ = relF S r (R.at dR tr j).κ := by
    intro j
    by_cases hn : j < n
    · obtain ⟨r, hr⟩ := rel _ _ j hn (rows j (by omega)).ok
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose r hr using h4
  refine reduces_of_tables (row := fun j => R.at dR tr j) (term := fun x => T.at dT 2048 x)
    (td := td) (Q := range nT) (o := fun j => (R.at dR tr j).tpl)
    (im := fun j => (inf (R.at dR tr j).tpl).img (R.at dR tr j).κ) (rel := r)
    (g := fun j => if h : j - n < ((List.range m).flatMap l).length ∧ n ≤ j then
      (((List.range m).flatMap l)[j - n]'h.1).1 else (R.at dR tr j).word c)
    test run start stop (fun x hx hx' => terms.2 x (not_lt.1 fun h => hx' (mem_range.2 h)) hx)
    (fun x hx => ⟨(mem_range.1 hx).trans_le terms.1, (h1 x (mem_range.1 hx)).1⟩)
    (fun x hx => (h1 x (mem_range.1 hx)).2) (fun j hj => (h3 j hj).2)
    (fun j hj => (rows j hj).key) (fun j hj => (rows j hj).key') ?_ (fun j hj => (hr j hj).1)
    ?_ ?_ ?_
  · intro j hj
    have h5 := (rows j hj).isMul mul
    split_ifs with h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h.2
      refine h5.of_norm mul ?_
      simpa only [Nat.add_sub_cancel_left] using (hb i (by omega)).2
    · exact h5
  · intro j hj
    have hj' : j < n + ((List.range m).flatMap l).length := by omega
    exact ((h2 _ (h3 j hj').1 _ ⟨j, (rows j hj').ok⟩).1).trans (hr j hj).2
  · intro i hi
    have hj : n + i < n + ((List.range m).flatMap l).length := by omega
    have h5 := (rows _ hj).ok
    have h6 := (h2 _ (h3 _ hj).1 _ ⟨_, h5⟩).1
    have h7 := block i hi (R.at dR tr (n + i)).κ (by rw [← (hb i hi).1]; exact h5)
    rw [← (hb i hi).1] at h7
    rw [h6, ← h7]
    simp only [Nat.add_sub_cancel_left, hi, Nat.le_add_right, and_self, dite_true]
  · refine (sum_congr rfl fun j hj => ?_).trans_le (weight.trans_le total)
    have hj := mem_range.1 hj
    exact (h2 _ (h3 j hj).1 _ ⟨j, (rows j hj).ok⟩).2

end QED.Algebra.RowCert

end
