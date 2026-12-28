/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelTwo
public import QED.Algebra.RowCert.LabelPart
public import QED.Algebra.RowCert.LabelRows

/-!
# Combinations of labels with the value zero

Many certificates use the same combinations of relations. Such a combination is stored once, as a
block of the shared tables, and proved once: a certificate without remainder shows that its value
is exactly zero, for all values for which the relations hold. After that every certificate may
have it as a block, with any multiplier.

* `Null P S s`: the combination `s` has the value zero, and none of its labels is a label which the
  system `S` leaves out;
* `ReducesIn.null`: a certificate whose first block is `s`, with a constant as multiplier, and whose
  other blocks are null, proves that `s` is null, if there is no remainder;
* `ReducesIn.drop`: **blocks which are null can be left out** of the conclusion of a certificate;
* `ByLabel.blocksAt`: the test of the rows of the blocks, for blocks with any numbers in the shared
  list;
* `reduces_of_label_blocks`: `reduces_of_label_checks` for such blocks.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (force force_eq rec_eq)
open ByLabel (Term Labs R0 R20)

/-! ### Null combinations -/

section Null

variable {P : Box} {S : Sys} {C : ℕ → Prop} {m : ℕ}

/-- **The combination `s` is null**: no label of it is left out by the system, and its value is zero
whenever the relations of the system hold. -/
def Null (P : Box) (S : Sys) (s : Side) : Prop :=
  (∀ u ∈ s, S.zero u.1 = false) ∧ ∀ G : ℕ → Prop, S.FitsAt P G →
    ∀ (I : ℕ → ℂ) (x y : ℂ), S.Sound G I x y → (s.map fun u => Poly.eval x y u.2 * I u.1).sum = 0

theorem Terms.All.imp {A A' : ℕ → ℕ → Prop} {B B' : ℕ → ℕ → ℕ → Prop} (hA : ∀ s a, A s a → A' s a)
    (hB : ∀ s a k, B s a k → B' s a k) : ∀ {T : Terms}, T.All A B → T.All A' B'
  | .nil, _ => trivial
  | .lin _ _ _, h => ⟨fun h0 => hA _ _ (h.1 h0), Terms.All.imp hA hB h.2⟩
  | .pw _ _ _ _, h => ⟨hB _ _ _ h.1, Terms.All.imp hA hB h.2⟩

theorem Sys.FitsAt.mono {G G' : ℕ → Prop} (h : S.FitsAt P G) (hG : ∀ L, G L → G' L) :
    S.FitsAt P G' :=
  ⟨h.len, fun o κ ho => (h.all o κ ho).imp (fun _ _ h => ⟨hG _ h.1, h.2⟩)
    fun _ _ _ h => ⟨hG _ h.1, h.2⟩⟩

/-- More labels, none of which is left out. -/
theorem Sys.Sound.or {G H : ℕ → Prop} {I : ℕ → ℂ} {x y : ℂ} (h : S.Sound G I x y)
    (hH : ∀ L, H L → S.zero L = false) : S.Sound (fun L => G L ∨ H L) I x y :=
  ⟨h.rel, fun L hL hz => hL.elim (fun h' => h.zero L h' hz) fun h' =>
    absurd (hz.symm.trans (hH L h')) Bool.true_eq_false_eq_False.elim⟩

theorem sidesVal_append (I : ℕ → ℂ) (x y : ℂ) (l l' : List (ℕ × Side)) :
    sidesVal P I x y (l ++ l') = sidesVal P I x y l + sidesVal P I x y l' := by
  rw [sidesVal, List.map_append, List.sum_append, sidesVal, sidesVal]

theorem sidesVal_null {I : ℕ → ℂ} {x y : ℂ} {l : List (ℕ × Side)}
    (h : ∀ b ∈ l, (b.2.map fun u => Poly.eval x y u.2 * I u.1).sum = 0) :
    sidesVal P I x y l = 0 := by
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
  rw [h b hb, mul_zero]

/-- **Null blocks can be left out.** The blocks of the certificate are `l i` and then `z i`. -/
theorem ReducesIn.drop {l z : ℕ → List (ℕ × Side)} (h : ReducesIn P S C (fun i => l i ++ z i) m)
    (hz : ∀ i < m, ∀ b ∈ z i, Null P S b.2) : ReducesIn P S C l m := by
  intro G hF hG
  obtain ⟨f, h1, h2⟩ := h (fun L => G L ∨ ∃ i < m, ∃ b ∈ z i, ∃ u ∈ b.2, u.1 = L)
    (hF.mono fun _ => .inl) fun i hi b hb u hu => (List.mem_append.1 hb).elim
      (fun hb => .inl (hG i hi b hb u hu)) fun hb => .inr ⟨i, hi, b, hb, u, hu, rfl⟩
  refine ⟨f, h1, fun I x y hS => ?_⟩
  rw [← h2 I x y (hS.or fun L ⟨i, hi, b, hb, u, hu, e⟩ => e ▸ (hz i hi b hb).1 u hu)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sidesVal_append, sidesVal_null fun b hb =>
    (hz i (mem_range.1 hi) b hb).2 G hF I x y hS, add_zero]

/-- **A certificate without remainder proves that a combination is null.** The multiplier of the
combination has the constant value `c`, and the other blocks are null. -/
theorem ReducesIn.null {s : Side} {g : ℕ} {z : List (ℕ × Side)} {c : ℤ}
    (h : ReducesIn P S (fun _ => False) (fun _ => (g, s) :: z) 1) (hg : P.pol g = (c : Pol2))
    (hc : c ≠ 0) (hs : ∀ u ∈ s, S.zero u.1 = false) (hz : ∀ b ∈ z, Null P S b.2) :
    Null P S s := by
  refine ⟨hs, fun G hF I x y hS => ?_⟩
  obtain ⟨f, h1, h2⟩ := ReducesIn.drop (l := fun _ => [(g, s)]) (z := fun _ => z) h
    (fun _ _ => hz) (fun L => G L ∨ ∃ u ∈ s, u.1 = L) (hF.mono fun _ => .inl)
    fun i _ b hb u hu => .inr ⟨u, by rwa [List.mem_singleton.1 hb] at hu, rfl⟩
  have h3 : f = 0 := Finsupp.support_eq_empty.1 (eq_empty_of_forall_notMem h1)
  have h4 := h2 I x y (hS.or fun L ⟨u, hu, e⟩ => e ▸ hs u hu)
  rw [h3, Finsupp.sum_zero_index, mul_zero, Finset.sum_range_one, sidesVal, List.map_singleton,
    List.sum_singleton, hg, map_intCast] at h4
  exact (mul_eq_zero.1 h4).resolve_left (by exact_mod_cast hc)

end Null

/-! ### Blocks with any numbers -/

/-- **The test of the rows of the blocks.** The list has the number of each block in the shared list
and its multiplier. The blocks belong to the rows `j, j + 1, …`, and the block with the number `k`
has the template `nR + k`. -/
noncomputable def ByLabel.blocksAt (c : Cfg) (row : ℕ → ByLabel.Row) (nR : ℕ) (v : List (ℕ × ℕ)) :
    ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun (b : ℕ × ℕ) _ ih j =>
    cif ByLabel.blockOk c (row j) (Nat.add nR b.1) b.2 then force (Nat.succ j) ih else false) v

theorem ByLabel.blocksAt_sound {c : Cfg} {row : ℕ → ByLabel.Row} {nR : ℕ} :
    ∀ {v : List (ℕ × ℕ)} {j : ℕ}, ByLabel.blocksAt c row nR v j = true →
      ∀ (i : ℕ) (hi : i < v.length), (row (j + i)).tpl = nR + v[i].1 ∧
        c.norm v[i].2 / T64 = (row (j + i)).y / T64
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | b :: v, j, h, i, hi => by
    have h' : (cif ByLabel.blockOk c (row j) (Nat.add nR b.1) b.2 then
      force (Nat.succ j) (ByLabel.blocksAt c row nR v) else false) = true := h
    rw [rec_eq, force_eq] at h'
    split_ifs at h' with h1
    cases i with
    | zero =>
      rw [ByLabel.blockOk, rec_eq] at h1
      split_ifs at h1 with h4
      exact ⟨Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h1⟩
    | succ i =>
      have h4 := ByLabel.blocksAt_sound h' i (Nat.lt_of_succ_lt_succ hi)
      rw [show j.succ + i = j + (i + 1) by omega] at h4
      exact h4

/-- **A certificate by labels proves a reduction.** There are `n` rows for relations, and then one
row for each block. The block `i` has the template `u i`. The box `P`
does the arithmetic; the multipliers and the conclusion belong to the box `B`, and `c` is the
configuration for the tests of the multipliers. The hypotheses are:

* `rows`, `weight`: what `ByLabel.rowsOk_sound` gives for the table of rows;
* `hb`: the templates and the multipliers of the rows of the blocks;
* `terms`: what `ByLabel.termsOk_sound` gives for the table of terms;
* `tpl`, `sum`: each template with a number `o < nO` is described correctly, and the templates have
  as many terms as the table;
* `seed`: there are no other templates, and accepted seeds and their images are below `2^62`;
* `rel`: at a seed which is accepted for a row `j < n` the template is a relation;
* `block`: the template of a block is the block;
* `run`, `start`, `stop`, `total`: the pieces of the list of labels, with all weights. -/
theorem reduces_of_label_blocks {P B : Box} {S : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ}
    {c : Cfg} (mul : ∀ g, IsMul P (c.norm g) (B.pol g))
    {isZ : ℕ → ℕ → Bool} {D : ℕ → Prop} (test : LabelTest P B S l m R20 isZ D)
    -- the tables
    {R : BT ByLabel.Row} {dR : B32 (B8 ByLabel.Row)} {tr : ℕ} {T : BT Term} {dT : B32 (B8 Term)}
    {inf : ℕ → ByLabel.Inf} {n N Wt nT : ℕ} {u : ℕ → ℕ}
    (count : N = n + ((List.range m).flatMap l).length)
    (rows : ∀ j < N, ByLabel.RowGood c inf j (R.at dR tr j))
    (weight : ∑ j ∈ range N, (inf (R.at dR tr j).tpl).ws (R.at dR tr j).κ = Wt)
    (hb : ∀ (i : ℕ) (hi : i < ((List.range m).flatMap l).length), (R.at dR tr (n + i)).tpl = u i ∧
      c.norm ((List.range m).flatMap l)[i].1 / T64 = (R.at dR tr (n + i)).y / T64)
    (terms : nT ≤ 2 ^ 20 ∧ ∀ q, nT ≤ q → q < 2 ^ 20 → T.at dT 2048 q = .none)
    -- the templates
    {nO : ℕ} {q k : ℕ → ℕ} {F : ℕ → ℕ → ℕ →₀ Pol2}
    (tpl : ∀ o < nO, q o + k o ≤ nT ∧ IsTpl P (fun x => T.at dT 2048 x) o (q o) (k o)
      (inf o).img (inf o).ws (fun κ => ∃ j, (inf o).ok κ j = true) (F o))
    (sum : ∑ o ∈ range nO, k o = nT)
    (seed : ∀ o κ j, (inf o).ok κ j = true → o < nO ∧ κ < 2 ^ 62 ∧ (inf o).img κ < 2 ^ 62)
    (rel : ∀ o κ, ∀ j < n, (inf o).ok κ j = true → ∃ r, S.ok r κ = true ∧ F o κ = relF S r κ)
    (block : ∀ (i : ℕ) (hi : i < ((List.range m).flatMap l).length),
      ∀ κ, (inf (u i)).ok κ (n + i) = true →
        B.pol ((List.range m).flatMap l)[i].1 • F (u i) κ =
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
