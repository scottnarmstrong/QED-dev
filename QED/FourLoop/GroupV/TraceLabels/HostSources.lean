/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostGroups

/-!
# Sources of a host as they are stored

The lemmas between the stored notes and tables of a host and `host_sum_blocks`.
* `Group.merged_value`: the list of a group, computed by merging lists with rising labels, has the
  value of its small products;
* `line_source_list`: a line of the largest factor as a source, with this list and the exponents as
  stored lists;
* `small_of_lines`: the list of a small factor from the registers of its lines;
* `okScale`, `scaled_value`: a register divided by the common divisor of its numbers, tested by one
  step of the packed test;
* `says_word`, `says_group`: the sources of the blocks one after the other.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (listAt lab digitAt polyAt polyAt_nil polyAt_cons mulP addP eqP scaleL
    polyAt_addP polyAt_eqP polyAt_scaleL)
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point
namespace QED.FourLoop.LineTrace.PackedSound.Groups
noncomputable section
variable {mask : Fin 7 → Finset Photon} {D : Fin 5 → Fin 5 → MvPolynomial (Fin (4 + 7 + 3)) ℝ} {d :
    ℝ}
/-- The factor of a source, multiplied by an integer. -/
theorem factorOf_scale (a : ℤ) (L : LabelList) : factorOf d (L.map fun e => (e.1, scaleL a e.2)) =
    (a : HostLabels) * factorOf d L := by
  rw [factorOf, factorOf, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply, polyAt_scaleL, mul_assoc]
/-! ### The list of a group by merging

`Group.table` inserts one entry after the other, which is too slow and too deep for thousands of
entries. If the lists of the small factors have rising labels, then so has `a * B` for each entry
`a`; the lists `a * B` are merged in pairs. -/

/-- Two lists with rising labels in one; entries with the same label are added. -/
def mergeL (A : LabelList) : LabelList → LabelList :=
  List.rec (motive := fun _ => LabelList → LabelList) (fun B => B) (fun a A ih B =>
    List.rec (motive := fun _ => LabelList) (a :: A) (fun b B ihB =>
      bif Nat.blt a.1 b.1 then a :: ih (b :: B) else bif Nat.beq a.1 b.1 then (a.1, addP a.2 b.2) ::
          ih B else b :: ihB) B) A
/-- One round: neighbours are merged. -/
def pairsL : List LabelList → List LabelList
  | A :: B :: l => mergeL A B :: pairsL l
  | l => l
/-- `n` rounds, then the rest. -/
def mergeAll : ℕ → List LabelList → LabelList
  | 0, l => l.foldr mergeL []
  | n + 1, l => mergeAll n (pairsL l)
/-- The product of two lists, merged. -/
def mulS (A B : LabelList) : LabelList :=
  mergeAll 12 (A.map fun a => B.map fun b => (a.1 + b.1 - 28823037615171174, mulP a.2 b.2))
/-- The product of several lists, merged. -/
def prodS : List LabelList → LabelList
  | [] => [(28823037615171174, [1])]
  | [A] => A
  | A :: l => mulS A (prodS l)
/-- The list of the small products of the group, by merging. -/
def Group.merged (sm : List SmallFactor) (g : Group) : LabelList :=
  mergeAll 12 (g.ts.map fun t => (prodS (t.js.map fun j => (smallAt sm j).A)).map fun e => (e.1,
      scaleL t.o e.2))
/-- The same labels with the same polynomials in the same order; the second list has no entries
without a value, in the first one they are left out. -/
def sameT : LabelList → LabelList → Bool
  | [], B => B.isEmpty
  | a :: A, B => bif a.2.all (· == 0) then sameT A B else bif Nat.beq a.1 (B.headD (0, [])).1 then
      bif eqP a.2 (B.headD (0, [])).2 then bif B.isEmpty then false else sameT A B.tail else false
          else false

section Values
variable {R : Type*} [CommRing R] (z : ℕ → Rˣ) (x : R)
/-- The merged list has the sum of the values. -/
theorem at_mergeL (A B : LabelList) : listAt z x (mergeL A B) = listAt z x A + listAt z x B := by
  induction A generalizing B with
  | nil => rw [show mergeL [] B = B from rfl, show listAt z x [] = 0 from rfl, zero_add]
  | cons a A ih =>
    induction B with
    | nil => rw [show mergeL (a :: A) [] = a :: A from rfl, show listAt z x [] = 0 from rfl,
        add_zero]
    | cons b B ihB =>
      have h : mergeL (a :: A) (b :: B) = bif Nat.blt a.1 b.1 then a :: mergeL A (b :: B) else
        bif Nat.beq a.1 b.1 then (a.1, addP a.2 b.2) :: mergeL A B else b :: mergeL (a :: A) B :=
            rfl
      rw [h]
      cases Nat.blt a.1 b.1 with
      | true => rw [Bool.cond_true, at_cons, ih, at_cons z x a]; ring
      | false =>
        rw [Bool.cond_false]
        cases h1 : Nat.beq a.1 b.1 with
        | true => rw [Bool.cond_true, at_cons, ih, at_cons, at_cons, polyAt_addP,
            Nat.eq_of_beq_eq_true h1]; ring
        | false => rw [Bool.cond_false, at_cons, ihB, at_cons z x b]; ring
/-- A round of merging does not change the sum of the values. -/
theorem at_pairsL (l : List LabelList) : ((pairsL l).map (listAt z x)).sum = (l.map (listAt z
    x)).sum := by
  induction l using pairsL.induct with
  | case1 A B l ih => rw [pairsL, List.map_cons, List.sum_cons, ih, at_mergeL, List.map_cons,
      List.map_cons, List.sum_cons,
      List.sum_cons, add_assoc]
  | case2 l h => rw [pairsL]; exact h
/-- The value of the merged list. -/
theorem at_mergeAll (n : ℕ) (l : List LabelList) : listAt z x (mergeAll n l) = (l.map (listAt z
    x)).sum := by
  induction n generalizing l with
  | zero =>
    rw [mergeAll]
    induction l with
    | nil => rw [List.foldr_nil, listAt, List.map_nil, List.map_nil]
    | cons A l ih => rw [List.foldr_cons, at_mergeL, ih, List.map_cons, List.sum_cons]
  | succ n ih => rw [mergeAll, ih, at_pairsL]
/-- The value of the joined list is the sum of the values. -/
theorem at_flatten (l : List LabelList) : (l.map (listAt z x)).sum = listAt z x l.flatten := by
  induction l with
  | nil => rfl
  | cons A l ih => rw [List.map_cons, List.sum_cons, ih, List.flatten_cons, at_append]
/-- The merged product has the same value. -/
theorem at_mulS (A B : LabelList) : listAt z x (mulS A B) = listAt z x (mulTab A B) := by
  rw [mulS, at_mergeAll, at_flatten, mulTab, List.flatMap_def]
/-! ### The labels of merged lists -/
/-- The labels of the merged list are the labels of the two lists. -/
theorem mem_mergeL {y : ℕ} (A B : LabelList) : y ∈ (mergeL A B).map Prod.fst ↔ y ∈ A.map Prod.fst ∨
    y ∈ B.map Prod.fst := by
  induction A generalizing B with
  | nil => simp [show mergeL [] B = B from rfl]
  | cons a A ih =>
    induction B with
    | nil => simp [show mergeL (a :: A) [] = a :: A from rfl]
    | cons b B ihB =>
      have h : mergeL (a :: A) (b :: B) = bif Nat.blt a.1 b.1 then a :: mergeL A (b :: B) else
        bif Nat.beq a.1 b.1 then (a.1, addP a.2 b.2) :: mergeL A B else b :: mergeL (a :: A) B :=
            rfl
      rw [h]
      cases Nat.blt a.1 b.1 with
      | true => rw [Bool.cond_true, List.map_cons, List.mem_cons, ih, List.map_cons (l := A),
          List.mem_cons, or_assoc]
      | false =>
        rw [Bool.cond_false]
        cases h1 : Nat.beq a.1 b.1 with
        | true =>
          have h2 := Nat.eq_of_beq_eq_true h1
          simp only [Bool.cond_true, List.map_cons, List.mem_cons, ih, ← h2]; tauto
        | false => rw [Bool.cond_false, List.map_cons, List.mem_cons, ihB, List.map_cons (l := B),
            List.mem_cons]; tauto
/-- A round of merging keeps the labels. -/
theorem mem_pairsL {y : ℕ} (l : List LabelList) : (∃ A ∈ pairsL l, y ∈ A.map Prod.fst) ↔ ∃ A ∈ l, y
    ∈ A.map Prod.fst := by
  induction l using pairsL.induct with
  | case1 A B l ih =>
    rw [pairsL]
    constructor
    · rintro ⟨C, hC, hy⟩
      rcases List.mem_cons.mp hC with rfl | hC
      · rcases (mem_mergeL A B).mp hy with h | h
        exacts [⟨A, by simp, h⟩, ⟨B, by simp, h⟩]
      · obtain ⟨C, h1, h2⟩ := ih.mp ⟨C, hC, hy⟩; exact ⟨C, by simp [h1], h2⟩
    · rintro ⟨C, hC, hy⟩
      rcases List.mem_cons.mp hC with rfl | hC
      · exact ⟨_, List.mem_cons_self, (mem_mergeL C B).mpr (.inl hy)⟩
      rcases List.mem_cons.mp hC with rfl | hC
      · exact ⟨_, List.mem_cons_self, (mem_mergeL A C).mpr (.inr hy)⟩
      · obtain ⟨C, h1, h2⟩ := ih.mpr ⟨C, hC, hy⟩; exact ⟨C, List.mem_cons_of_mem _ h1, h2⟩
  | case2 l h => rw [pairsL]; exact h
/-- All rounds of merging keep the labels. -/
theorem mem_mergeAll {y : ℕ} (n : ℕ) (l : List LabelList) : y ∈ (mergeAll n l).map Prod.fst ↔ ∃ A ∈
    l, y ∈ A.map Prod.fst := by
  induction n generalizing l with
  | zero =>
    rw [mergeAll]
    induction l with
    | nil => simp
    | cons A l ih =>
      rw [List.foldr_cons, mem_mergeL, ih]
      constructor
      · rintro (h | ⟨C, h1, h2⟩)
        exacts [⟨A, List.mem_cons_self, h⟩, ⟨C, List.mem_cons_of_mem _ h1, h2⟩]
      · rintro ⟨C, hC, hy⟩
        rcases List.mem_cons.mp hC with rfl | hC
        exacts [.inl hy, .inr ⟨C, hC, hy⟩]
  | succ n ih => rw [mergeAll, ih, mem_pairsL]
/-- The labels of a product are the sums of the labels, minus the label of 1. -/
theorem mem_mulTab {y : ℕ} {A B : LabelList} : y ∈ (mulTab A B).map Prod.fst ↔
    ∃ a ∈ A.map Prod.fst, ∃ b ∈ B.map Prod.fst, a + b - 28823037615171174 = y := by
  simp only [mulTab, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
/-- The merged product has the labels of the product. -/
theorem mem_mulS {y : ℕ} {A B : LabelList} : y ∈ (mulS A B).map Prod.fst ↔ y ∈ (mulTab A B).map
    Prod.fst := by
  rw [mulS, mem_mergeAll, mem_mulTab]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, List.mem_map.mpr ⟨b, hb, rfl⟩, rfl⟩
/-- The merged product of several lists has the labels of the product. -/
theorem mem_prodS {y : ℕ} (l : List LabelList) : y ∈ (prodS l).map Prod.fst ↔ y ∈ (prodT l).map
    Prod.fst := by
  induction l using prodS.induct generalizing y with
  | case1 => rfl
  | case2 A =>
    rw [prodS, prodT, mem_mulTab]
    constructor
    · exact fun h => ⟨y, h, 28823037615171174, by simp [prodT], Nat.add_sub_cancel _ _⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain rfl : b = 28823037615171174 := by simpa [prodT] using hb
      rwa [Nat.add_sub_cancel]
  | case3 A l h ih =>
    rw [prodS, mem_mulS, prodT, mem_mulTab, mem_mulTab]
    · simp only [ih]
    · exact h
/-- The test of a product looks only at the labels of the second list. -/
theorem okMul_labels {A B B' : LabelList} (h : okMul A B = true) (hB : ∀ y ∈ B'.map Prod.fst, y ∈
    B.map Prod.fst) :
    okMul A B' = true := by
  rw [okMul, List.all_eq_true] at h ⊢
  refine fun a ha => List.all_eq_true.mpr fun b hb => ?_
  obtain ⟨c, hc, h1⟩ := List.mem_map.mp (hB b.1 (List.mem_map.mpr ⟨b, hb, rfl⟩))
  rw [← h1]; exact List.all_eq_true.mp (h a ha) c hc
/-- The merged product of several lists has the same value. -/
theorem at_prodS {l : List LabelList} (h : okProd l = true) : listAt z x (prodS l) = listAt z x
    (prodT l) := by
  induction l using prodS.induct with
  | case1 => rfl
  | case2 A =>
    rw [okProd, Bool.and_eq_true] at h
    have h1 : listAt z x (prodT []) = 1 := by
      rw [prodT, at_cons, listAt, List.map_nil, List.sum_nil, polyAt_cons, polyAt_nil, mul_zero,
          add_zero, add_zero, Int.cast_one, one_mul,
        lab, show ((List.range 14).map fun i => z i ^ ((digitAt 28823037615171174 i : ℤ) - 6)) =
            (List.range 14).map fun _ => 1 from
          List.map_congr_left fun i hi => by
            have h2 : ∀ i ∈ List.range 14, digitAt 28823037615171174 i = 6 := by decide +kernel
            rw [h2 i hi]; simp]
      simp
    rw [prodS, prodT, at_mulT z x h.1, h1, mul_one]
  | case3 A l hl ih =>
    rw [okProd, Bool.and_eq_true] at h
    rw [prodS, at_mulS, at_mulT z x (okMul_labels h.1 fun y hy => (mem_prodS l).mp hy), ih h.2,
        prodT, at_mulT z x h.1]
    exact hl
/-- Lists that pass the test have the same value. -/
theorem at_sameT {A B : LabelList} (h : sameT A B = true) : listAt z x A = listAt z x B := by
  have h0 {c : List ℤ} (hc : c.all (· == 0) = true) : polyAt c x = 0 := by
    induction c with
    | nil => exact polyAt_nil x
    | cons u c ih =>
      rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hc
      rw [polyAt_cons, hc.1, ih hc.2, Int.cast_zero, mul_zero, add_zero]
  induction A generalizing B with
  | nil => rw [sameT, List.isEmpty_iff] at h; rw [h]
  | cons a A ih =>
    rw [sameT] at h
    cases h1 : a.2.all (· == 0) with
    | true => rw [h1, Bool.cond_true] at h; rw [at_cons, h0 h1, zero_mul, zero_add, ih h]
    | false =>
      rw [h1, Bool.cond_false] at h
      cases B with
      | nil => simp at h
      | cons b B =>
        rw [List.headD_cons, List.tail_cons] at h
        cases h2 : Nat.beq a.1 b.1 with
        | false => simp [h2] at h
        | true => cases h3 : eqP a.2 b.2 with
          | false => simp [h2, h3] at h
          | true =>
            simp only [h2, h3, Bool.cond_true, List.isEmpty_cons, Bool.cond_false] at h
            rw [at_cons, at_cons, ih h, polyAt_eqP _ h3, Nat.eq_of_beq_eq_true h2]
/-- The value of a list times an integer. -/
theorem at_scale (o : ℤ) (A : LabelList) : listAt z x (A.map fun e => (e.1, scaleL o e.2)) = (o : R)
    * listAt z x A := by
  induction A with
  | nil => rw [List.map_nil, listAt, List.map_nil, List.sum_nil, mul_zero]
  | cons a A ih => rw [List.map_cons, at_cons, ih, at_cons, polyAt_scaleL]; ring
/-- The merged list of a group has the value of its list. -/
theorem at_merged {sm : List SmallFactor} {g : Group} (hg : g.ok sm = true) : listAt z x (g.merged
    sm) = listAt z x (g.table sm) := by
  rw [Group.merged, at_mergeAll, Group.table, at_norm, List.flatMap_def, ← at_flatten, List.map_map,
      List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have h1 := List.all_eq_true.mp hg t ht
  rw [Bool.and_eq_true] at h1
  rw [Function.comp_apply, Function.comp_apply, at_scale, at_scale, at_prodS z x h1.2]
end Values
/-- **The stored list `A` of a group has the value of its small products.** -/
theorem Group.merged_value {sm : List SmallFactor} (h : ∀ s ∈ sm, s.Holds mask D d) {g : Group} (hg
    : g.ok sm = true) {A : LabelList}
    (hA : sameT (g.merged sm) A = true) : HasValue d A g.q (g.rest mask D d sm) := by
  rw [HasValue, ← at_sameT _ _ hA, at_merged _ _ hg]; exact Group.table_value h hg

/-! ### Lines of a group as sources -/
/-- **A line of the largest factor as a source**, with the exponents `M` of the monomial and the
list `A` of the group as stored lists; `a` is a common divisor, the note `L` is the list times
`o / a`. -/
theorem line_source_list {sm : List SmallFactor} {g : Group} {A : LabelList} (hA : HasValue d A g.q
    (g.rest mask D d sm))
    {v : List (Word.Point 4)} {t : PackedTest.Blk} {b : ℕ → ℕ} {q' r : ℚ}
    (ht : (monomial b : HostLabels) * labelValue d t = (q' : ℝ) • lineLabels mask D d g.x v) {M :
        List ℕ}
    (hM : (List.range 14).all (fun i => Nat.beq (b i) (M.getD i 0)) = true) {o a : ℤ} (ha : a ≠ 0)
        {L : LabelList}
    (hL : okList (fun i => M.getD i 0) o A (L.map fun e => (e.1, scaleL a e.2)) = true) (hr : a * r
        = o * g.q * q') :
    factorOf d L * labelValue d t = (r : ℝ) • ((nine⁻¹ : HostLabelsˣ) * (g.rest mask D d sm *
        lineLabels mask D d g.x v)) := by
  have h1 : (monomial b : HostLabelsˣ) = monomial fun i => M.getD i 0 := by
    rw [LastRegister.monomial_eq, LastRegister.monomial_eq]
    exact Finset.prod_congr rfl fun i hi => by
      rw [Nat.eq_of_beq_eq_true (List.all_eq_true.mp hM i (List.mem_range.mpr (Finset.mem_range.mp
          hi)))]
  rw [h1, Algebra.smul_def] at ht
  rw [HasValue, Algebra.smul_def] at hA
  have h2 : (a : HostLabels) = algebraMap ℝ HostLabels a := (map_intCast _ _).symm
  have h3 : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have h4 := list_factor (d := d) hL
  rw [factorOf_scale, hA] at h4
  have h5 : (o : HostLabels) = algebraMap ℝ HostLabels o := (map_intCast _ _).symm
  have h6 : algebraMap ℝ HostLabels a * algebraMap ℝ HostLabels (r : ℝ) =
      algebraMap ℝ HostLabels o * algebraMap ℝ HostLabels (g.q : ℝ) * algebraMap ℝ HostLabels (q' :
          ℝ) := by
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1; exact_mod_cast hr
  refine smul_right_injective _ h3 ?_
  change (a : ℝ) • (factorOf d L * labelValue d t) = (a : ℝ) • ((r : ℝ) • _)
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← h2, h4, h5, h2, ←
      mul_assoc (algebraMap ℝ HostLabels _) (algebraMap ℝ HostLabels _) (_ * _),
    h6, Units.val_mul]
  linear_combination ((nine⁻¹ : HostLabelsˣ) : HostLabels) * algebraMap ℝ HostLabels o * algebraMap
      ℝ HostLabels g.q *
    g.rest mask D d sm * ht
/-- One more small factor with its list. -/
theorem holds_cons {x : ReadingFactor} {q : ℚ} {A : LabelList} {l : List SmallFactor} (h : HasValue
    d A q (factorLabels mask D d x))
    (hl : ∀ s ∈ l, s.Holds mask D d) : ∀ s ∈ (⟨x, q, A⟩ :: l : List SmallFactor), s.Holds mask D d
        :=
  List.forall_mem_cons.mpr ⟨h, hl⟩
/-- No small factors. -/
theorem holds_nil : ∀ s ∈ ([] : List SmallFactor), s.Holds mask D d := fun _ h => absurd h
    List.not_mem_nil

variable (d) in
/-- What the source `g` stands for: `r` times the value `P`, up to the common monomial. -/
def Says (T : Table) (r : ℚ) (g : ℕ × List (ℕ × List ℤ)) (P : HostLabels) : Prop :=
  factorOf d g.2 * labelValue d (T.reg g.1).2.2 = (r : ℝ) • ((nine⁻¹ : HostLabelsˣ) * P)
variable {T : Table} {r : ℚ} {sm : List SmallFactor} {gs : Sources} {bs : List Block}
/-- No sources for no blocks. -/
theorem says_nil : List.Forall₂ (Says d T r) [] (([] : List Block).flatMap (Block.values mask D d
    sm)) := .nil
/-- The source of a word before the others. -/
theorem says_word {κ : ReadingTerm} {g : ℕ × List (ℕ × List ℤ)} (h : Says d T r g (termLabels mask D
    d κ))
    (ih : List.Forall₂ (Says d T r) gs (bs.flatMap (Block.values mask D d sm))) :
    List.Forall₂ (Says d T r) (g :: gs) ((Block.word κ :: bs).flatMap (Block.values mask D d sm)) :=
        .cons h ih
/-- The sources of the lines of a group before the others. -/
theorem says_group {G : Group} {vs : List (List (Word.Point 4))} (e : factorWords G.x = vs) {gs' :
    Sources}
    (h : List.Forall₂ (Says d T r) gs' (vs.map fun v => G.rest mask D d sm * lineLabels mask D d G.x
        v))
    (ih : List.Forall₂ (Says d T r) gs (bs.flatMap (Block.values mask D d sm))) :
    List.Forall₂ (Says d T r) (gs' ++ gs) ((Block.group G :: bs).flatMap (Block.values mask D d
        sm)) := by
  subst e
  rw [List.flatMap_cons]
  exact List.rel_append h ih
/-- **The list of a factor from the registers of its lines** `vs`. -/
theorem small_of_lines {q : ℚ} {x : ReadingFactor} {vs : List (List (Word.Point 4))} (e :
    factorWords x = vs) {As : List LabelList}
    (h : List.Forall₂ (fun A v => HasValue d A q (lineLabels mask D d x v)) As vs) {A : LabelList}
        (hA : norm As.flatten = A) :
    HasValue d A q (factorLabels mask D d x) := small_value (by rwa [e]) hA

/-! ### A register divided by the common divisor of its numbers -/
/-- The part `p` finds that the register `i` is the register `j` times `c`. -/
def okScale (j i : ℕ) (c : ℤ) (p : Part) : Bool :=
  match hparts [p] [(j, [(j, 0, [1])])] with
  | some S => match S.lookup i with
    | some [t] => Nat.beq t.1 j && Nat.beq t.2.1 0 && eqP t.2.2 [c]
    | _ => false
  | none => false
/-- What the test means for the values. -/
theorem scaled {T : Table} {N i j : ℕ} {c : ℤ} {p : Part} (hr : okReg N (T.reg j) = true) (ht :
    Tested T [p])
    (h : okScale j i c p = true) : labelValue d (T.reg i).2.2 = (c : HostLabels) * labelValue d
        (T.reg j).2.2 := by
  unfold okScale at h
  split at h
  · next S hS =>
    split at h
    · next t hc =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have h4 : KnownH T [(j, [(j, 0, [1])])] := fun y hy => by
        obtain rfl := List.mem_singleton.mp hy
        refine ⟨(okReg_spec hr).1, ?_⟩
        have h5 : polX [1] = 1 := by simp [polX, polyAt_cons, polyAt_nil]
        rw [comb, List.map_singleton, List.sum_singleton, h5, one_smul, shiftS_zero]
      obtain ⟨l1, l2, h5, -⟩ := List.lookup_eq_some_iff.mp hc
      obtain ⟨-, h6⟩ := hparts_spec ht h4 hS (i, [t]) (by simp [h5])
      rw [comb, List.map_singleton, List.sum_singleton, Nat.eq_of_beq_eq_true h1,
          Nat.eq_of_beq_eq_true h2, shiftS_zero] at h6
      rw [labelValue_eq, labelValue_eq]
      change rd _ _ (T.st i) = _ * rd _ _ (T.st j)
      rw [show T.st i = polX t.2.2 • T.st j from h6, rd_smul, polyAt_eqP _ h3, polyAt_cons,
          polyAt_nil, mul_zero, add_zero]
    · cases h
  · cases h
/-- **The value of the divided register**: `t` is the register of a run, the register `j` is `t`
divided by `c`. -/
theorem scaled_value {T : Table} {N i j : ℕ} {c : ℤ} {p : Part} {b : ℕ → ℕ} {q q' : ℚ} {P :
    HostLabels}
    (h : (monomial b : HostLabels) * labelValue d (T.reg i).2.2 = (q : ℝ) • P)
    (hr : okReg N (T.reg j) = true) (ht : Tested T [p]) (hs : okScale j i c p = true) (hc : c ≠ 0)
        (hq : c * q' = q) :
    (monomial b : HostLabels) * labelValue d (T.reg j).2.2 = (q' : ℝ) • P := by
  have h2 : (c : HostLabels) = algebraMap ℝ HostLabels c := (map_intCast _ _).symm
  have h3 : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [scaled hr ht hs, mul_left_comm, h2, ← Algebra.smul_def, ← hq, Rat.cast_mul, Rat.cast_intCast,
      mul_smul] at h
  exact smul_right_injective _ h3 h

/-! ### The test of the blocks, one after the other -/
/-- No blocks. -/
theorem ok_nil {sm : List SmallFactor} : ([] : List Block).all (Block.ok sm) = true := rfl
/-- The test for a word before the others. -/
theorem ok_word {sm : List SmallFactor} {κ : ReadingTerm} {bs : List Block} (h : bs.all (Block.ok
    sm) = true) :
    (Block.word κ :: bs).all (Block.ok sm) = true := by rw [List.all_cons, h]; rfl
/-- The test for a group before the others. -/
theorem ok_group {sm : List SmallFactor} {g : Group} {bs : List Block} (hg : g.ok sm = true) (h :
    bs.all (Block.ok sm) = true) :
    (Block.group g :: bs).all (Block.ok sm) = true := by rw [List.all_cons, h, Bool.and_true]; exact
        hg
end
end QED.FourLoop.LineTrace.PackedSound.Groups
