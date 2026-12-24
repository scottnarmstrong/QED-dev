/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.ThreeLoopE.SetEI1H8Table

/-!
# Values of glued words as formal sums, with the roots that occur

`H8.wordSym` computes the value at infinity of a word in the letters `U i` that is continued through
the roots `-U a`. A root is used only if its letter occurs in the part of the word at hand. The
letters of the result are numbers: `n < 512` is the letter `Λ n` of a given table, `n + 512` the
same letter in a power of a logarithm, and larger numbers are the expressions in `U` themselves
(`H8.ext`). `look` replaces an expression by its number in the table.

* `H8.gluesV_sub`: roots that do not occur do not change the value.
* `H8.wordSym_value`, `H8.wordSym_eq`: soundness.
-/

@[expose] public section

open Set Filter Topology QED.Polylog

namespace QED.ThreeLoopE.H8

/-! ### Values and roots -/

theorem gluesV_base (t : ℝ) : ∀ (o : ℝ) (L : List ℝ),
    gluesV (o - t) (L.map (· - t)) = gluesV o L
  | _, [] => rfl
  | o, a :: L => by
    rw [List.map_cons, gluesV, gluesV, gluesV_base t a L, sub_sub_sub_cancel_right]

/-- Roots that do not occur do not change the value at infinity. -/
theorem gluesV_sub {L L' w : List ℝ} (hL : (0 :: L).Pairwise (· < ·))
    (hL' : (0 :: L').Pairwise (· < ·)) (hs : ∀ x ∈ L', x ∈ L) (hw : ∀ x ∈ w, H8Let L' x) :
    gluesV 0 L w = gluesV 0 L' w := by
  refine (h8_glues_atTop hL fun x hx => (hw x hx).imp id (hs _)).unique_atTop
    ((h8_glues_atTop hL' hw).congr ?_)
  have hf : ∀ᶠ u : ℝ in atTop, u ∉ L := by
    obtain ⟨b, hb⟩ := L.toFinset.finite_toSet.bddAbove
    filter_upwards [eventually_gt_atTop b] with u hu h
    exact (hb (by simpa using h)).not_gt hu
  filter_upwards [hf, eventually_gt_atTop 0] with u h1 h0
  exact (h8_glues_sub hL hL' hs hw h0 h1).symm

/-! ### Numbers of letters -/

/-- The letter `U i - U o`. -/
def enc (o i : ℕ) : ℕ := 1024 + 16 * o + i

/-- The letter `(U i - U o) / (U i - U a)`. -/
def encQ (o a i : ℕ) : ℕ := 4096 + 256 * a + 16 * o + i

/-- The letter in a power of a logarithm; the letter `one` stays, since its logarithm is `0`. -/
def mark (one n : ℕ) : ℕ := bif Nat.blt n 512 && !Nat.beq n one then n + 512 else n

/-- Values of all numbers. -/
noncomputable def ext (Λ U : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < 512 then Λ n else if n < 1024 then Λ (n - 512) else if n < 4096 then
    U (n % 16) - U ((n - 1024) / 16) else
    (U (n % 16) - U (n / 16 % 16)) / (U (n % 16) - U ((n - 4096) / 256))

variable {Λ U : ℕ → ℝ} {look : ℕ → ℕ} {O M v : List ℕ} {o a i one : ℕ}

theorem ext_enc (ho : o < 16) (hi : i < 16) : ext Λ U (enc o i) = U i - U o := by
  have h1 : (1024 + 16 * o + i) % 16 = i := by omega
  have h2 : (1024 + 16 * o + i - 1024) / 16 = o := by omega
  rw [ext, enc, h1, h2]
  split_ifs <;> first | omega | rfl

theorem ext_encQ (ho : o < 16) (hi : i < 16) :
    ext Λ U (encQ o a i) = (U i - U o) / (U i - U a) := by
  have h1 : (4096 + 256 * a + 16 * o + i) % 16 = i := by omega
  have h2 : (4096 + 256 * a + 16 * o + i) / 16 % 16 = o := by omega
  have h3 : (4096 + 256 * a + 16 * o + i - 4096) / 256 = a := by omega
  rw [ext, encQ, h1, h2, h3]
  split_ifs <;> first | omega | rfl

theorem ext_mark (n : ℕ) : ext Λ U (mark one n) = ext Λ U n := by
  rw [mark]
  cases h : Nat.blt n 512 && !Nat.beq n one with
  | false => rfl
  | true =>
    have h' : n < 512 := by simpa using (Bool.and_eq_true_iff.1 h).1
    rw [Bool.cond_true, ext, ext, ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left h', Nat.add_sub_cancel]

theorem enc_mod (hi : i < 16) : enc o i % 16 = i := by rw [enc]; omega

/-! ### The formal sum of a word -/

/-- The root `-U a` in letters measured from `-U o`. -/
def rootTab (look : ℕ → ℕ) (one o a : ℕ) : RootTable where
  root := mark one (look (enc a o))
  one := one
  vanish n := Nat.beq (n % 16) a
  zero n := Nat.beq (n % 16) o
  quot n := look (encQ o a (n % 16))
  shift n := enc a (n % 16)

/-- The value at infinity of a word, for the possible roots `O` in increasing order. -/
def wordSym (look : ℕ → ℕ) (one : ℕ) : List ℕ → ℕ → List ℕ → WordSum
  | [], _, w => symInf (w.map look)
  | a :: O, o, w => bif w.any fun n => Nat.beq (n % 16) a then
      symGlue (rootTab look one o a) (wordSym look one O a) w else wordSym look one O o w

theorem exists_map {f : ℕ → ℕ} : ∀ {x : List ℕ}, (∀ i ∈ x, i ∈ v.map f) →
    ∃ y : List ℕ, (∀ j ∈ y, j ∈ v) ∧ y.map f = x
  | [], _ => ⟨[], by simp, rfl⟩
  | i :: x, h => by
    obtain ⟨j, hj, e⟩ := List.mem_map.1 (h i List.mem_cons_self)
    obtain ⟨y, hy, e'⟩ := exists_map fun i hi => h i (List.mem_cons_of_mem _ hi)
    exact ⟨j :: y, List.forall_mem_cons.2 ⟨hj, hy⟩, by rw [List.map_cons, e, e']⟩

/-- The table of a root is correct. -/
theorem rootTab_ok (hl : ∀ n, ext Λ U (look n) = ext Λ U n) (h1 : ext Λ U one = 1)
    (ho : o < 16) (ha : a < 16) (hoa : U a < U o)
    (hv : ∀ i ∈ v, i < 16 ∧ (U i = U a → i = a) ∧ (U i = U o → i = o)) :
    (rootTab look one o a).Ok (ext Λ U) (v.map (enc o)) ∧
      ext Λ U (rootTab look one o a).root = U o - U a := by
  have hr : ext Λ U (mark one (look (enc a o))) = U o - U a := by rw [ext_mark, hl, ext_enc ha ho]
  refine ⟨⟨(sub_pos.2 hoa).trans_eq hr.symm, h1, ?_, ?_, ?_⟩, hr⟩ <;>
    refine List.forall_mem_map.2 fun i hi => ?_ <;> obtain ⟨h16, hia, hio⟩ := hv i hi <;>
    simp only [hr, ext_enc ho h16, rootTab, enc_mod h16]
  · rw [Nat.beq_eq]
    exact ⟨fun h => by rw [h]; ring, fun h => hia (by linarith)⟩
  · rw [Nat.beq_eq]
    exact ⟨fun h => by rw [h]; ring, fun h => hio (by linarith)⟩
  · intro _
    rw [hl, ext_encQ ho h16]
    congr 1; ring

/-- **Soundness.** `M` contains the roots that occur. -/
theorem wordSym_value (hl : ∀ n, ext Λ U (look n) = ext Λ U n) (h1 : ext Λ U one = 1) :
    ∀ {O : List ℕ} {o : ℕ} {M v : List ℕ}, O.Nodup → (∀ a ∈ O, a < 16) → o < 16 → M.Sublist O →
      (o :: M).Pairwise (fun a b => U b < U a) →
      (∀ i ∈ v, i < 16 ∧ (i ∈ M ∨ i ∉ O ∧ (i = o ∨ U o < U i))) →
      symVal (ext Λ U) (wordSym look one O o (v.map (enc o))) =
        gluesV (-U o) (M.map fun a => -U a) (v.map fun i => U i - U o)
  | [], o, M, v, _, _, ho, hM, _, hv => by
    obtain rfl := List.sublist_nil.1 hM
    rw [wordSym, symInf_value, List.map_nil, gluesV, List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    rw [Function.comp_apply, Function.comp_apply, hl, ext_enc ho (hv i hi).1]
  | a :: O, o, M, v, hn, hO, ho, hM, hp, hv => by
    have ha : a < 16 := hO a List.mem_cons_self
    have hO' : ∀ a ∈ O, a < 16 := fun b hb => hO b (List.mem_cons_of_mem _ hb)
    have hn' := List.nodup_cons.1 hn
    have hany : ((v.map (enc o)).any fun n => Nat.beq (n % 16) a) = true ↔ a ∈ v := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨n, hm, he⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
        rw [enc_mod (hv i hi).1, Nat.beq_eq] at he
        exact he ▸ hi
      · exact fun h => ⟨_, List.mem_map_of_mem h, by rw [enc_mod ha, Nat.beq_eq]⟩
    rw [wordSym]
    by_cases hav : a ∈ v
    · rw [hany.2 hav, Bool.cond_true]
      have haM : a ∈ M := (hv a hav).2.resolve_right fun h => h.1 List.mem_cons_self
      obtain ⟨M', rfl⟩ : ∃ M', M = a :: M' := by
        cases hM with
        | cons _ h => exact absurd (h.subset haM) hn'.1
        | cons_cons _ h => exact ⟨_, rfl⟩
      have hM' : M'.Sublist O := by simpa using hM
      have hoa : U a < U o := List.rel_of_pairwise_cons hp List.mem_cons_self
      have hpa := hp.of_cons
      have hv' : ∀ i ∈ v, i < 16 ∧ (i ∈ M' ∨ i ∉ O ∧ (i = a ∨ U a < U i)) := fun i hi => by
        refine ⟨(hv i hi).1, ?_⟩
        rcases (hv i hi).2 with h | ⟨h, h2⟩
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr ⟨hn'.1, .inl rfl⟩
          · exact .inl h
        · refine .inr ⟨fun h' => h (List.mem_cons_of_mem _ h'), .inr ?_⟩
          rcases h2 with rfl | h2
          exacts [hoa, hoa.trans h2]
      have hS : ∀ i ∈ v, i < 16 ∧ (U i = U a → i = a) ∧ (U i = U o → i = o) := fun i hi => by
        refine ⟨(hv i hi).1, fun e => ?_, fun e => ?_⟩
        · rcases (hv' i hi).2 with h | ⟨-, h | h⟩
          · exact absurd e (List.rel_of_pairwise_cons hpa h).ne
          · exact h
          · exact absurd e h.ne'
        · rcases (hv i hi).2 with h | ⟨-, h | h⟩
          · exact absurd e (List.rel_of_pairwise_cons hp h).ne
          · exact h
          · exact absurd e h.ne'
      obtain ⟨hT, hr⟩ := rootTab_ok (Λ := Λ) (one := one) hl h1 ho ha hoa hS
      rw [symGlue_value hT (fun _ h => h) (S' := v.map (enc a))
        (W := gluesV (-U a) (M'.map fun a => -U a)) ?_ ?_, hr, List.map_cons, gluesV,
        show -U a - -U o = U o - U a by ring, List.map_map]
      · refine congrArg _ (List.map_congr_left fun i hi => ?_)
        exact ext_enc ho (hv i hi).1
      · refine List.forall_mem_map.2 fun i hi => ?_
        have h16 := (hv i hi).1
        change enc a (enc o i % 16) ∈ _ ∧ ext Λ U (enc a (enc o i % 16)) = _
        rw [hr, ext_enc ho h16, enc_mod h16, ext_enc ha h16]
        exact ⟨List.mem_map_of_mem hi, by ring⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := exists_map hx
        rw [wordSym_value hl h1 hn'.2 hO' ha hM' hpa fun i hi => hv' i (hy i hi), List.map_map]
        refine congrArg _ (List.map_congr_left fun i hi => ?_)
        exact (ext_enc ha (hv i (hy i hi)).1).symm
    · rw [Bool.eq_false_iff.2 fun h => hav (hany.1 h), Bool.cond_false]
      have hskip (M' : List ℕ) (hM' : M'.Sublist O) (hp' : (o :: M').Pairwise (U · > U ·))
          (h : ∀ i ∈ v, i ∈ M → i ∈ M') := wordSym_value (v := v) hl h1 hn'.2 hO' ho hM' hp'
        fun i hi => ⟨(hv i hi).1, (hv i hi).2.imp (h i hi)
          fun h' => ⟨fun h'' => h'.1 (List.mem_cons_of_mem _ h''), h'.2⟩⟩
      cases hM with
      | cons _ h => exact hskip M h hp fun _ _ h => h
      | cons_cons _ h =>
        rename_i M'
        have hv2 : ∀ i ∈ v, i ∈ a :: M' → i ∈ M' := fun i hi h' =>
          (List.mem_cons.1 h').resolve_left fun e => hav (e ▸ hi)
        have hp' : (o :: M').Pairwise (U · > U ·) :=
          hp.sublist ((List.sublist_cons_self a M').cons_cons o)
        rw [hskip M' h hp' hv2]
        have key (M : List ℕ) (hp : (o :: M).Pairwise (U · > U ·)) :
            (0 :: (M.map fun a => -U a).map (· - -U o)).Pairwise (· < ·) := by
          rw [List.map_map]
          have := hp.map (S := (· < ·)) (fun a => -U a - -U o) fun a b h => by linarith
          simpa [Function.comp_def] using this
        rw [← gluesV_base (-U o) (-U o) (M'.map _), ← gluesV_base (-U o) (-U o) ((a :: M').map _),
          sub_self]
        refine (gluesV_sub (key _ hp) (key _ hp') (fun x hx => ?_) ?_).symm
        · rw [List.map_map] at hx ⊢
          exact List.map_subset _ (List.subset_cons_self a M') hx
        · refine List.forall_mem_map.2 fun i hi => ?_
          rcases (hv i hi).2 with h' | ⟨-, rfl | h'⟩
          · refine .inr ?_
            rw [List.map_map]
            exact List.mem_map.2 ⟨i, hv2 i hi h', by simp; ring⟩
          · exact .inl (sub_self _).ge
          · exact .inl (sub_pos.2 h').le

/-! ### Words of a table -/

/-- The word has letters below 16, and its roots are in the order `O`, which is known for the pairs
in `P`. -/
def wordOk (O : List ℕ) (P : List (ℕ × ℕ)) (w : List ℕ) : Bool :=
  (w.all (Nat.blt · 16)) && decide ((O.filter w.contains).Pairwise fun a b => (a, b) ∈ P)

/-- **The value of a word of the table as a formal sum.** -/
theorem wordSym_eq {Z : Finset ℝ} {N O : List ℕ} {P : List (ℕ × ℕ)} (h : H8Letters Z U N)
    (hl : ∀ n, ext Λ U (look n) = ext Λ U n) (h1 : ext Λ U one = 1) (hn : O.Nodup)
    (hO : ∀ a ∈ O, a < 16) (hON : ∀ i, i ∈ O ↔ i ∈ N) (hP : ∀ p ∈ P, U p.2 < U p.1) {w : List ℕ}
    (hw : wordOk O P w = true) :
    symVal (ext Λ U) (wordSym look one O 0 (w.map (enc 0))) =
      gluesV 0 (Z.sort (· ≤ ·)) (w.map U) := by
  rw [wordOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff] at hw
  have hneg : ∀ i ∈ N, U i < 0 := fun i hi => by linarith [h.roots _ (h.root i hi)]
  have hm : ∀ i ∈ w, i ∈ N → i ∈ O.filter w.contains := fun i hi hN =>
    List.mem_filter.2 ⟨(hON i).2 hN, by simpa using hi⟩
  have hlet : ∀ i ∈ w, i ∈ O.filter w.contains ∨ i ∉ O ∧ (i = 0 ∨ U 0 < U i) := fun i hi => by
    by_cases hN : i ∈ N
    · exact .inl (hm i hi hN)
    · refine .inr ⟨fun h' => hN ((hON i).1 h'), ?_⟩
      rcases eq_or_ne i 0 with h0 | h0
      exacts [.inl h0, .inr (h.zero ▸ h.pos i h0 hN)]
  have hp : (0 :: O.filter w.contains).Pairwise fun a b => U b < U a :=
    List.pairwise_cons.2 ⟨fun a ha => h.zero ▸ hneg a ((hON a).1 (List.mem_filter.1 ha).1),
      hw.2.imp fun h => hP _ h⟩
  rw [wordSym_value hl h1 hn hO (by norm_num) List.filter_sublist hp
    fun i hi => ⟨by simpa using hw.1 i hi, hlet i hi⟩]
  simp only [h.zero, neg_zero, sub_zero]
  refine (gluesV_sub (h8_sort h.roots) ?_ ?_ ?_).symm
  · have := hp.map (S := (· < ·)) (fun a => -U a) fun a b h => by linarith
    simpa [h.zero] using this
  · refine List.forall_mem_map.2 fun a ha => (Finset.mem_sort _).2 ?_
    exact h.root a ((hON a).1 (List.mem_filter.1 ha).1)
  · refine List.forall_mem_map.2 fun i hi => ?_
    rcases hlet i hi with h' | ⟨-, rfl | h'⟩
    · exact .inr (List.mem_map_of_mem (f := fun a => -U a) h')
    · exact .inl h.zero.ge
    · exact .inl (h.zero ▸ h').le

end QED.ThreeLoopE.H8

end
