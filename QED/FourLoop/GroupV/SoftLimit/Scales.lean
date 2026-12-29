/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Combinatorics.Hall.Basic
public import QED.FourLoop.GroupV.SoftLimit.Counting

/-!
# Products of scales over the gaps

* `prod_sq_le_prod_topScale`: the product of the squares of the scales of the integrated photons is
  bounded by the product of the largest scales over the gaps, with a gain for each small photon.
* `card_softGaps_eq_cases`: the words with a soft crossing photon for which the count of `Counting`
  is an equality.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

/-- If for each threshold `M` there are at most as many gaps below `M` as ends below `M`, the
product over the ends is at most the product over the gaps. By the marriage theorem each gap gets
an end of its own that is not larger. -/
private theorem prod_le_prod_of_counts {α β : Type} (G : Finset α) (E : Finset β)
    (a : α → ℝ) (b : β → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1)
    (hcount : ∀ M : ℝ, 0 ≤ M →
      (G.filter fun e => a e ≤ M).card ≤ (E.filter fun j => b j ≤ M).card) :
    (∏ j ∈ E, b j) ≤ ∏ e ∈ G, a e := by
  let neighbors (e : G) := E.filter fun j => b j ≤ a e
  have hall (s : Finset G) : s.card ≤ (s.biUnion neighbors).card := by
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    obtain ⟨e, he, hmax⟩ := s.exists_max_image (fun e : G => a e) hs
    have hsub : s.image Subtype.val ⊆ G.filter (fun x => a x ≤ a e) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨y.property, hmax y hy⟩
    calc
      s.card = (s.image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (G.filter fun x => a x ≤ a e).card := Finset.card_le_card hsub
      _ ≤ (neighbors e).card := hcount (a e) (ha e)
      _ ≤ (s.biUnion neighbors).card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem neighbors he)
  obtain ⟨m, hm, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective neighbors).mp hall
  have hmatch (e : G) : m e ∈ E ∧ b (m e) ≤ a e := Finset.mem_filter.mp (hmem e)
  have hused : G.attach.image m ⊆ E := by
    intro j hj
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hj
    exact (hmatch e).1
  calc
    (∏ j ∈ E, b j) ≤ ∏ j ∈ G.attach.image m, b j :=
      Finset.prod_le_prod_of_subset_of_le_one₀ hused (fun j _ => (hb j).1) (fun j _ _ => (hb j).2)
    _ = ∏ e ∈ G.attach, b (m e) := Finset.prod_image hm.injOn
    _ ≤ ∏ e ∈ G.attach, a e :=
      Finset.prod_le_prod₀ (fun e _ => (hb (m e)).1) (fun e _ => (hmatch e).2)
    _ = ∏ e ∈ G, a e := Finset.prod_attach G a

/-- The photons with a scale of at most `M`. -/
private def smallPhotons (u : Times) (M : ℝ) : Finset Photon := Finset.univ.filter fun i => u i ≤ M

/-- The photons with a scale of at most `M`. -/
private theorem mem_smallPhotons {u : Times} {M : ℝ} {i : Photon} : i ∈ smallPhotons u M ↔
    u i ≤ M := by
  simp [smallPhotons]

/-- The largest scale over a gap is not negative. -/
private theorem topScale_nonneg (u : Times) (v : List (Point 4)) (e : ℕ) : 0 ≤ topScale u v e :=
  (Finset.le_fold_max (s := photonsOver v e) (f := u) (b := 0) 0).mpr (Or.inl le_rfl)

/-- The gaps with a largest scale of at most `M` are the soft gaps for the photons below `M`. -/
private theorem filter_topScale_le (u : Times) (v : List (Point 4)) {M : ℝ} (hM : 0 ≤ M) :
    ((Finset.range (lineCount v)).filter fun e => topScale u v e ≤ M) =
        softGaps v (smallPhotons u M) := by
  have hcover (e : ℕ) : topScale u v e ≤ M ↔ photonsOver v e ⊆ smallPhotons u M := by
    simp only [topScale, Finset.fold_max_le, hM, true_and, Finset.subset_iff, mem_smallPhotons]
  simp only [softGaps, hcover]

/-- The elements below `M` in a disjoint union. -/
private theorem filter_disjSum_le {α β : Type} (s : Finset α) (t : Finset β)
    (a : α → ℝ) (b : β → ℝ) (M : ℝ) :
    ((s.disjSum t).filter fun x => Sum.elim a b x ≤ M) =
      (s.filter fun x => a x ≤ M).disjSum (t.filter fun y => b y ≤ M) := by
  ext x
  cases x <;> simp

/-- One more end with the scale `r` adds one to the count if `r ≤ M`. -/
private theorem card_filter_insertNone_le {α : Type} (s : Finset α) (a : α → ℝ) (r M : ℝ) :
    ((({()} : Finset Unit).disjSum s).filter fun e => Sum.elim (fun _ => r) a e ≤ M).card =
      (if r ≤ M then 1 else 0) + (s.filter fun e => a e ≤ M).card := by
  rw [filter_disjSum_le, Finset.card_disjSum]
  by_cases h : r ≤ M <;> simp [h]

/-- The ends of the photons in a half: two for each side photon and one for each crossing photon.
-/
private def wordEnds (Z U : Finset Photon) : Finset ((Photon × Fin 2) ⊕ Photon) :=
  (U ×ˢ Finset.univ).disjSum Z

/-- The scale of the photon of an end. -/
private def endScale (u : Times) : (Photon × Fin 2) ⊕ Photon → ℝ := Sum.elim (u ∘ Prod.fst) u

/-- The scales of the ends are between `0` and `1`. -/
private theorem endScale_mem {u : Times} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (j : (Photon × Fin 2) ⊕ Photon) : 0 ≤ endScale u j ∧ endScale u j ≤ 1 := by
  cases j with
  | inl j => exact hu j.1
  | inr j => exact hu j

/-- The number of ends with a scale of at most `M`. -/
private theorem card_filter_wordEnds (u : Times) (Z U : Finset Photon) (M : ℝ) :
    ((wordEnds Z U).filter fun j => endScale u j ≤ M).card =
      (Z ∩ smallPhotons u M).card + 2 * (U ∩ smallPhotons u M).card := by
  have hfilter (T : Finset Photon) : (T.filter fun i => u i ≤ M) = T ∩ smallPhotons u M := by
    ext i
    simp [smallPhotons]
  rw [wordEnds, endScale, filter_disjSum_le, Finset.card_disjSum]
  simp only [Function.comp_apply, Finset.filter_product_left (fun i => u i ≤ M),
    Finset.card_product, hfilter, Finset.card_univ, Fintype.card_fin]
  omega

/-- The product of the scales of all ends. -/
private theorem prod_wordEnds (u : Times) (Z U : Finset Photon) :
    (∏ j ∈ wordEnds Z U, endScale u j) = (∏ i ∈ U, u i ^ 2) * ∏ i ∈ Z, u i := by
  simp only [wordEnds, Finset.prod_disjSum, Finset.prod_product, endScale, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- An irreducible word has no soft gap if none of its photons is soft. -/
private theorem softGaps_eq_empty {U S : Finset Photon} {w : List Photon} (hw :
    GroupV.IsIrreducibleWord U w)
    (hUS : ¬ (U ∩ S).Nonempty) : softGaps (w.map Word.Point.photon) S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  simp only [softGaps, Finset.mem_filter, Finset.mem_range, lineCount, List.length_map] at he
  obtain ⟨j, hjU, hj⟩ := hw.2.2.2 (e + 1) (by omega) (by omega)
  have hph : Function.Injective (Word.Point.photon : Photon → Point 4) := by
    intro x y hxy
    cases hxy
    rfl
  have hjcover : j ∈ photonsOver (w.map Word.Point.photon) e := by
    simpa only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and, ← List.map_take,
      List.count_map_of_injective _ _ hph] using hj
  exact hUS ⟨j, Finset.mem_inter.mpr ⟨hjU, he.2 hjcover⟩⟩

/-- A half with a side photon has a crossing photon, because the last gap has an open photon. -/
private theorem crossing_nonempty {Z U : Finset Photon} {f : Fin (Z.card + 2 * U.card) → Photon}
    (hf : f ∈ halfWords Z U) (hU : U.Nonempty) : Z.Nonempty := by
  by_contra hZ
  have hZ' := Finset.not_nonempty_iff_eq_empty.mp hZ
  obtain ⟨_, _, htwo, hprefix⟩ := Finset.mem_filter.mp hf |>.2
  have hw : 0 < (List.ofFn f).length := by
    rw [List.length_ofFn]
    have := Finset.card_pos.mpr hU
    omega
  obtain ⟨j, hj, hcount⟩ := hprefix (List.ofFn f).length hw le_rfl
  have hjU : j ∈ U := by simpa [hZ'] using hj
  rw [List.take_length, htwo j hjU] at hcount
  omega

/-- The bound for an irreducible skeleton. One more factor `u i` is possible, because the count is
strict. -/
private theorem prod_le_of_irreducible {u : Times} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1)
    {U : Finset Photon} {w : List Photon} (hw : GroupV.IsIrreducibleWord U w) (hsk :
        IsSkeleton (w.map Word.Point.photon)) {i : Photon} (hi : i ∈ U) :
    (∏ j ∈ U, u j ^ 2) ≤ u i * ∏ e ∈ Finset.range (lineCount (w.map Word.Point.photon)),
        topScale u (w.map Word.Point.photon) e := by
  let v := w.map Word.Point.photon
  have h := prod_le_prod_of_counts
    (({()} : Finset Unit).disjSum (Finset.range (lineCount v))) (wordEnds ∅ U)
    (Sum.elim (fun _ => u i) (topScale u v)) (endScale u)
    (by
      rintro (_ | e)
      · exact (hu i).1
      · exact topScale_nonneg u v e)
    (endScale_mem hu)
  have hprod := h (by
    intro M hM
    rw [card_filter_insertNone_le, filter_topScale_le u v hM, card_filter_wordEnds]
    simp only [Finset.empty_inter, Finset.card_empty, zero_add]
    let S := smallPhotons u M
    change (if u i ≤ M then 1 else 0) + (softGaps v S).card ≤ 2 * (U ∩ S).card
    by_cases hUS : (U ∩ S).Nonempty
    · have hstrict : (softGaps v S).card < 2 * (U ∩ S).card :=
        ((card_softGaps_le S).1 U w hw).1 hsk hUS
      split <;> omega
    · have hiM : ¬ u i ≤ M := fun hm => hUS ⟨i, Finset.mem_inter.mpr ⟨hi, mem_smallPhotons.mpr hm⟩⟩
      have hthin : softGaps v S = ∅ := softGaps_eq_empty hw hUS
      simp [hiM, hthin])
  simpa only [prod_wordEnds, Finset.prod_disjSum, Finset.prod_singleton, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_empty, mul_one, v] using hprod

/-- The bound for a half, without the gain. -/
private theorem prod_le_of_half {u : Times} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) {Z U :
    Finset Photon} {v : List (Point 4)}
    (hcount : ∀ S : Finset Photon, (softGaps v S).card ≤ (Z ∩ S).card + 2 * (U ∩ S).card) :
    (∏ j ∈ U, u j ^ 2) * (∏ j ∈ Z, u j) ≤ ∏ e ∈ Finset.range (lineCount v), topScale u v e := by
  have hprod := prod_le_prod_of_counts (Finset.range (lineCount v)) (wordEnds Z U)
    (topScale u v) (endScale u) (topScale_nonneg u v) (endScale_mem hu) (by
      intro M hM
      rw [filter_topScale_le u v hM, card_filter_wordEnds]
      exact hcount (smallPhotons u M))
  simpa only [prod_wordEnds] using hprod

/-- The bound for a half with one more factor `r` on the left and `u i` on the right. -/
private theorem prod_mul_le_of_half {u : Times} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1)
    {Z U : Finset Photon} {v : List (Point 4)}
    (hcount : ∀ S : Finset Photon, (softGaps v S).card ≤ (Z ∩ S).card + 2 * (U ∩ S).card)
    (hstrict : ∀ S : Finset Photon, Disjoint Z S → (U ∩ S).Nonempty →
        (softGaps v S).card < 2 * (U ∩ S).card)
    {i : Photon} (hi : i ∈ U) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (hrZ : ∀ j ∈ Z, r ≤ u j) :
    ((∏ j ∈ U, u j ^ 2) * ∏ j ∈ Z, u j) * r ≤ u i * ∏ e ∈ Finset.range (lineCount v),
        topScale u v e := by
  have h := prod_le_prod_of_counts
    (({()} : Finset Unit).disjSum (Finset.range (lineCount v))) (({()} :
        Finset Unit).disjSum (wordEnds Z U))
    (Sum.elim (fun _ => u i) (topScale u v)) (Sum.elim (fun _ => r) (endScale u))
    (by
      rintro (_ | e)
      · exact (hu i).1
      · exact topScale_nonneg u v e)
    (by
      rintro (_ | j)
      · exact hr
      · exact endScale_mem hu j)
  have hprod := h (by
    intro M hM
    simp only [card_filter_insertNone_le, filter_topScale_le u v hM, card_filter_wordEnds]
    let S := smallPhotons u M
    change (if u i ≤ M then 1 else 0) + (softGaps v S).card ≤
      (if r ≤ M then 1 else 0) + ((Z ∩ S).card + 2 * (U ∩ S).card)
    have hbase := hcount S
    by_cases hrM : r ≤ M
    · rw [ite_eq_left hrM]
      split <;> omega
    · by_cases hiM : u i ≤ M
      · have hZS : Disjoint Z S := Finset.disjoint_left.mpr (fun j hjZ hjS =>
          hrM ((hrZ j hjZ).trans (mem_smallPhotons.mp hjS)))
        have hUS : (U ∩ S).Nonempty := ⟨i, Finset.mem_inter.mpr ⟨hi, mem_smallPhotons.mpr hiM⟩⟩
        have hsmall := hstrict S hZS hUS
        rw [ite_eq_left hiM, ite_eq_right hrM]
        omega
      · simpa only [ite_eq_right hiM, ite_eq_right hrM, zero_add] using hbase)
  rw [mul_comm _ r]
  simpa only [prod_wordEnds, Finset.prod_disjSum, Finset.prod_singleton, Sum.elim_inl, Sum.elim_inr]
    using hprod

section

/-- **Products of scales**, from the counts at every threshold. -/
theorem prod_sq_le_prod_topScale (u : Times) (hu : u ∈ unitScales) :
    (∀ U w, IsIrreducibleWord U w → IsSkeleton (w.map Point.photon) → ∀ i ∈ U,
      ∏ l ∈ U, u l ^ 2 ≤ u i * ∏ e ∈ Finset.range (lineCount (w.map Point.photon)),
        topScale u (w.map Point.photon) e) ∧
    ∀ Z U, Disjoint Z U → ∀ f ∈ halfWords Z U,
      let v := (List.ofFn f).map Point.photon ++ [Point.external]
      IsSkeleton v → let P := (∏ l ∈ U, u l ^ 2) * ∏ l ∈ Z, u l
        P ≤ ∏ e ∈ Finset.range (lineCount v), topScale u v e ∧
        ∀ i ∈ U, ∀ r > 0, (∀ l ∈ Z, r ≤ u l) →
          P * r ≤ u i * ∏ e ∈ Finset.range (lineCount v), topScale u v e := by
  have hscale (j : Photon) : 0 ≤ u j ∧ u j ≤ 1 :=
    ⟨(QED.DimReg.DilVal.mem_orth.mp hu.2 j).le, (hu.1 j).2⟩
  constructor
  · intro U w hw hsk i hi
    exact prod_le_of_irreducible hscale hw hsk hi
  · intro Z U hZU f hf
    dsimp only
    intro hsk
    let v : List (Point 4) := (List.ofFn f).map Word.Point.photon ++ [Word.Point.external]
    have hcount (S : Finset Photon) : (softGaps v S).card ≤ (Z ∩ S).card + 2 * (U ∩ S).card :=
      (card_softGaps_le S).2 Z U hZU f hf hsk
    have hstrict (S : Finset Photon) (hZS : Disjoint Z S) (hUS : (U ∩ S).Nonempty) :
        (softGaps v S).card < 2 * (U ∩ S).card :=
      card_softGaps_lt_of_half S Z U hZU hZS hUS f hf hsk
    refine ⟨prod_le_of_half hscale hcount, ?_⟩
    intro i hi r hr hrZ
    obtain ⟨j, hj⟩ := crossing_nonempty hf ⟨i, hi⟩
    exact prod_mul_le_of_half hscale hcount hstrict hi ⟨hr.le, (hrZ j hj).trans (hscale j).2⟩ hrZ

end

/-- The word of points of a half: its photons and the external vertex at the end. -/
private def halfWord (w : List Photon) : List (Point 4) :=
    w.map Word.Point.photon ++ [Word.Point.external]

/-- The numbers of points before the soft gaps, and `0`. -/
private def cutSet (w : List Photon) (S : Finset Photon) : Finset ℕ :=
  insert 0 ((softGaps (halfWord w) S).image Nat.succ)

/-- The cut behind the point `e` belongs to the gap `e`. -/
private theorem succ_mem_cutSet {w : List Photon} {S : Finset Photon} {e : ℕ} :
    e + 1 ∈ cutSet w S ↔ e ∈ softGaps (halfWord w) S := by
  simp [cutSet, Finset.mem_image]

/-- A cut is not behind the last photon. -/
private theorem le_length_of_mem_cutSet {w : List Photon} {S : Finset Photon} {n : ℕ}
    (hn : n ∈ cutSet w S) : n ≤ w.length := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ e =>
    have he := Finset.mem_range.mp (Finset.mem_filter.mp (succ_mem_cutSet.mp hn)).1
    simpa [lineCount, halfWord] using Nat.succ_le_of_lt he

/-- There is one more cut than there are soft gaps. -/
private theorem card_cutSet (w : List Photon) (S : Finset Photon) :
    (cutSet w S).card = (softGaps (halfWord w) S).card + 1 := by
  rw [cutSet, Finset.card_insert_of_notMem (by simp [Finset.mem_image]),
    Finset.card_image_of_injective _ Nat.succ_injective]

/-- The number of ends of a photon in a word of photons. -/
private theorem count_photon_map (w : List Photon) (j : Photon) :
    (w.map Word.Point.photon).count (Word.Point.photon j) = w.count j :=
  List.count_map_of_injective w Word.Point.photon (fun _ _ h => Word.Point.photon.inj h) j

/-- At a cut only photons of `S` are open. -/
private theorem count_take_ne_one_of_mem_cutSet {w : List Photon} {S : Finset Photon} {n : ℕ} {j :
    Photon}
    (hn : n ∈ cutSet w S) (hj : j ∉ S) : (w.take n).count j ≠ 1 := by
  cases n with
  | zero => simp
  | succ e =>
    intro hcount
    have hthin := succ_mem_cutSet.mp hn
    have hle : e + 1 ≤ (w.map Word.Point.photon).length := by simpa using le_length_of_mem_cutSet hn
    have htake : (halfWord w).take (e + 1) = (w.take (e + 1)).map Word.Point.photon := by
      rw [halfWord, List.take_append_of_le_length hle, List.map_take]
    have hcover : j ∈ photonsOver (halfWord w) e := by
      simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and, htake,
        count_photon_map, hcount]
    exact hj ((Finset.mem_filter.mp hthin).2 hcover)

/-- A photon that is not in `S` has both ends in a block between two cuts, or none. -/
private theorem count_eq_two_of_notMem {w pre block post : List Photon} {S : Finset Photon} {j :
    Photon}
    (hw : w = pre ++ block ++ post) (ha : pre.length ∈ cutSet w S)
    (hb : (pre ++ block).length ∈ cutSet w S) (hle : w.count j ≤ 2)
    (hj : j ∉ S) (hpos : 0 < block.count j) : block.count j = 2 := by
  have hpre : w.take pre.length = pre := by rw [hw, List.append_assoc, List.take_left]
  have hblock : w.take (pre ++ block).length = pre ++ block := by rw [hw, List.take_left]
  have hleft := count_take_ne_one_of_mem_cutSet ha hj
  have hright := count_take_ne_one_of_mem_cutSet hb hj
  rw [hpre] at hleft
  rw [hblock, List.count_append] at hright
  rw [hw, List.count_append, List.count_append] at hle
  omega

/-- A nonempty block between two cuts has an end of a photon of `S`. -/
private theorem exists_end_mem_of_block {w pre block post : List Photon} {S : Finset Photon}
    (hbound : ∀ j, w.count j ≤ 2) (hskeleton : IsSkeleton (halfWord w))
    (hw : w = pre ++ block ++ post) (ha : pre.length ∈ cutSet w S)
    (hb : (pre ++ block).length ∈ cutSet w S) (hne : block ≠ []) :
    ∃ j ∈ S, block.count j = 1 := by
  have hv : halfWord w =
      pre.map Word.Point.photon ++ block.map Word.Point.photon ++ (post.map Word.Point.photon ++
          [Word.Point.external]) := by
    simp [halfWord, hw, List.append_assoc]
  have hnonempty : block.map Word.Point.photon ≠ [] := by simpa using hne
  have hprobe : (Word.Point.external : Point 4) ∉ block.map Word.Point.photon := by simp
  have hproper : block.map Word.Point.photon ≠ halfWord w := by
    intro heq
    apply hprobe
    rw [heq]
    simp [halfWord]
  obtain ⟨j, hj⟩ := hskeleton _ _ _ hv hnonempty hproper hprobe
  rw [count_photon_map] at hj
  refine ⟨j, ?_, hj⟩
  by_contra hjS
  have htwo := count_eq_two_of_notMem hw ha hb (hbound j) hjS (by omega)
  omega

/-- The number of ends of photons of `S` in a word of photons. -/
private def softEndCount (S : Finset Photon) (w : List Photon) : ℕ := ∑ j ∈ S, w.count j

/-- The numbers of ends in two pieces add up. -/
private theorem softEndCount_append (S : Finset Photon) (a b : List Photon) :
    softEndCount S (a ++ b) = softEndCount S a + softEndCount S b := by
  simp [softEndCount, Finset.sum_add_distrib]

/-- The ends of one photon are among the ends of all. -/
private theorem count_le_softEndCount {S : Finset Photon} {w : List Photon} {j : Photon} (hj :
    j ∈ S) :
    w.count j ≤ softEndCount S w :=
  Finset.single_le_sum (fun k _ => Nat.zero_le (w.count k)) hj

/-- A photon of `S` has one end in the word with this photon only. -/
private theorem softEndCount_singleton {S : Finset Photon} {i : Photon} (hi : i ∈ S) :
    softEndCount S [i] = 1 := by
  unfold softEndCount
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j _ hj
    exact List.count_eq_zero_of_not_mem (by simpa using hj)

/-- The first `b` photons are the first `a` photons and those between. -/
private theorem take_append_drop_take (w : List Photon) {a b : ℕ} (hab : a ≤ b) :
    w.take a ++ (w.take b).drop a = w.take b := by
  simpa only [List.take_take, Nat.min_eq_left hab] using List.take_append_drop a (w.take b)

/-- The number of ends grows with the number of points. -/
private theorem softEndCount_take_mono (S : Finset Photon) (w : List Photon) :
    Monotone (fun n => softEndCount S (w.take n)) := by
  intro a b hab
  change softEndCount S (w.take a) ≤ softEndCount S (w.take b)
  rw [← take_append_drop_take w hab, softEndCount_append]
  omega

/-- Between two cuts there is an end of a photon of `S`, because the word is a skeleton. -/
private theorem strictMonoOn_softEndCount {S : Finset Photon} {w : List Photon}
    (hbound : ∀ j, w.count j ≤ 2) (hskeleton : IsSkeleton (halfWord w)) :
    StrictMonoOn (fun n => softEndCount S (w.take n)) (cutSet w S : Set ℕ) := by
  intro a ha b hb hab
  have hb_le := le_length_of_mem_cutSet hb
  let pre := w.take a
  let block := (w.take b).drop a
  have hprefix : pre ++ block = w.take b := take_append_drop_take w hab.le
  have hw : w = pre ++ block ++ w.drop b := by rw [hprefix, List.take_append_drop]
  have ha_len : pre.length = a := List.length_take_of_le (hab.le.trans hb_le)
  have hb_len : (pre ++ block).length = b := by
    rw [hprefix, List.length_take_of_le hb_le]
  have hne : block ≠ [] := by
    apply List.ne_nil_of_length_pos
    simp only [block, List.length_drop, List.length_take_of_le hb_le]
    omega
  obtain ⟨j, hj, hcount⟩ := exists_end_mem_of_block hbound hskeleton hw
    (by rwa [ha_len]) (by rwa [hb_len]) hne
  have hpos := count_le_softEndCount (w := block) hj
  rw [hcount] at hpos
  change softEndCount S pre < softEndCount S (w.take b)
  rw [← hprefix, softEndCount_append]
  omega

/-- If there are as many soft gaps as ends, every number of ends belongs to a cut. -/
private theorem exists_cut_of_count {S : Finset Photon} {w : List Photon}
    (hstrict : StrictMonoOn (fun n => softEndCount S (w.take n)) (cutSet w S : Set ℕ))
    (hcard : softEndCount S w ≤ (softGaps (halfWord w) S).card) :
    ∀ n ≤ softEndCount S w, ∃ c ∈ cutSet w S, softEndCount S (w.take c) = n := by
  let rank : ℕ → ℕ := fun n => softEndCount S (w.take n)
  let cuts := cutSet w S
  have hsub : cuts.image rank ⊆ Finset.range (softEndCount S w + 1) := by
    intro n hn
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    simpa [rank] using softEndCount_take_mono S w (le_length_of_mem_cutSet hc)
  have himage : cuts.image rank = Finset.range (softEndCount S w + 1) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_range, Finset.card_image_of_injOn hstrict.injOn, card_cutSet]
    exact Nat.succ_le_succ hcard
  intro n hn
  have hn' : n ∈ cuts.image rank := by
    rw [himage]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  exact Finset.mem_image.mp hn'

/-- In the case of equality an end of a photon of `S` lies between two cuts, and it is the only
such end between them. -/
private theorem exists_cuts_around {w : List Photon} {S : Finset Photon} {n : ℕ}
    (hstrict : StrictMonoOn (fun c => softEndCount S (w.take c)) (cutSet w S : Set ℕ))
    (hcard : softEndCount S w ≤ (softGaps (halfWord w) S).card)
    (hn : n + 1 ≤ w.length)
    (hjump : softEndCount S (w.take (n + 1)) = softEndCount S (w.take n) + 1) :
    ∃ a ∈ cutSet w S, ∃ b ∈ cutSet w S,
      a ≤ n ∧ n + 1 ≤ b ∧ softEndCount S (w.take b) = softEndCount S (w.take a) + 1 := by
  have hmono := softEndCount_take_mono S w
  have hupper : softEndCount S (w.take (n + 1)) ≤ softEndCount S w := by
    simpa using hmono hn
  have hsurj := exists_cut_of_count hstrict hcard
  obtain ⟨a, ha, ha_ends⟩ := hsurj (softEndCount S (w.take n)) (by omega)
  obtain ⟨b, hb, hb_ends⟩ := hsurj (softEndCount S (w.take (n + 1))) hupper
  refine ⟨a, ha, b, hb, ?_, ?_, by omega⟩
  · by_contra! h
    have hle := hmono (show n + 1 ≤ a by omega)
    dsimp only at hle
    omega
  · by_contra! h
    have hle := hmono (show b ≤ n by omega)
    dsimp only at hle
    omega

/-- A word cut at two places before and behind a given photon. -/
private theorem exists_split_around {w before after : List Photon} {i : Photon} {a b : ℕ}
    (hw : w = before ++ i :: after) (ha : a ≤ before.length)
    (hb : before.length + 1 ≤ b) (hb_le : b ≤ w.length) :
    ∃ pre l r post : List Photon, w = pre ++ (l ++ [i] ++ r) ++ post ∧
      pre.length = a ∧ (pre ++ (l ++ [i] ++ r)).length = b := by
  let pre := before.take a
  let l := before.drop a
  let r := after.take (b - (before.length + 1))
  let post := after.drop (b - (before.length + 1))
  have hpre_l : pre ++ l = before := List.take_append_drop a before
  have hr_post : r ++ post = after := List.take_append_drop _ after
  have hr_le : b - (before.length + 1) ≤ after.length := by
    rw [hw, List.length_append, List.length_cons] at hb_le
    omega
  have hr_len : r.length = b - (before.length + 1) := List.length_take_of_le hr_le
  refine ⟨pre, l, r, post, ?_, List.length_take_of_le ha, ?_⟩
  · calc
      w = (pre ++ l) ++ i :: (r ++ post) := by rw [hpre_l, hr_post, hw]
      _ = pre ++ (l ++ [i] ++ r) ++ post := by simp [List.append_assoc]
  · have hlen_before := congrArg List.length hpre_l
    simp only [List.length_append, List.length_singleton] at hlen_before ⊢
    omega

/-- A half word has one end of each crossing photon and both ends of each side photon. -/
private theorem count_of_halfWord {Z U : Finset Photon} (hZU : Disjoint Z U)
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U) (j : Photon) :
    (List.ofFn f).count j = (if j ∈ Z then 1 else 0) + (if j ∈ U then 2 else 0) := by
  classical
  rw [halfWords, Finset.mem_filter] at hf
  obtain ⟨_, hnames, hZ, hU, _⟩ := hf
  by_cases hjZ : j ∈ Z
  · simp [hjZ, Finset.disjoint_left.mp hZU hjZ, hZ j hjZ]
  · by_cases hjU : j ∈ U
    · simp [hjZ, hjU, hU j hjU]
    · have hj : j ∉ List.ofFn f := by
        intro hj
        have hmem := List.mem_toFinset.mpr hj
        rw [hnames] at hmem
        simp [hjZ, hjU] at hmem
      simp [hjZ, hjU, List.count_eq_zero_of_not_mem hj]

/-- A photon has at most two ends in a half word, and only side photons have two. -/
private theorem count_of_halfWord_le {Z U : Finset Photon} (hZU : Disjoint Z U)
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U) (j : Photon) :
    (List.ofFn f).count j ≤ 2 ∧ (2 ≤ (List.ofFn f).count j → j ∈ U) := by
  rw [count_of_halfWord hZU hf]
  by_cases hjZ : j ∈ Z
  · simp [hjZ, Finset.disjoint_left.mp hZU hjZ]
  · by_cases hjU : j ∈ U <;> simp [hjZ, hjU]

/-- A sum over `S` of `m` for each element of `T`. -/
private theorem sum_ite_mem_mul (S T : Finset Photon) (m : ℕ) :
    (∑ j ∈ S, if j ∈ T then m else 0) = (T ∩ S).card * m := by
  rw [← Finset.sum_filter]
  have heq : S.filter (· ∈ T) = T ∩ S := by
    ext j
    simp [and_comm]
  rw [heq, Finset.sum_const_nat (fun _ _ => rfl)]

/-- The number of ends of photons of `S` in a half word. -/
private theorem softEndCount_of_halfWord {Z U S : Finset Photon} (hZU : Disjoint Z U)
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U) :
    softEndCount S (List.ofFn f) = (Z ∩ S).card + 2 * (U ∩ S).card := by
  simp only [softEndCount, count_of_halfWord hZU hf, Finset.sum_add_distrib, sum_ite_mem_mul,
    Nat.mul_one, Nat.mul_comm (U ∩ S).card 2]

section

/-- The case of equality with a soft crossing photon. -/
theorem card_softGaps_eq_cases (S Z U : Finset Photon) (hZU : Disjoint Z U) :
    ∀ f ∈ halfWords Z U, ∀ i ∈ Z ∩ S,
    let v := (List.ofFn f).map Point.photon ++ [Point.external]
    IsSkeleton v → (softGaps v S).card < (Z ∩ S).card + 2 * (U ∩ S).card ∨
      ∃ pre l r post : List Photon, List.ofFn f = pre ++ (l ++ [i] ++ r) ++ post ∧
        (∀ j, (l ++ r).count j = 0 ∨ j ∈ U \ S ∧ (l ++ r).count j = 2) ∧
        (pre ≠ [] → pre.length - 1 ∈ softGaps v S) ∧
        pre.length + l.length + r.length ∈ softGaps v S ∧
        ∀ e, pre.length ≤ e → e < pre.length + l.length + r.length → e ∉ softGaps v S := by
  intro f hf i hi
  dsimp only
  intro hskeleton
  let w := List.ofFn f
  by_cases hsmall : (softGaps (halfWord w) S).card < (Z ∩ S).card + 2 * (U ∩ S).card
  · exact Or.inl hsmall
  right
  have htotal : softEndCount S w = (Z ∩ S).card + 2 * (U ∩ S).card :=
      softEndCount_of_halfWord hZU hf
  have hcard : softEndCount S w ≤ (softGaps (halfWord w) S).card := by omega
  have hbound (j : Photon) : w.count j ≤ 2 := (count_of_halfWord_le hZU hf j).1
  have hstrict : StrictMonoOn (fun n => softEndCount S (w.take n)) (cutSet w S : Set ℕ) :=
    strictMonoOn_softEndCount hbound hskeleton
  obtain ⟨hiZ, hiS⟩ := Finset.mem_inter.mp hi
  have hiw : i ∈ w := List.count_pos_iff.mp (by
    simp [w, count_of_halfWord hZU hf, hiZ, Finset.disjoint_left.mp hZU hiZ])
  obtain ⟨before, after, hw⟩ := List.append_of_mem hiw
  have hw' : w = (before ++ [i]) ++ after := by simpa [List.append_assoc] using hw
  have hn : before.length + 1 ≤ w.length := by simp [hw]
  have hjump : softEndCount S (w.take (before.length + 1)) =
      softEndCount S (w.take before.length) + 1 := by
    have htake : w.take (before.length + 1) = before ++ [i] := by
      rw [hw', List.take_left' (by simp)]
    have htake' : w.take before.length = before := by rw [hw, List.take_left]
    rw [htake, htake', softEndCount_append, softEndCount_singleton hiS]
  obtain ⟨a, ha, b, hb, ha_le, hb_ge, hdiff⟩ := exists_cuts_around hstrict hcard hn hjump
  obtain ⟨pre, l, r, post, hsplit, hpre, hend⟩ :=
    exists_split_around hw ha_le hb_ge (le_length_of_mem_cutSet hb)
  have htake_a : w.take a = pre := by
    rw [← hpre, hsplit, List.append_assoc, List.take_left]
  have htake_b : w.take b = pre ++ (l ++ [i] ++ r) := by
    rw [← hend, hsplit, List.take_left]
  have hzero : softEndCount S (l ++ r) = 0 := by
    rw [htake_a, htake_b] at hdiff
    simp only [softEndCount_append, softEndCount_singleton hiS] at hdiff ⊢
    omega
  have hleft : pre.length ∈ cutSet w S := by rwa [hpre]
  have hright : (pre ++ (l ++ [i] ++ r)).length ∈ cutSet w S := by rwa [hend]
  have hend' : pre.length + l.length + r.length + 1 = b := by
    simp only [List.length_append, List.length_singleton] at hend
    omega
  refine ⟨pre, l, r, post, hsplit, ?_, ?_, succ_mem_cutSet.mp (by rwa [hend']), ?_⟩
  · intro j
    by_cases hj : (l ++ r).count j = 0
    · exact Or.inl hj
    · right
      have hjS : j ∉ S := by
        intro hjS
        have hjle := count_le_softEndCount (w := l ++ r) hjS
        omega
      have hsingleton : ([i] : List Photon).count j = 0 := by
        apply List.count_eq_zero_of_not_mem
        simpa using (show j ≠ i from fun heq => hjS (heq ▸ hiS))
      have hpos : 0 < (l ++ [i] ++ r).count j := by
        simpa only [List.count_append, hsingleton, Nat.add_zero] using Nat.pos_of_ne_zero hj
      have htwo := count_eq_two_of_notMem hsplit hleft hright (hbound j) hjS hpos
      have htotal_ge : 2 ≤ w.count j := by
        rw [hsplit, List.count_append, List.count_append, htwo]
        omega
      refine ⟨Finset.mem_sdiff.mpr ⟨(count_of_halfWord_le hZU hf j).2 htotal_ge, hjS⟩, ?_⟩
      simpa only [List.count_append, hsingleton, Nat.add_zero] using htwo
  · intro hne
    have hpos := List.length_pos_iff.mpr hne
    apply succ_mem_cutSet.mp
    have hidx : pre.length - 1 + 1 = pre.length := by omega
    rwa [hidx]
  · intro e he₁ he₂ he
    have hc : e + 1 ∈ cutSet w S := succ_mem_cutSet.mpr he
    have h₁ := hstrict ha hc (show a < e + 1 by omega)
    have h₂ := hstrict hc hb (show e + 1 < b by omega)
    dsimp only at h₁ h₂
    omega

end

end

end QED.FourLoop.GroupV.SoftLimit
