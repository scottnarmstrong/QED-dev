/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Definitions

/-!
# Counting the soft gaps of a skeleton

A gap is soft if all its photons belong to `S`. The counts are used for every threshold of the
scales in `Scales`.

* `card_softGaps_le`: a skeleton has at most as many soft gaps as ends of soft photons; a
  self-energy has fewer.
* `card_softGaps_lt_of_half`: the count is strict for a half with a soft side photon and no soft
  crossing photon.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

/-- The number of ends of photons of `S` in a word, plus `q` for the external vertex. -/
private def endWeight (S : Finset Photon) (q : ℕ) (v : List (Point 4)) : ℕ :=
  (∑ i ∈ S, v.count (.photon i)) + q * v.count .external

/-- The first `k` points end at a soft gap. -/
private def IsSoftCut (v : List (Point 4)) (S : Finset Photon) (k : ℕ) : Prop :=
  ∃ e ∈ softGaps v S, e + 1 = k

/-- The points `k, …, l - 1` of a word. -/
private def wordPiece (v : List (Point 4)) (k l : ℕ) : List (Point 4) :=
  (v.take l).drop k

/-- A soft cut is inside the word. -/
private theorem IsSoftCut.bounds {v : List (Point 4)} {S : Finset Photon} {k : ℕ}
    (hk : IsSoftCut v S k) : 0 < k ∧ k < v.length := by
  obtain ⟨e, he, rfl⟩ := hk
  have he' := Finset.mem_range.mp (Finset.mem_filter.mp he).1
  unfold lineCount at he'
  omega

/-- A photon is open over a gap if one of its ends is before the gap. -/
private theorem mem_photonsOver {v : List (Point 4)} {e : ℕ} {i : Photon} :
    i ∈ photonsOver v e ↔ (v.take (e + 1)).count (.photon i) = 1 := by
  simp [photonsOver]

/-- At a soft cut only photons of `S` are open. -/
private theorem IsSoftCut.count_ne_one {v : List (Point 4)} {S : Finset Photon} {k : ℕ}
    (hk : IsSoftCut v S k) : ∀ i ∉ S, (v.take k).count (.photon i) ≠ 1 := by
  obtain ⟨e, he, rfl⟩ := hk
  intro i hi hcount
  exact hi ((Finset.mem_filter.mp he).2 (mem_photonsOver.mpr hcount))

/-- At a soft cut a photon of `S` is open. -/
private theorem IsSoftCut.exists_open {v : List (Point 4)} {S : Finset Photon} {k : ℕ}
    (hcover : ∀ e < lineCount v, (photonsOver v e).Nonempty) (hk : IsSoftCut v S k) :
    ∃ i ∈ S, (v.take k).count (.photon i) = 1 := by
  obtain ⟨e, he, rfl⟩ := hk
  obtain ⟨i, hi⟩ := hcover e (Finset.mem_range.mp (Finset.mem_filter.mp he).1)
  exact ⟨i, (Finset.mem_filter.mp he).2 hi, mem_photonsOver.mp hi⟩

/-- At the beginning of the word and at a soft cut only photons of `S` are open. -/
private theorem left_count_ne_one {v : List (Point 4)} {S : Finset Photon} {k : ℕ}
    (hk : k = 0 ∨ IsSoftCut v S k) : ∀ i ∉ S, (v.take k).count (.photon i) ≠ 1 := by
  rcases hk with rfl | hk
  · simp
  · exact IsSoftCut.count_ne_one hk

/-- At a soft cut and at the end of the word only photons of `S` are open. -/
private theorem right_count_ne_one {v : List (Point 4)} {S : Finset Photon} {l : ℕ}
    (hl : l = v.length ∨ IsSoftCut v S l) (hends : ∀ i : Photon, v.count (.photon i) ≠ 1) :
    ∀ i ∉ S, (v.take l).count (.photon i) ≠ 1 := by
  rcases hl with rfl | hl
  · simpa using fun i (_ : i ∉ S) => hends i
  · exact IsSoftCut.count_ne_one hl

/-- The first `l` points are the first `k` points and the piece between `k` and `l`. -/
private theorem take_append_wordPiece (v : List (Point 4)) {k l : ℕ} (hkl : k ≤ l) :
    v.take k ++ wordPiece v k l = v.take l := by
  simpa only [wordPiece, List.take_take, Nat.min_eq_left hkl] using
    List.take_append_drop k (v.take l)

/-- The number of ends of a photon grows with the number of points. -/
private theorem count_take_mono (v : List (Point 4)) (i : Photon) {k l : ℕ} (hkl : k ≤ l) :
    (v.take k).count (.photon i) ≤ (v.take l).count (.photon i) := by
  have h := congrArg (List.count (.photon i)) (take_append_wordPiece v hkl)
  rw [List.count_append] at h
  omega

/-- A word with an end of a photon of `S` has positive weight. -/
private theorem endWeight_pos {S : Finset Photon} {q : ℕ} {v : List (Point 4)} {i : Photon}
    (hi : i ∈ S) (hc : 0 < v.count (.photon i)) : 0 < endWeight S q v := by
  have hsum : v.count (.photon i) ≤ ∑ j ∈ S, v.count (.photon j) :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (v.count (.photon j))) hi
  unfold endWeight
  omega

/-- The weights of two pieces add up. -/
private theorem endWeight_append (S : Finset Photon) (q : ℕ) (a b : List (Point 4)) :
    endWeight S q (a ++ b) = endWeight S q a + endWeight S q b := by
  simp only [endWeight, List.count_append, Finset.sum_add_distrib, Nat.mul_add]
  ac_rfl

/-- A proper piece between two cuts without the external vertex has an end of a photon of `S`.
Otherwise it would be a self-energy inside a skeleton. -/
private theorem endWeight_wordPiece_pos {v : List (Point 4)} {S : Finset Photon} {q k l : ℕ}
    (hsk : IsSkeleton v) (hcounts : ∀ i : Photon, v.count (.photon i) ≤ 2)
    (hkl : k < l) (hl : l ≤ v.length) (hproper : 0 < k ∨ l < v.length)
    (hleft : ∀ i ∉ S, (v.take k).count (.photon i) ≠ 1)
    (hright : ∀ i ∉ S, (v.take l).count (.photon i) ≠ 1)
    (hprobe : Word.Point.external ∉ wordPiece v k l) :
    0 < endWeight S q (wordPiece v k l) := by
  have hsplit := take_append_wordPiece v hkl.le
  have hdecomp : v = v.take k ++ wordPiece v k l ++ v.drop l := by
    rw [hsplit, List.take_append_drop]
  have hlen : (wordPiece v k l).length = l - k := by
    simp [wordPiece, List.length_take_of_le hl]
  have hne : wordPiece v k l ≠ [] := by
    intro he
    rw [he, List.length_nil] at hlen
    omega
  have hne' : wordPiece v k l ≠ v := by
    intro he
    rw [he] at hlen
    omega
  obtain ⟨i, hi⟩ := hsk _ _ _ hdecomp hne hne' hprobe
  have hmem : i ∈ S := by
    by_contra hout
    have hk' := hleft i hout
    have hl' := hright i hout
    have hstep := congrArg (List.count (.photon i)) hsplit
    rw [List.count_append, hi] at hstep
    have hbound := count_take_mono v i hl
    rw [List.take_length] at hbound
    have htotal := hcounts i
    omega
  exact endWeight_pos hmem (by omega)

/-- A piece has an end of a photon of `S` if such a photon is open at one end of the piece and all
are closed somewhere inside it. -/
private theorem endWeight_wordPiece_pos_of_closed {v : List (Point 4)} {S :
    Finset Photon} {q k p l : ℕ}
    (hcover : ∀ e < lineCount v, (photonsOver v e).Nonempty)
    (hcut : IsSoftCut v S k ∨ IsSoftCut v S l)
    (hkp : k ≤ p) (hpl : p ≤ l)
    (hclosed : ∀ i ∈ S, (v.take p).count (.photon i) ≠ 1) :
    0 < endWeight S q (wordPiece v k l) := by
  have hwitness : ∃ i ∈ S,
      (v.take k).count (.photon i) = 1 ∨ (v.take l).count (.photon i) = 1 := by
    rcases hcut with hk | hl
    · obtain ⟨i, hi, hc⟩ := IsSoftCut.exists_open hcover hk
      exact ⟨i, hi, Or.inl hc⟩
    · obtain ⟨i, hi, hc⟩ := IsSoftCut.exists_open hcover hl
      exact ⟨i, hi, Or.inr hc⟩
  obtain ⟨i, hi, hc⟩ := hwitness
  apply endWeight_pos hi
  have hstep := congrArg (List.count (.photon i)) (take_append_wordPiece v (hkp.trans hpl))
  rw [List.count_append] at hstep
  have hlow := count_take_mono v i hkp
  have hupp := count_take_mono v i hpl
  have hp := hclosed i hi
  omega

/-- The weight of the first `l` points is the weight of the first `k` points plus the weight of the
piece between them. -/
private theorem endWeight_take_add (v : List (Point 4)) (S : Finset Photon) (q : ℕ) {k l : ℕ}
    (hkl : k ≤ l) :
    endWeight S q (v.take k) + endWeight S q (wordPiece v k l) =
      endWeight S q (v.take l) := by
  rw [← endWeight_append, take_append_wordPiece v hkl]

/-- If each piece between two cuts has positive weight, the weights before the soft cuts are
different positive numbers, and there are at most `N` of them. -/
private theorem card_softGaps_le_of_pos {v : List (Point 4)} {S : Finset Photon} {q N : ℕ}
    (hpos : ∀ {k l}, k = 0 ∨ IsSoftCut v S k → IsSoftCut v S l → k < l →
      0 < endWeight S q (wordPiece v k l))
    (hub : ∀ {k}, IsSoftCut v S k → endWeight S q (v.take k) ≤ N) :
    (softGaps v S).card ≤ N := by
  let rank := fun e : ℕ => endWeight S q (v.take (e + 1))
  have hrank {e f : ℕ} (he : e ∈ softGaps v S) (hf : f ∈ softGaps v S) (hef : e < f) :
      rank e < rank f := by
    have h : e + 1 < f + 1 := by omega
    have hp := hpos (Or.inr ⟨e, he, rfl⟩) ⟨f, hf, rfl⟩ h
    have hs := endWeight_take_add v S q h.le
    change endWeight S q (v.take (e + 1)) < endWeight S q (v.take (f + 1))
    omega
  have hc : (softGaps v S).card ≤ (Finset.Icc 1 N).card := by
    apply Finset.card_le_card_of_injOn rank
    · intro e he
      have hcut : IsSoftCut v S (e + 1) := ⟨e, he, rfl⟩
      have hp := hpos (Or.inl rfl) hcut (Nat.zero_lt_succ e)
      have hs := endWeight_take_add v S q (Nat.zero_le (e + 1))
      have hn : 0 < rank e := by dsimp [rank]; omega
      exact Finset.mem_Icc.mpr ⟨hn, hub hcut⟩
    · intro e he f hf hef
      exact le_antisymm
        (le_of_not_gt fun hg => (hrank hf he hg).ne hef.symm)
        (le_of_not_gt fun hg => (hrank he hf hg).ne hef)
  simpa using hc

/-- There are at most as many soft gaps as the weight of the word. -/
private theorem card_softGaps_le_endWeight {v : List (Point 4)} {S : Finset Photon} {q : ℕ}
    (hpos : ∀ {k l}, k = 0 ∨ IsSoftCut v S k → IsSoftCut v S l → k < l →
      0 < endWeight S q (wordPiece v k l)) :
    (softGaps v S).card ≤ endWeight S q v := by
  apply card_softGaps_le_of_pos hpos
  intro k hk
  have h := endWeight_take_add v S q (IsSoftCut.bounds hk).2.le
  rw [List.take_length] at h
  omega

/-- There are fewer soft gaps than the weight of the word if the piece behind each soft cut has
positive weight. -/
private theorem card_softGaps_lt_endWeight {v : List (Point 4)} {S : Finset Photon} {q : ℕ}
    (hpos : ∀ {k l}, k = 0 ∨ IsSoftCut v S k → IsSoftCut v S l → k < l →
      0 < endWeight S q (wordPiece v k l))
    (hend : ∀ {k}, IsSoftCut v S k → 0 < endWeight S q (wordPiece v k v.length))
    (hweight : 0 < endWeight S q v) :
    (softGaps v S).card < endWeight S q v := by
  have hub {k} (hk : IsSoftCut v S k) : endWeight S q (v.take k) ≤ endWeight S q v - 1 := by
    have h := endWeight_take_add v S q (IsSoftCut.bounds hk).2.le
    rw [List.take_length] at h
    have hp := hend hk
    omega
  have hcard := card_softGaps_le_of_pos hpos hub
  omega

/-- A skeleton with both ends of each photon has fewer soft gaps than its weight, if the pieces
with the external vertex have positive weight. -/
private theorem card_softGaps_lt_of_paired {v : List (Point 4)} {S U : Finset Photon} {q : ℕ}
    (hsk : IsSkeleton v) (hcounts : ∀ i : Photon, v.count (.photon i) = if i ∈ U then 2 else 0)
    (hweight : 0 < endWeight S q v)
    (hprobe : ∀ {k l}, IsSoftCut v S k ∨ IsSoftCut v S l → Word.Point.external ∈ wordPiece v k l →
      0 < endWeight S q (wordPiece v k l)) :
    (softGaps v S).card < endWeight S q v := by
  have hle (i : Photon) : v.count (.photon i) ≤ 2 := by rw [hcounts]; split <;> omega
  have hne (i : Photon) : v.count (.photon i) ≠ 1 := by rw [hcounts]; split <;> omega
  have hpiece {k l} (hk : k = 0 ∨ IsSoftCut v S k) (hl : l = v.length ∨ IsSoftCut v S l)
      (hc : IsSoftCut v S k ∨ IsSoftCut v S l) (hkl : k < l) :
      0 < endWeight S q (wordPiece v k l) := by
    by_cases hp : Word.Point.external ∈ wordPiece v k l
    · exact hprobe hc hp
    · have hl' := hl.elim (fun h => h.le) (fun h => (IsSoftCut.bounds h).2.le)
      have hproper := hc.imp (fun h => (IsSoftCut.bounds h).1) (fun h => (IsSoftCut.bounds h).2)
      exact endWeight_wordPiece_pos hsk hle hkl hl' hproper
        (left_count_ne_one hk) (right_count_ne_one hl hne) hp
  exact card_softGaps_lt_endWeight
    (fun hk hl hkl => hpiece hk (Or.inr hl) (Or.inr hl) hkl)
    (fun hk => hpiece (Or.inr hk) (Or.inl rfl) (Or.inl hk) (IsSoftCut.bounds hk).2)
    hweight

/-- A sum over `S` of `n` for each element of `U`. -/
private theorem sum_ite_mem (S U : Finset Photon) (n : ℕ) :
    (∑ i ∈ S, if i ∈ U then n else 0) = n * (U ∩ S).card := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm S U]
  simp [Nat.mul_comm]

/-- The weight of a word with both ends of each photon. -/
private theorem endWeight_of_paired {v : List (Point 4)} {S U : Finset Photon} {q : ℕ}
    (hcounts : ∀ i : Photon, v.count (.photon i) = if i ∈ U then 2 else 0) :
    endWeight S q v = 2 * (U ∩ S).card + q * v.count .external := by
  simp only [endWeight, hcounts, sum_ite_mem]

/-- The number of ends of a photon in a word of photons. -/
private theorem count_map_photon (w : List Photon) (i : Photon) :
    (w.map Word.Point.photon).count (.photon i) = w.count i :=
  List.count_map_of_injective w Word.Point.photon (fun _ _ h => Word.Point.photon.inj h) i

/-- A word of photons does not have the external vertex. -/
private theorem external_notMem_map_photon (w : List Photon) :
    Word.Point.external ∉ w.map Word.Point.photon := by
  simp [List.mem_map]

/-- An irreducible word on `U` has both ends of each photon of `U` and no other photon. -/
private theorem IsIrreducibleWord.count_eq {U : Finset Photon} {w : List Photon} (hw :
    GroupV.IsIrreducibleWord U w) (i : Photon) :
    w.count i = if i ∈ U then 2 else 0 := by
  by_cases hi : i ∈ U
  · simpa only [ite_eq_left hi] using hw.2.2.1 i hi
  · rw [ite_eq_right hi, List.count_eq_zero]
    intro hm
    exact hi (hw.2.1 ▸ List.mem_toFinset.mpr hm)

/-- The word with the photons `a` before the external vertex and `b` behind it. -/
private def withExternal (a b : List Photon) : List (Point 4) :=
  a.map Word.Point.photon ++ Word.Point.external :: b.map Word.Point.photon

/-- A marked word has the external vertex between two words of photons. -/
private theorem map_markedWord_eq (w : List Photon) (p : ℕ) :
    (markedWord w (some p)).map Point.ofMark = withExternal (w.take p) (w.drop p) := by
  simp [markedWord, Point.ofMark, withExternal, List.map_map, Function.comp_def, List.append_assoc]

/-- The number of ends of a photon in a word with the external vertex. -/
private theorem count_withExternal (a b : List Photon) (i : Photon) :
    (withExternal a b).count (.photon i) = (a ++ b).count i := by
  simp [withExternal, count_map_photon]

/-- The external vertex occurs once. -/
private theorem count_external_withExternal (a b : List Photon) :
    (withExternal a b).count Word.Point.external = 1 := by
  simp [withExternal,
    List.count_eq_zero.mpr (external_notMem_map_photon a),
    List.count_eq_zero.mpr (external_notMem_map_photon b)]

/-- The number of ends in the first points of a word with the external vertex. -/
private theorem count_take_withExternal (a b : List Photon) (k : ℕ) (i : Photon) :
    ((withExternal a b).take k).count (.photon i) =
      ((a ++ b).take (if k ≤ a.length then k else k - 1)).count i := by
  by_cases hk : k ≤ a.length
  · have hmap : k ≤ (a.map Word.Point.photon).length := by simpa using hk
    rw [withExternal, List.take_append_of_le_length hmap, ite_eq_left hk,
      List.take_append_of_le_length hk, ← List.map_take, count_map_photon]
  · have hsub : k - a.length = (k - 1 - a.length) + 1 := by omega
    have ha : a.length ≤ k - 1 := by omega
    have hmap : (a.map Word.Point.photon).length ≤ k := by simpa using ha.trans (Nat.sub_le k 1)
    simp only [withExternal, List.take_append, List.length_map, ite_eq_right hk]
    rw [List.take_of_length_le hmap, List.take_of_length_le ha, hsub, List.take_succ_cons,
      ← List.map_take]
    simp [-List.map_take, count_map_photon]

/-- A piece with the external vertex begins at or before it and ends behind it. -/
private theorem bounds_of_external_mem {a b : List Photon} {k l : ℕ}
    (hp : Word.Point.external ∈ wordPiece (withExternal a b) k l) :
    k ≤ a.length ∧ a.length < l := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hp
  simp only [wordPiece, List.getElem_drop, List.getElem_take, withExternal] at he
  have hjl : k + j < l := by
    simp only [wordPiece, List.length_drop, List.length_take] at hj
    omega
  have hindex : k + j = a.length := by
    rw [List.getElem_append] at he
    split at he
    · exact (external_notMem_map_photon a (he ▸ List.getElem_mem _)).elim
    · rw [List.getElem_cons] at he
      split at he
      · simp only [List.length_map] at *
        omega
      · exact (external_notMem_map_photon b (he ▸ List.getElem_mem _)).elim
  omega

/-- In a marked word each gap has an open photon. -/
private theorem photonsOver_markedWord_nonempty {U : Finset Photon} {w : List Photon} {p : ℕ}
    (hw : GroupV.IsIrreducibleWord U w) (hp : IsPosition w (some p)) :
    let v := withExternal (w.take p) (w.drop p)
    ∀ e < lineCount v, (photonsOver v e).Nonempty := by
  intro v e he
  obtain ⟨hp0, hp1⟩ := hp
  have hplen := List.length_take_of_le hp1.le
  have hlen : v.length = w.length + 1 := by
    simp only [v, withExternal, List.length_append, List.length_map, List.length_cons,
      hplen, List.length_drop]
    omega
  have he' : e + 1 < w.length + 1 := by
    unfold lineCount at he
    omega
  let k := if e + 1 ≤ p then e + 1 else e + 1 - 1
  have hk : 0 < k ∧ k < w.length := by
    dsimp [k]
    split <;> omega
  obtain ⟨i, _, hc⟩ := hw.2.2.2 k hk.1 hk.2
  have ht : (v.take (e + 1)).count (.photon i) = (w.take k).count i := by
    simpa only [v, k, List.take_append_drop, hplen] using
      count_take_withExternal (w.take p) (w.drop p) (e + 1) i
  exact ⟨i, mem_photonsOver.mpr (ht.trans hc)⟩

/-- A photon that does not cross the external vertex is not open there. -/
private theorem count_take_ne_one_of_not_crossing {S U : Finset Photon} {w : List Photon} {p : ℕ}
    (hp : p ≤ w.length) (hw : GroupV.IsIrreducibleWord U w)
    (htint : ∀ i ∈ U ∩ S, sidesAt w p i ≠ Side.crossing) :
    ∀ i ∈ S, ((withExternal (w.take p) (w.drop p)).take p).count (.photon i) ≠ 1 := by
  intro i hi hc
  have ht : ((withExternal (w.take p) (w.drop p)).take p).count (.photon i) =
      (w.take p).count i := by
    simpa only [List.length_take_of_le hp, ite_eq_left (Nat.le_refl p), List.take_append_drop] using
      count_take_withExternal (w.take p) (w.drop p) p i
  have hone := ht.symm.trans hc
  have hu : i ∈ U := by
    rw [← hw.2.1, List.mem_toFinset]
    exact List.mem_of_mem_take (List.count_pos_iff.mp (by omega : 0 < (w.take p).count i))
  exact htint i (Finset.mem_inter.mpr ⟨hu, hi⟩) (by simp [sidesAt, hone])

/-- An irreducible skeleton has fewer soft gaps than ends of soft photons. -/
private theorem card_softGaps_lt_of_irreducible {S U : Finset Photon} {w : List Photon} (hw :
    GroupV.IsIrreducibleWord U w)
    (hsk : IsSkeleton (w.map Word.Point.photon)) (hs : (U ∩ S).Nonempty) :
    (softGaps (w.map Word.Point.photon) S).card < 2 * (U ∩ S).card := by
  have hcounts (i : Photon) : (w.map Word.Point.photon).count (.photon i) =
      if i ∈ U then 2 else 0 := by
    rw [count_map_photon, IsIrreducibleWord.count_eq hw]
  have hweight : endWeight S 0 (w.map Word.Point.photon) = 2 * (U ∩ S).card := by
    simp [endWeight_of_paired hcounts]
  have hpos : 0 < endWeight S 0 (w.map Word.Point.photon) := by
    rw [hweight]
    have hcard := Finset.card_pos.mpr hs
    omega
  rw [← hweight]
  apply card_softGaps_lt_of_paired hsk hcounts hpos
  intro k l _ hm
  exact (external_notMem_map_photon w (List.mem_of_mem_take (List.mem_of_mem_drop hm))).elim

/-- The two bounds for a skeleton with the external vertex. -/
private theorem card_softGaps_markedWord {S U : Finset Photon} {w : List Photon} {p : ℕ}
    (hw : GroupV.IsIrreducibleWord U w) (hp : IsPosition w (some p)) :
    let v := withExternal (w.take p) (w.drop p)
    IsSkeleton v → (softGaps v S).card ≤ 2 * (U ∩ S).card ∧
      ((U ∩ S).Nonempty → (∀ i ∈ U ∩ S, sidesAt w p i ≠ Side.crossing) →
        (softGaps v S).card < 2 * (U ∩ S).card) := by
  intro v hsk
  have hcounts (i : Photon) : v.count (.photon i) = if i ∈ U then 2 else 0 := by
    simp only [v, count_withExternal, List.take_append_drop, IsIrreducibleWord.count_eq hw]
  have hweight (q : ℕ) : endWeight S q v = 2 * (U ∩ S).card + q := by
    rw [endWeight_of_paired hcounts, show v.count .external =
        1 from count_external_withExternal _ _,
      Nat.mul_one]
  constructor
  · have hpos : 0 < endWeight S 1 v := by rw [hweight]; omega
    have hprobe {k l} (_ : IsSoftCut v S k ∨ IsSoftCut v S l)
        (hm : Word.Point.external ∈ wordPiece v k l) : 0 < endWeight S 1 (wordPiece v k l) := by
      have hc := List.count_pos_iff.mpr hm
      simp only [endWeight, Nat.one_mul]
      omega
    have hlt := card_softGaps_lt_of_paired hsk hcounts hpos hprobe
    rw [hweight] at hlt
    omega
  · intro hs htint
    have hp' : p ≤ w.length := hp.2.le
    have hpos : 0 < endWeight S 0 v := by
      have hcard := Finset.card_pos.mpr hs
      rw [hweight]
      omega
    have hprobe {k l} (hc : IsSoftCut v S k ∨ IsSoftCut v S l)
        (hm : Word.Point.external ∈ wordPiece v k l) : 0 < endWeight S 0 (wordPiece v k l) := by
      have h := bounds_of_external_mem hm
      rw [List.length_take_of_le hp'] at h
      exact endWeight_wordPiece_pos_of_closed (photonsOver_markedWord_nonempty hw hp) hc h.1 h.2.le
        (count_take_ne_one_of_not_crossing hp' hw htint)
    simpa only [hweight, Nat.add_zero] using card_softGaps_lt_of_paired hsk hcounts hpos hprobe

/-- A half word has one end of each crossing photon and both ends of each side photon. -/
private theorem count_of_mem_halfWords {Z U : Finset Photon} {f : Fin (Z.card + 2 * U.card) →
    Photon}
    (hzu : Disjoint Z U) (hf : f ∈ halfWords Z U) (i : Photon) :
    (withExternal (List.ofFn f) []).count (.photon i) =
      (if i ∈ Z then 1 else 0) + (if i ∈ U then 2 else 0) := by
  classical
  obtain ⟨hsupport, hz, hu, _⟩ := (Finset.mem_filter.mp hf).2
  rw [count_withExternal, List.append_nil]
  by_cases hiz : i ∈ Z
  · simp [hiz, Finset.disjoint_left.mp hzu hiz, hz i hiz]
  · by_cases hiu : i ∈ U
    · simp [hiz, hiu, hu i hiu]
    · simp only [ite_eq_right hiz, ite_eq_right hiu, Nat.zero_add]
      rw [List.count_eq_zero]
      intro hm
      have hmem : i ∈ Z ∪ U := hsupport ▸ List.mem_toFinset.mpr hm
      exact (Finset.mem_union.mp hmem).elim hiz hiu

/-- The weight of a half word. -/
private theorem endWeight_of_mem_halfWords {S Z U : Finset Photon} {f : Fin (Z.card + 2 * U.card) →
    Photon}
    (hzu : Disjoint Z U) (hf : f ∈ halfWords Z U) :
    endWeight S 0 (withExternal (List.ofFn f) []) =
      (Z ∩ S).card + 2 * (U ∩ S).card := by
  simp only [endWeight, count_of_mem_halfWords hzu hf, Finset.sum_add_distrib,
    sum_ite_mem, Nat.zero_mul, Nat.add_zero, Nat.one_mul]

/-- In a half word each gap has an open photon. -/
private theorem photonsOver_halfWord_nonempty {Z U : Finset Photon} {f : Fin (Z.card +
    2 * U.card) → Photon}
    (hf : f ∈ halfWords Z U) :
    let v := withExternal (List.ofFn f) []
    ∀ e < lineCount v, (photonsOver v e).Nonempty := by
  classical
  intro v e he
  have hlen : v.length = (List.ofFn f).length + 1 := by simp [v, withExternal]
  have he' : e + 1 ≤ (List.ofFn f).length := by
    unfold lineCount at he
    omega
  obtain ⟨i, _, hc⟩ := (Finset.mem_filter.mp hf).2.2.2.2 (e + 1) (Nat.zero_lt_succ e) he'
  have ht : (v.take (e + 1)).count (.photon i) = ((List.ofFn f).take (e + 1)).count i := by
    simpa only [List.append_nil, ite_eq_left he'] using
      count_take_withExternal (List.ofFn f) [] (e + 1) i
  exact ⟨i, mem_photonsOver.mpr (ht.trans hc)⟩

/-- A piece of a half word that ends at a soft cut has an end of a photon of `S`. -/
private theorem endWeight_halfWord_piece_pos {S Z U : Finset Photon} {f : Fin (Z.card +
    2 * U.card) → Photon}
    (hzu : Disjoint Z U) (hf : f ∈ halfWords Z U) :
    let v := withExternal (List.ofFn f) []
    IsSkeleton v →
    ∀ {k l}, k = 0 ∨ IsSoftCut v S k → IsSoftCut v S l → k < l →
      0 < endWeight S 0 (wordPiece v k l) := by
  intro v hsk k l hk hl hkl
  have hbounds := IsSoftCut.bounds hl
  have hlen : v.length = (List.ofFn f).length + 1 := by simp [v, withExternal]
  have hmap : l ≤ ((List.ofFn f).map Word.Point.photon).length := by
    have h := hbounds.2
    rw [hlen] at h
    rw [List.length_map]
    omega
  have htake : v.take l = ((List.ofFn f).map Word.Point.photon).take l :=
    List.take_append_of_le_length hmap
  have hprobe : Word.Point.external ∉ wordPiece v k l := by
    intro hm
    have ht := List.mem_of_mem_drop hm
    rw [htake] at ht
    exact external_notMem_map_photon _ (List.mem_of_mem_take ht)
  have hcounts (i : Photon) : v.count (.photon i) ≤ 2 := by
    rw [count_of_mem_halfWords hzu hf]
    by_cases hiz : i ∈ Z
    · simp [hiz, Finset.disjoint_left.mp hzu hiz]
    · simp only [ite_eq_right hiz, Nat.zero_add]
      split <;> omega
  exact endWeight_wordPiece_pos hsk hcounts hkl hbounds.2.le (Or.inr hbounds.2)
    (left_count_ne_one hk) (IsSoftCut.count_ne_one hl) hprobe

section

/-- **Counting**: a skeleton has at most as many soft gaps as ends of soft photons; self-energies
have fewer. -/
theorem card_softGaps_le (S : Finset Photon) :
    (∀ U w, IsIrreducibleWord U w →
      (IsSkeleton (w.map Point.photon) → (U ∩ S).Nonempty →
        (softGaps (w.map Point.photon) S).card < 2 * (U ∩ S).card) ∧
      ∀ p, IsPosition w (some p) → let v := (markedWord w (some p)).map Point.ofMark
        IsSkeleton v → (softGaps v S).card ≤ 2 * (U ∩ S).card ∧
          ((U ∩ S).Nonempty → (∀ i ∈ U ∩ S, sidesAt w p i ≠ Side.crossing) →
            (softGaps v S).card < 2 * (U ∩ S).card)) ∧
    ∀ Z U, Disjoint Z U → ∀ f ∈ halfWords Z U,
      let v := (List.ofFn f).map Point.photon ++ [Point.external]
      IsSkeleton v → (softGaps v S).card ≤ (Z ∩ S).card + 2 * (U ∩ S).card := by
  constructor
  · intro U w hw
    constructor
    · exact card_softGaps_lt_of_irreducible hw
    · intro p hp v hsk
      dsimp only [v] at hsk ⊢
      rw [map_markedWord_eq] at hsk ⊢
      exact card_softGaps_markedWord hw hp hsk
  · intro Z U hzu f hf
    let v := withExternal (List.ofFn f) []
    change IsSkeleton v → (softGaps v S).card ≤ _
    intro hsk
    have hle := card_softGaps_le_endWeight (endWeight_halfWord_piece_pos (S := S) hzu hf hsk)
    simpa only [endWeight_of_mem_halfWords hzu hf] using hle

end

section

/-- The count is strict for a half with a soft side photon and no soft crossing photon. -/
theorem card_softGaps_lt_of_half (S Z U : Finset Photon) (hzu : Disjoint Z U) (hzs : Disjoint Z S)
    (hs : (U ∩ S).Nonempty) : ∀ f ∈ halfWords Z U,
    let v := (List.ofFn f).map Point.photon ++ [Point.external]
    IsSkeleton v → (softGaps v S).card < 2 * (U ∩ S).card := by
  intro f hf
  let v := withExternal (List.ofFn f) []
  change IsSkeleton v → (softGaps v S).card < _
  intro hsk
  have hnone : Z ∩ S = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hzs
  have hweight : endWeight S 0 v = 2 * (U ∩ S).card := by
    simpa only [hnone, Finset.card_empty, Nat.zero_add] using endWeight_of_mem_halfWords (S :=
        S) hzu hf
  have hpos : 0 < endWeight S 0 v := by
    have hcard := Finset.card_pos.mpr hs
    rw [hweight]
    omega
  have hend {k : ℕ} (hk : IsSoftCut v S k) :
      0 < endWeight S 0 (wordPiece v k v.length) := by
    apply endWeight_wordPiece_pos_of_closed (photonsOver_halfWord_nonempty hf) (Or.inl hk)
      (IsSoftCut.bounds hk).2.le le_rfl
    intro i hi
    have hzi : i ∉ Z := fun hz => Finset.disjoint_left.mp hzs hz hi
    rw [List.take_length, count_of_mem_halfWords hzu hf, ite_eq_right hzi, Nat.zero_add]
    split <;> omega
  rw [← hweight]
  exact card_softGaps_lt_endWeight (v := v) (endWeight_halfWord_piece_pos hzu hf hsk) hend hpos

end

end

end QED.FourLoop.GroupV.SoftLimit
