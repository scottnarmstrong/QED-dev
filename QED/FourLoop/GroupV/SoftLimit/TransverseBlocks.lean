/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.SelfEnergySum
public import QED.FourLoop.GroupV.SoftLimit.TransverseWords

/-!
# Hard blocks around the external vertex

* `centered_shell`: a block with strings on its lines vanishes between two projectors if its bare
  words do.
* `cover_inside_block`: inside a hard block in a half, the hard photons are those of the block
  alone.
* `contract_difference`: the integral of the difference of two matrix products with nearly the
  same lines.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

section

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

variable {D : ℕ} [NeZero D] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

private theorem contractU_sum (t u : Times) (U : Finset Photon) {α : Type} (a : Finset α)
    (c : α → ℂ) (F : α → SampleKernel D A) (x : MomentumSample D) (r : Polarizations D)
    (hF : ∀ i ∈ a, Integrable (fun y : U → Fin D → ℝ =>
      photonWeight t u U y • ∑ s : U → Fin D, F i (mergeSample U x y) (mergeSample U r s))) :
    contractPhotons t u U (fun x r => ∑ i ∈ a, c i • F i x r) x r =
      ∑ i ∈ a, c i • contractPhotons t u U (F i) x r := by
  unfold contractPhotons
  have he (y : U → Fin D → ℝ) :
      photonWeight t u U y • (∑ s : U → Fin D, ∑ i ∈ a,
          c i • F i (mergeSample U x y) (mergeSample U r s)) =
        ∑ i ∈ a, c i • (photonWeight t u U y • ∑ s : U → Fin D,
            F i (mergeSample U x y) (mergeSample U r s)) := by
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum, smul_comm (photonWeight t u U y)]
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_smul]
  · exact fun i hi => (hF i hi).smul (c i)

/-- The photons of the skeleton are integrated after those of the strings. -/
private theorem evalWord_outer {T : LineAlgebra D A} {t u : Times} (ht' : t ∈ orth Photon)
    (hu : u ∈ unitScales) {K : Momentum D} (hL : ∀ S, IsModerate (fun x _ => shiftedLine T u K x S))
    {U J : Finset Photon} (hUJ : Disjoint U J) (S : Finset Photon) (P : FormalWords) (hP :
        P ∈ wordSpan (fun v => U ⊆ wordPhotons v))
    (x : MomentumSample D) (r : Polarizations D) :
    evalWord T t u K (U ∪ J) S x r P =
      contractPhotons t u U (fun x r => evalWord T t u K J S x r P) x r := by
  simp only [evalWord, liftWords_apply]
  let F := fun v : FreeMonoid (Point 4) => contractPhotons t u (J ∩ wordPhotons (FreeMonoid.toList
      v))
    (wordKernel T u K S (FreeMonoid.toList v))
  change _ = contractPhotons t u U (fun z s => ∑ v ∈ P.coeff.support, P.coeff v • F v z s) x r
  rw [contractU_sum]
  · apply Finset.sum_congr rfl
    intro v hv
    have hh := mem_wordSpan.1 hP v hv
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hh,
      (contractPhotons_union ht' hu (isModerate_wordKernel hL S _) (hUJ.mono_right
          Finset.inter_subset_left) x r).1]
  · intro v _
    exact (contractPhotons_union ht' hu (isModerate_wordKernel hL S _) (hUJ.mono_right
        Finset.inter_subset_left) x r).2

/-- The word has only photons of `B`, each of them twice or not at all, and no external vertex or
momentum transfer. -/
private def InsertionOn (B : Finset Photon) (w : List (Point 4)) : Prop :=
  wordPhotons w ⊆ B ∧ (∀ a, w.count (.photon a) = 0 ∨ w.count (.photon a) = 2) ∧
    Word.Point.external ∉ w ∧ Word.Point.transfer ∉ w

private theorem inserted_concat {B C : Finset Photon} {a b : List (Point 4)} (h : Disjoint B C)
    (ha : InsertionOn B a) (hb : InsertionOn C b) : InsertionOn (B ∪ C) (a ++ b) := by
  refine ⟨by rw [wordPhotons_append]; exact Finset.union_subset_union ha.1 hb.1, ?_, ?_, ?_⟩
  · intro i
    rw [List.count_append]
    by_cases hi : i ∈ B
    · have hn : Word.Point.photon i ∉ b := fun hm => Finset.disjoint_left.mp h hi (hb.1
        (mem_wordPhotons.mpr hm))
      simpa [List.count_eq_zero.mpr hn] using ha.2.1 i
    · have hn : Word.Point.photon i ∉ a := fun hm => hi (ha.1 (mem_wordPhotons.mpr hm))
      simpa [List.count_eq_zero.mpr hn] using hb.2.1 i
  · simp [ha.2.2.1, hb.2.2.1]
  · simp [ha.2.2.2, hb.2.2.2]

private theorem spread_no_kick (w : List Photon) (a : Fin (markedWord w none).length → Fin 5) :
    Word.Point.transfer ∉ insertUnits (markedWord w none) a := by
  simp only [insertUnits, List.mem_flatten, List.mem_ofFn, exists_exists_eq_and]
  rintro ⟨i, hi⟩
  have hj : ∃ j, (markedWord w none)[i.val]'i.isLt = some j := by simp [markedWord]
  obtain ⟨j, hj⟩ := hj
  change Word.Point.transfer ∈ Point.ofMark ((markedWord w none)[i.val]'i.isLt) :: _ at hi
  rw [hj] at hi
  simp [Point.ofMark] at hi

private theorem insert_proper (m : Series) (B : Finset Photon) :
    FormalWords.proper m B ∈ wordSpan (InsertionOn B) := by
  unfold FormalWords.proper
  refine (wordSpan _).sum_mem fun U hU => (wordSpan _).sum_mem fun f hf =>
    (wordSpan _).sum_mem fun j _ => (wordSpan _).smul_mem _ ((wordSpan _).sum_mem fun a _ =>
        single_mem_wordSpan ?_)
  obtain ⟨hn, hc, _⟩ := irreducible_insertUnits (isIrreducibleWord_of_mem hf) a
  exact ⟨by rw [hn]; exact Finset.mem_powerset.mp hU, fun i => by rw [hc]; split <;> simp,
    external_notMem_insertUnits _ _, spread_no_kick _ _⟩

private theorem inserted_strings (m : Series) (n : ℕ) (B : Finset Photon) :
    FormalWords.string m n B ∈ wordSpan (InsertionOn B) := by
  induction n generalizing B with
  | zero =>
    rw [FormalWords.string]
    split
    · rw [← single_nil]
      exact single_mem_wordSpan (by simp [InsertionOn, wordPhotons_nil])
    · exact (wordSpan _).zero_mem
  | succ n ih =>
    rw [FormalWords.string]
    split
    · rw [← single_nil]
      exact single_mem_wordSpan (by simp [InsertionOn, wordPhotons_nil])
    · refine (wordSpan _).sum_mem fun U hU => ?_
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      have hY : FormalWords.proper m U + m U • FormalWords.single [.unit] ∈ wordSpan (InsertionOn
          U) :=
        (wordSpan _).add_mem (insert_proper m U) ((wordSpan _).smul_mem _
          (single_mem_wordSpan (by simp [InsertionOn, wordPhotons_unit])))
      apply mul_mem_wordSpan (ih (B \ U)) hY
      intro a b ha hb
      have h := inserted_concat Finset.disjoint_sdiff.symm ha hb
      rwa [Finset.union_comm, Finset.union_sdiff_of_subset hsub] at h

/-- The points that stay when the mass insertions and the photons outside `J` are left out. -/
def keep (J : Finset Photon) : Point 4 → Bool
  | .photon a => decide (a ∈ J)
  | .external => true
  | _ => false

private theorem count_kept {J : Finset Photon} {p : Point 4} (hp : keep J p = true) (w :
    List (Point 4)) :
    (w.filter (keep J)).count p = w.count p := by
  induction w with
  | nil => simp
  | cons q w ih =>
    by_cases h : q = p
    · subst q
      simp [hp, ih]
    · cases hk : keep J q <;> simp [hk, h, ih]

/-- The word `w` is the word `v` with closed words in its gaps, whose photons lie in `F`. -/
private structure FilledShape (J F : Finset Photon) (v w : List (Point 4)) : Prop where
  /-- The photons. -/
  labels : wordPhotons w ⊆ J ∪ F
  /-- The other photons end twice or not at all. -/
  pairs : ∀ a ∉ J, w.count (.photon a) = 0 ∨ w.count (.photon a) = 2
  /-- Without the closed words `w` is `v`. -/
  strip : w.filter (keep J) = v
  /-- The first points agree. -/
  head : w.head? = v.head?
  /-- The last points agree. -/
  last : w.getLast? = v.getLast?
  /-- There is no momentum transfer. -/
  noKick : Word.Point.transfer ∉ w

private theorem filled_shape (m : Series) (v : List (Point 4)) (X : ℕ → Finset Photon) (J :
    Finset Photon)
    (hv : ∀ p ∈ v, keep J p = true) (hd : Disjoint J (fillNames v X))
    (hX : ∀ i < lineCount v, ∀ j < lineCount v, i ≠ j → Disjoint (X i) (X j)) :
    fillExpr m v X ∈ wordSpan (FilledShape J (fillNames v X) v) := by
  induction v generalizing X with
  | nil =>
    rw [fillExpr, ← single_nil, fillNames]
    exact single_mem_wordSpan ⟨by simp [wordPhotons_nil], by simp, rfl, rfl, rfl, by simp⟩
  | cons p v ih =>
    have hp := hv p (by simp)
    have hpk : p ≠ Word.Point.transfer := by
      intro h
      simp [h, keep] at hp
    have hpn : wordPhotons [p] ⊆ J := by
      intro a ha
      have he : Word.Point.photon a = p := List.mem_singleton.mp (mem_wordPhotons.mp ha)
      simpa [← he, keep] using hp
    cases v with
    | nil =>
      rw [fillExpr, fillNames]
      refine single_mem_wordSpan
          ⟨by simpa using hpn, ?_, by simp [hp], rfl, rfl, by simpa using Ne.symm hpk⟩
      intro a ha
      have hn : p ≠ Word.Point.photon a := fun h => ha (hpn (mem_wordPhotons.mpr (by simp [h])))
      simp [hn]
    | cons q qs =>
      let v := q :: qs
      let Y : ℕ → Finset Photon := fun e => X (e + 1)
      let F := fillNames v Y
      have hg : lineCount (p :: q :: qs) = lineCount (q :: qs) + 1 := by simp [lineCount]
      change Disjoint J (X 0 ∪ F) at hd
      have h0F : Disjoint (X 0) F := by
        refine Finset.disjoint_left.mpr fun a ha hb => ?_
        obtain ⟨e, he, he'⟩ := (mem_fillNames (q :: qs) Y a).mp hb
        exact Finset.disjoint_left.mp (hX 0 (by omega) (e+1) (by omega) (by omega)) ha he'
      have htail := ih Y (fun p hp => hv p (List.mem_cons_of_mem _ hp))
        (hd.mono_right Finset.subset_union_right) (fun i hi j hj hij => hX (i+1) (by omega) (j+1)
            (by omega) (by omega))
      rw [fillExpr, mul_assoc]
      let Q (w : List (Point 4)) := ∃ a b, w = a ++ b ∧ InsertionOn (X 0) a ∧ FilledShape J F v b
      apply mul_mem_wordSpan (P := fun w => w = [p]) (Q := Q) (single_mem_wordSpan rfl)
      · exact mul_mem_wordSpan (inserted_strings m _ (X 0)) htail (fun a b ha hb => ⟨a, b, rfl, ha,
          hb⟩)
      · rintro _ w rfl ⟨a, b, rfl, ha, hb⟩
        change FilledShape J (X 0 ∪ F) (p :: v) ([p] ++ (a ++ b))
        have hbl : ∃ z, b.getLast? = some z := by
          obtain ⟨a, z, hz⟩ := (List.eq_nil_or_concat' v).resolve_left (List.cons_ne_nil _ _)
          exact ⟨z, by rw [hb.last, hz]; simp⟩
        have hkeep : a.filter (keep J) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro z hz
          obtain ⟨hm, hk⟩ := List.mem_filter.mp hz
          cases z with
          | photon j =>
            have hj : j ∈ J := by simpa [keep] using hk
            exact Finset.disjoint_left.mp hd hj (Finset.mem_union_left _ (ha.1 (mem_wordPhotons.mpr
                hm)))
          | external => exact ha.2.2.1 hm
          | unit | transfer => simp [keep] at hk
        refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
        · rw [wordPhotons_append, wordPhotons_append]
          exact Finset.union_subset (hpn.trans Finset.subset_union_left) <|
            Finset.union_subset (ha.1.trans (Finset.subset_union_left.trans
                Finset.subset_union_right))
              (hb.labels.trans (Finset.union_subset_union Subset.rfl Finset.subset_union_right))
        · intro j hj
          have hn : Word.Point.photon j ∉ [p] := fun hm => hj (hpn (mem_wordPhotons.mpr hm))
          rw [List.count_append, List.count_eq_zero.mpr hn, zero_add, List.count_append]
          by_cases h : j ∈ X 0
          · have hn' : Word.Point.photon j ∉ b := fun hm => by
              rcases Finset.mem_union.mp (hb.labels (mem_wordPhotons.mpr hm)) with hj' | hF
              · exact hj hj'
              · exact Finset.disjoint_left.mp h0F h hF
            simpa [List.count_eq_zero.mpr hn'] using ha.2.1 j
          · have hn' : Word.Point.photon j ∉ a := fun hm => h (ha.1 (mem_wordPhotons.mpr hm))
            simpa [List.count_eq_zero.mpr hn'] using hb.pairs j hj
        · simp [List.filter_append, hkeep, hp, hb.strip]
        · obtain ⟨z, hz⟩ := hbl
          have hvz := hb.last.symm.trans hz
          rw [List.getLast?_append, List.getLast?_append, hz]
          change some z = (p :: v).getLast?
          have he : ([p] ++ v).getLast? = some z := by rw [List.getLast?_append, hvz]; rfl
          exact he.symm
        · simp [Ne.symm hpk, ha.2.2.2, hb.noKick]

/-- If every line of a word has a photon over it, so has every line of the word with closed words
in its gaps. -/
private theorem filled_cover {J F : Finset Photon} {v w : List (Point 4)} (hf : FilledShape J F v w)
    (hv : ∀ a < lineCount v, (photonsOver v a).Nonempty) (hJ : wordPhotons v ⊆ J)
    (hp : ∀ p ∈ v, keep J p = true) (e : ℕ) (he : e < lineCount w) : (photonsOver w e).Nonempty :=
        by
  let n := e + 1
  let p := (w.take n).filter (keep J)
  let q := (w.drop n).filter (keep J)
  have hv' : v = p ++ q := by
    rw [← hf.strip, ← List.take_append_drop n w, List.filter_append]
  have hp' : p ≠ [] := by
    cases w with
    | nil => simp [lineCount] at he
    | cons a as =>
      have hm : a ∈ v := List.mem_of_head? (show v.head? = some a from hf.head.symm)
      simp [p, n, hp a hm]
  have hq' : q ≠ [] := by
    obtain ⟨a, z, hz⟩ := (List.eq_nil_or_concat' w).resolve_left
        (by rintro rfl; simp [lineCount] at he)
    have hm : z ∈ v := List.mem_of_getLast? (show v.getLast? = some z by rw [← hf.last, hz]; simp)
    have hn : n ≤ a.length := by rw [hz] at he; simpa [lineCount, n, Nat.succ_le_iff] using he
    simp [q, hz, List.drop_append_of_le_length hn, List.filter_append, hp z hm]
  have hn : p.length - 1 < lineCount v := by
    rw [hv', lineCount, List.length_append]
    have hq := List.length_pos_iff.mpr hq'
    have hp := List.length_pos_iff.mpr hp'
    omega
  obtain ⟨i, hi⟩ := hv _ hn
  have hmem : i ∈ J := hJ (photonsOver_subset v _ hi)
  have hph : keep J (.photon i) = true := by simp [keep, hmem]
  have hi' := (Finset.mem_filter.mp hi).2
  have hlen : p.length - 1 + 1 = p.length := Nat.sub_add_cancel (List.length_pos_iff.mpr hp')
  rw [hlen, hv', List.take_left] at hi'
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (count_kept hph _).symm.trans hi'⟩⟩

private theorem filled_closed {J F : Finset Photon} {v w : List (Point 4)} (hv : IsClosedWord J v)
    (hp : Word.Point.external ∈ v) (hJ : wordPhotons v = J) (hk : ∀ p ∈ v, keep J p = true)
    (hf : FilledShape J F v w) : IsClosedWord (wordPhotons w) w ∧ Word.Point.external ∈ w := by
  have hprobe : w.count Word.Point.external = v.count Word.Point.external :=
      by rw [← count_kept (J := J) (p := Word.Point.external) rfl w, hf.strip]
  have hn : w ≠ [] := fun he => hv.2.2.2.1 (by simpa [he] using hf.strip.symm)
  have hcount (a : Photon) : w.count (.photon a) = 0 ∨ w.count (.photon a) = 2 := by
    by_cases ha : a ∈ J
    · have h := count_kept (J := J) (p := Word.Point.photon a) (by simp [keep, ha]) w
      rw [hf.strip, hv.1 a, ite_eq_left ha] at h
      exact Or.inr h.symm
    · exact hf.pairs a ha
  refine ⟨⟨?_, hprobe.trans_le hv.2.1, hf.noKick, hn,
      fun e he => filled_cover hf hv.2.2.2.2 hJ.le hk e he⟩,
    List.count_pos_iff.mp (hprobe ▸ List.count_pos_iff.mpr hp)⟩
  intro a
  rcases hcount a with h | h
  · have ha : a ∉ wordPhotons w := fun ha =>
      by have hh := List.count_pos_iff.mpr (mem_wordPhotons.mp ha); omega
    simp [ha, h]
  · have ha : a ∈ wordPhotons w := mem_wordPhotons.mpr (List.count_pos_iff.mp (by omega))
    simp [ha, h]

private theorem contract_raw_probe (T : LineAlgebra D A) (t u : Times) (v : List (Point 4))
    (hc : ∀ i, v.count (.photon i) ≤ 2) (x : MomentumSample D) (r : Polarizations D) :
    contractPhotons t u (wordPhotons v) (wordKernel T u 0 ∅ v) x r =
        closedWordIntegral T t u (wordPhotons v) 0 v T.external := by
  unfold contractPhotons closedWordIntegral photonWeight
  apply integral_congr_ae
  filter_upwards [] with y
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [wordKernel]
  unfold bareWord
  rw [wordChain_eq_wordMatrix]
  apply mats_congr_used
  · intro e _
    rw [openPhotons_take hc, shiftedLine]
    apply congrArg T.line
    unfold sampleMomentum
    congr 1
    exact Finset.sum_congr rfl fun a ha => by simp [mergeSample, photonsOver_subset v e ha]
  · intro p hp
    cases p with
    | photon i => simp [vertexMatrix, mergeSample, mem_wordPhotons.mpr hp]
    | external | unit | transfer => rfl

private theorem dressed_with_probe (T : LineAlgebra D A) (V : A) (t u : Times) (U :
    Finset Photon) (K : Momentum D) :
    dressedLine { T with external := V } t u U K = dressedLine T t u U K := by
  unfold dressedLine
  generalize U.card = n
  induction n generalizing U with
  | zero => simp [dressedLineAux]
  | succ n ih =>
    simp only [dressedLineAux, ih]
    rfl

/-- The integral of a filled block around the external vertex vanishes between two projectors. -/
theorem centered_shell [CompleteSpace A] (T : LineAlgebra D A)
    (h₂ : T.IsRegular) (t u : Times) (ht₀ : t ∈ orth Photon) (hu : u ∈ unitScales) (V : A)
    (H : Finset Photon) (v : List (Point 4)) (hv : IsClosedWord H v) (hp : Word.Point.external ∈ v)
    (hk : ∀ p ∈ v, keep H p = true) (X : ℕ → Finset Photon)
    (hd : Disjoint H (fillNames v X)) (hX : ∀ i < lineCount v, ∀ j < lineCount v, i ≠ j →
        Disjoint (X i) (X j))
    (hshell : ∀ U W, IsClosedWord U W → Word.Point.external ∈ W →
        T.shellProj * closedWordIntegral T t u U 0 W V * T.shellProj = 0)
    (x : MomentumSample D) (r : Polarizations D) :
    T.shellProj * contractPhotons t u H (fun z s => Word.wordMatrix v
      (fun e => dressedLine T t u (X e) (sampleMomentum u 0 (photonsOver v e) z)) (vertexMatrix { T
          with external := V } s)) x r * T.shellProj = 0 := by
  let T' : LineAlgebra D A := { T with external := V }
  let F := fillNames v X
  let P := fillExpr (sideMass D t u) v X
  have hn : wordPhotons v = H := by
    ext a
    rw [mem_wordPhotons, ← List.count_pos_iff, hv.1]
    split <;> simp_all
  have hcount (a : Photon) : v.count (.photon a) ≤ 2 := by rw [hv.1]; split <;> omega
  have hL (s : Finset Photon) : IsModerate (fun z _ => shiftedLine T' u 0 z s) :=
    isModerate_shiftedLine h₂ hu (Or.inl rfl) s
  have hkeep : P ∈ wordSpan (fun w => H ⊆ wordPhotons w) :=
    wordSpan_mono (fun w hw => hn ▸ hw.1) (fillExpr_mem_wordSpan _ v X)
  have hfill : (fun z s => evalWord T' t u 0 F ∅ z s P) =
      (fun z s => Word.wordMatrix v (fun e => dressedLine T t u (X e) (sampleMomentum u 0
          (photonsOver v e) z)) (vertexMatrix T' s)) := by
    funext z s
    rw [show evalWord T' t u 0 F ∅ z s P = _ from
      eval_fillExpr ht₀ hu hL v X ∅ (by simpa [hn] using hd) hX z s]
    rw [wordChain_eq_wordMatrix]
    apply mats_congr_used
    · intro e _
      simp only [openPhotons_take hcount, dressed_with_probe, T']
    · intro p _
      rfl
  change T.shellProj * contractPhotons t u H _ x r * T.shellProj = 0
  rw [← hfill, ← evalWord_outer ht₀ hu hL hd ∅ P hkeep]
  simp only [evalWord, liftWords_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hw := mem_wordSpan.mp (filled_shape (sideMass D t u) v X H hk hd hX) a ha
  obtain ⟨hc, hp'⟩ := filled_closed hv hp hn hk hw
  rw [Finset.inter_eq_right.mpr hw.labels, contract_raw_probe T' t u _
    (fun i => by rw [hc.1]; split <;> omega)]
  have he := hshell _ _ hc hp'
  change T.shellProj * closedWordIntegral T' t u _ 0 _ T'.external * T.shellProj = 0 at he
  rw [he, smul_zero]

/-- The word with the photon ends `l`, the point `p` and the photon ends `r`. -/
def blockPoints (p : Point 4) (l r : List Photon) : List (Point 4) :=
    l.map Word.Point.photon ++ [p] ++ r.map Word.Point.photon

/-- The photons of a block. -/
def blockPhotons (l r : List Photon) : Finset Photon := (l ++ r).toFinset

/-- The number of lines of a block. -/
theorem lineCount_blockPoints (p : Point 4) (l r : List Photon) : lineCount (blockPoints p l r) =
    l.length + r.length := by
  simp [blockPoints, lineCount]

/-- The photons of a block around the external vertex. -/
theorem wordPhotons_blockPoints (l r : List Photon) : wordPhotons (blockPoints .external l r) =
    blockPhotons l r := by
  ext a
  simp [wordPhotons, blockPoints, blockPhotons, List.mem_map]

/-- The external vertex is a point of its block. -/
theorem external_mem_blockPoints (l r : List Photon) :
    Word.Point.external ∈ blockPoints .external l r := by simp [blockPoints]

private theorem block_count (p : Point 4) (l r : List Photon) (a : Photon) :
    (blockPoints p l r).count (.photon a) = (l ++ r).count a + (if p = .photon a then 1 else 0) :=
        by
  simp only [blockPoints, List.count_append, List.count_map_of_injective _ _ photon_injective,
    List.count_cons, List.count_nil]
  simp only [beq_iff_eq]
  omega

private theorem block_cut_count (l r : List Photon) {i a : Photon} (h : i ≠ a) (n : ℕ) :
    ((blockPoints (.photon i) l r).take n).count (.photon a) =
      ((blockPoints .external l r).take n).count (.photon a) := by
  simp only [blockPoints, List.append_assoc]
  simp only [List.take_append, List.count_append]
  cases hN : n - (l.map Word.Point.photon).length with
  | zero => simp
  | succ n => simp [h]

/-- A half is a block around one photon end, with a word before it and a half after it. -/
theorem wordPoints_eq_block (w pre l r post : List Photon) (i : Photon)
    (h : w = pre ++ (l ++ [i] ++ r) ++ post) :
    wordPoints w = pre.map Word.Point.photon ++ blockPoints (.photon i) l r ++ wordPoints post := by
  simp [h, wordPoints, blockPoints, List.append_assoc]

private theorem half_count_le {Z U : Finset Photon}
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U) (a : Photon) :
        (List.ofFn f).count a ≤ 2 := by
  obtain ⟨hn, hZ, hU, _⟩ := (Finset.mem_filter.mp hf).2
  by_cases hz : a ∈ Z
  · rw [hZ a hz]; decide
  by_cases hu : a ∈ U
  · simp [hU a hu]
  have ha : a ∉ List.ofFn f := fun h => by
    have h' := List.mem_toFinset.mpr h
    rw [hn] at h'
    simp [hz, hu] at h'
  simp [List.count_eq_zero.mpr ha]

/-- Every photon of a hard block is hard and ends in it twice. -/
theorem mem_blockPhotons_hard {U S : Finset Photon} {l r : List Photon}
    (h : ∀ a, (l ++ r).count a = 0 ∨ a ∈ U \ S ∧ (l ++ r).count a = 2) :
    ∀ a ∈ blockPhotons l r, a ∈ U \ S ∧ (l ++ r).count a = 2 := by
  intro a ha
  have hpos := List.count_pos_iff.mpr (List.mem_toFinset.mp ha)
  exact (h a).resolve_left (by omega)

/-- Both endpoints of a hard block label lie inside the block. -/
theorem hard_outside {Z U : Finset Photon} (_hZU : Disjoint Z U)
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U)
    {pre l r post : List Photon} {i : Photon} (hw : List.ofFn f = pre ++ (l ++ [i] ++ r) ++ post)
    {S : Finset Photon} (hh : ∀ a, (l ++ r).count a = 0 ∨ a ∈ U \ S ∧ (l ++ r).count a = 2) :
    ∀ a ∈ blockPhotons l r, a ∉ pre ∧ a ∉ post ∧ a ≠ i := by
  intro a ha
  have hq := (mem_blockPhotons_hard hh a ha).2
  have hle := half_count_le hf a
  rw [hw] at hle
  simp only [List.count_append] at hq hle
  have hi : a ≠ i := by
    rintro rfl
    simp at hle
    omega
  exact ⟨List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega), hi⟩

/-- A cut outside the block carries none of its hard labels. -/
theorem cover_outside_block {Z U : Finset Photon} (hZU : Disjoint Z U)
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U)
    {pre l r post : List Photon} {i : Photon} (hw : List.ofFn f = pre ++ (l ++ [i] ++ r) ++ post)
    {S : Finset Photon} (hh : ∀ a, (l ++ r).count a = 0 ∨ a ∈ U \ S ∧ (l ++ r).count a = 2)
    (e : ℕ) (he : e < pre.length ∨ pre.length + l.length + r.length ≤ e) :
    Disjoint (photonsOver (wordPoints (List.ofFn f)) e) (blockPhotons l r) := by
  rw [wordPoints_eq_block _ _ _ _ _ _ hw]
  refine Finset.disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨hp, _, hi⟩ := hard_outside hZU hf hw hh a hb
  have h := (Finset.mem_filter.mp ha).2
  rcases he with he | he
  · rw [List.append_assoc, List.take_append_of_le_length (by simpa using Nat.succ_le_of_lt he)] at h
    have hm : Word.Point.photon a ∉ pre.map Word.Point.photon := by simpa [List.mem_map] using hp
    exact hm (List.mem_of_mem_take (List.count_pos_iff.mp (by rw [h]; decide)))
  · have hlen : (pre.map Word.Point.photon ++ blockPoints (.photon i) l r).length ≤ e + 1 := by
      simp [blockPoints]
      omega
    rw [List.take_append, List.take_of_length_le hlen, List.count_append, List.count_append,
      block_count, (mem_blockPhotons_hard hh a hb).2] at h
    omega

/-- The hard photons over a line inside the block are the photons over that line of the block
around the external vertex; the other photons over the line are soft. -/
theorem cover_inside_block {Z U : Finset Photon} (hZU : Disjoint Z U)
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U)
    {pre l r post : List Photon} {i : Photon} (hw : List.ofFn f = pre ++ (l ++ [i] ++ r) ++ post)
    {S : Finset Photon} (hh : ∀ a, (l ++ r).count a = 0 ∨ a ∈ U \ S ∧ (l ++ r).count a = 2)
    (e : ℕ) (hlo : pre.length ≤ e) (hhi : e < pre.length + l.length + r.length)
    (hpre : pre ≠ [] → pre.length - 1 ∈ softGaps (wordPoints (List.ofFn f)) S)
    (hi : i ∈ S) :
    photonsOver (wordPoints (List.ofFn f)) e ∩ blockPhotons l r =
        photonsOver (blockPoints .external l r) (e - pre.length) ∧
    photonsOver (wordPoints (List.ofFn f)) e \ blockPhotons l r ⊆ S := by
  let w := wordPoints (List.ofFn f)
  let n := e - pre.length + 1
  have hw' : w = pre.map Word.Point.photon ++ blockPoints (.photon i) l r ++ wordPoints post :=
      wordPoints_eq_block _ _ _ _ _ _ hw
  have htake : w.take (e+1) = pre.map Word.Point.photon ++ (blockPoints (.photon i) l r).take n :=
      by
    rw [hw', List.append_assoc, List.take_append]
    have he : (pre.map Word.Point.photon).length ≤ e + 1 := by simp; omega
    have hn : e + 1 - (pre.map Word.Point.photon).length = n := by simp [n]; omega
    have hlen : n ≤ (blockPoints (.photon i) l r).length := by simp [n, blockPoints]; omega
    rw [List.take_of_length_le he, hn, List.take_append_of_le_length hlen]
  constructor
  · ext a
    by_cases ha : a ∈ blockPhotons l r
    · obtain ⟨hn, _, hne⟩ := hard_outside hZU hf hw hh a ha
      simp only [Finset.mem_inter, ha, and_true, photonsOver, Finset.mem_filter, Finset.mem_univ,
          true_and]
      rw [htake, List.count_append, List.count_map_of_injective _ _ photon_injective,
        List.count_eq_zero.mpr hn, zero_add, block_cut_count l r (Ne.symm hne)]
    · have h : a ∉ photonsOver (blockPoints .external l r) (e - pre.length) :=
        fun hm => ha (wordPhotons_blockPoints l r ▸ photonsOver_subset_wordPhotons hm)
      simp [ha, h]
  · intro a ha
    by_contra hnas
    have hne : i ≠ a := fun h => hnas (h ▸ hi)
    obtain ⟨hc, hb⟩ := Finset.mem_sdiff.mp ha
    have hzero : Word.Point.photon a ∉ blockPoints (.photon i) l r := by
      change a ∉ (l ++ r).toFinset at hb
      simp [blockPoints, List.mem_map] at hb ⊢
      tauto
    have h := (Finset.mem_filter.mp hc).2
    rw [htake, List.count_append, List.count_eq_zero.mpr (fun hm => hzero (List.mem_of_mem_take
        hm)), add_zero] at h
    have hn : pre ≠ [] := by intro he; simp [he] at h
    have htake' : w.take (pre.length - 1 + 1) = pre.map Word.Point.photon := by
      rw [Nat.sub_add_cancel (List.length_pos_iff.mpr hn), hw', List.append_assoc]
      exact List.take_append_of_le_length (by simp) |>.trans (by simp)
    have ha' : a ∈ photonsOver w (pre.length - 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        htake' ▸ h⟩
    exact hnas ((Finset.mem_filter.mp (hpre hn)).2 ha')

/-- After removing the soft momentum, every interior gap still has a hard photon. -/
theorem closed_hard_block {Z U : Finset Photon} (hZU : Disjoint Z U)
    {f : Fin (Z.card + 2 * U.card) → Photon} (hf : f ∈ halfWords Z U)
    {pre l r post : List Photon} {i : Photon} (hw : List.ofFn f = pre ++ (l ++ [i] ++ r) ++ post)
    {S : Finset Photon} (hh : ∀ a, (l ++ r).count a = 0 ∨ a ∈ U \ S ∧ (l ++ r).count a = 2)
    (hpre : pre ≠ [] → pre.length - 1 ∈ softGaps (wordPoints (List.ofFn f)) S)
    (hi : i ∈ S) (hn : ∀ e, pre.length ≤ e → e < pre.length + l.length + r.length →
      e ∉ softGaps (wordPoints (List.ofFn f)) S) : IsClosedWord (blockPhotons l r) (blockPoints
          .external l r) := by
  refine ⟨?_, ?_, by simp [blockPoints], List.ne_nil_of_mem (external_mem_blockPoints l r), ?_⟩
  · intro a
    simp only [block_count, reduceCtorEq, ite_false, add_zero]
    by_cases ha : a ∈ blockPhotons l r
    · simp [ha, (mem_blockPhotons_hard hh a ha).2]
    · simpa [ha] using List.count_eq_zero.mpr (fun h => ha (List.mem_toFinset.mpr h))
  · simp [blockPoints, List.count_append, List.count_eq_zero.mpr
      (by simp : Word.Point.external ∉ l.map Word.Point.photon),
      List.count_eq_zero.mpr (by simp : Word.Point.external ∉ r.map Word.Point.photon)]
  · intro e he
    rw [lineCount_blockPoints] at he
    let k := pre.length + e
    have hlo : pre.length ≤ k := by dsimp [k]; omega
    have hhi : k < pre.length + l.length + r.length := by dsimp [k]; omega
    have hg : k < lineCount (wordPoints (List.ofFn f)) :=
        by rw [wordPoints_eq_block _ _ _ _ _ _ hw]; simp [blockPoints, lineCount, k]; omega
    have hn' : ¬ photonsOver (wordPoints (List.ofFn f)) k ⊆ S := by
      intro h
      exact hn k hlo hhi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, h⟩)
    obtain ⟨a, ha, has⟩ := Finset.not_subset.mp hn'
    obtain ⟨heq, hsub⟩ := cover_inside_block hZU hf hw hh k hlo hhi hpre hi
    have haH : a ∈ blockPhotons l r := by
      by_contra h
      exact has (hsub (Finset.mem_sdiff.mpr ⟨ha, h⟩))
    have hk : k - pre.length = e := by dsimp [k]; omega
    rw [← hk, ← heq]
    exact ⟨a, Finset.mem_inter.mpr ⟨ha, haH⟩⟩

/-- The product of the aspect ratios of the integrated photons. -/
private def innerAspect {U : Finset Photon} (y : Samples D U) : ℝ :=
  ∏ i : U, aspect (scaledMomentum 1 (y i))

omit [NormedAlgebra ℂ A] in
private theorem mul_bound {a b : A} {p q : ℝ} (ha : ‖a‖ ≤ p) (hb : ‖b‖ ≤ q) :
    ‖a * b‖ ≤ p * q :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

omit [NormedAlgebra ℂ A] in
/-- A telescoping estimate for ordered products in a possibly noncommutative ring. -/
private theorem list_bounds {ι : Type} (l : List ι) (f g : ι → A)
    (w δ : ι → ℝ) {B : ℝ} (hunit : ‖(1 : A)‖ ≤ B)
    (hf : ∀ i, ‖f i‖ ≤ w i) (hg : ∀ i, ‖g i‖ ≤ w i)
    (hd : ∀ i, ‖f i - g i‖ ≤ w i * δ i) :
    ‖(l.map f).prod‖ ≤ B * (l.map w).prod ∧
    ‖(l.map g).prod‖ ≤ B * (l.map w).prod ∧
    ‖(l.map f).prod - (l.map g).prod‖ ≤ B * (l.map w).prod * (l.map δ).sum := by
  induction l with
  | nil => simp [hunit]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_bound (hf i) ih.1).trans_eq (by ring)
    · exact (mul_bound (hg i) ih.2.1).trans_eq (by ring)
    · have heq : f i * (l.map f).prod - g i * (l.map g).prod =
          (f i - g i) * (l.map f).prod + g i * ((l.map f).prod - (l.map g).prod) := by
        rw [sub_mul, mul_sub]
        abel
      rw [heq]
      exact ((norm_add_le _ _).trans
        (add_le_add (mul_bound (hd i) ih.1) (mul_bound (hg i) ih.2.2))).trans_eq
        (by ring)

/-- The norm of the matrix at an outer photon end, and one at the other points. -/
private def pointFactor (U : Finset Photon) (V : Photon → A) : Point 4 → ℝ
  | .photon i => if i ∈ U then 1 else ‖V i‖
  | _ => 1

omit [NormedAlgebra ℂ A] in
/-- Each outer photon contributes its norm exactly once. -/
private theorem point_prod (v : List (Point 4)) (U : Finset Photon) (V : Photon → A)
    (ho : ∀ i ∈ outerPhotons v U, v.count (.photon i) = 1) :
    (∏ i : Fin v.length, pointFactor U V (v.get i)) =
      ∏ i ∈ outerPhotons v U, ‖V i‖ := by
  rw [← List.prod_ofFn]
  change (List.ofFn (fun i : Fin v.length => pointFactor U V v[i.val])).prod = _
  rw [List.ofFn_getElem_eq_map, Finset.prod_list_map_count]
  have hsub : (outerPhotons v U).image Word.Point.photon ⊆ v.toFinset := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
  calc
    _ = ∏ p ∈ (outerPhotons v U).image Word.Point.photon, pointFactor U V p ^ v.count p := by
      symm
      apply Finset.prod_subset hsub
      intro p hp hpi
      cases p with
      | photon i =>
        have hi : i ∈ U := by
          by_contra hui
          exact hpi (Finset.mem_image.mpr
            ⟨i, Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, List.mem_toFinset.mp hp⟩, hui⟩, rfl⟩)
        simp [pointFactor, hi]
      | external | unit | transfer => simp [pointFactor]
    _ = _ := by
      rw [Finset.prod_image (fun i _ j _ hij => Word.Point.photon.inj hij)]
      apply Finset.prod_congr rfl
      intro i hi
      simp [pointFactor, (Finset.mem_sdiff.mp hi).2, ho i hi]

private theorem active_gaps (v : List (Point 4)) :
    (Finset.range v.length).filter (· < lineCount v) = Finset.range (lineCount v) := by
  have h : lineCount v ≤ v.length := Nat.sub_le _ _
  ext e
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem gap_prod (v : List (Point 4)) (f : ℕ → ℝ) :
    (∏ i : Fin v.length, if i.val < lineCount v then f i.val else 1) =
      ∏ e ∈ Finset.range (lineCount v), f e := by
  rw [Fin.prod_univ_eq_prod_range (fun e => if e < lineCount v then f e else 1) v.length,
    ← Finset.prod_filter, active_gaps]

private theorem gap_sum (v : List (Point 4)) (f : ℕ → ℝ) :
    (∑ i : Fin v.length, if i.val < lineCount v then f i.val else 0) =
      ∑ e ∈ Finset.range (lineCount v), f e := by
  rw [Fin.sum_univ_eq_sum_range (fun e => if e < lineCount v then f e else 0) v.length,
    ← Finset.sum_filter, active_gaps]

/-- A gamma matrix at an integrated photon, the matrix `V i` at an outer one, and one otherwise. -/
private def pointMatrix (T : LineAlgebra D A) (U : Finset Photon) (V : Photon → A) (r : U →
    Fin D) : Point 4 → A
  | .photon i => if hi : i ∈ U then T.gamma (r ⟨i, hi⟩) else V i
  | _ => 1

/-- A constant that is larger than the norms of the gamma matrices. -/
def matrixConstant (T : LineAlgebra D A) : ℝ :=
  256 + ‖(1 : A)‖ + ∑ μ, ‖T.gamma μ‖

omit [NeZero D] [NormedAlgebra ℂ A] in
/-- The constant is at least `256`. -/
theorem le_matrixConstant (T : LineAlgebra D A) : 256 ≤ matrixConstant T := by
  unfold matrixConstant
  linarith [norm_nonneg (1 : A), Finset.sum_nonneg (s :=
      Finset.univ) fun μ _ => norm_nonneg (T.gamma μ)]

omit [NeZero D] [NormedAlgebra ℂ A] in
private theorem matrix_constant_unit (T : LineAlgebra D A) : ‖(1 : A)‖ ≤ matrixConstant T := by
  unfold matrixConstant
  linarith [Finset.sum_nonneg (s := Finset.univ) fun μ _ => norm_nonneg (T.gamma μ)]

omit [NeZero D] [NormedAlgebra ℂ A] in
private theorem point_bound (T : LineAlgebra D A) (U : Finset Photon) (V : Photon → A) (r : U →
    Fin D)
    (p : Point 4) : ‖pointMatrix T U V r p‖ ≤ matrixConstant T * pointFactor U V p := by
  have hunit := matrix_constant_unit T
  have hB : 1 ≤ matrixConstant T := (by norm_num : (1 : ℝ) ≤ 256).trans
    (le_matrixConstant T)
  cases p with
  | photon i =>
    by_cases hi : i ∈ U
    · simp [pointMatrix, pointFactor, hi]
      have hg : ‖T.gamma (r ⟨i, hi⟩)‖ ≤ ∑ μ, ‖T.gamma μ‖ :=
        Finset.single_le_sum (fun μ _ => norm_nonneg (T.gamma μ)) (Finset.mem_univ _)
      unfold matrixConstant
      linarith [norm_nonneg (1 : A)]
    · simpa [pointMatrix, pointFactor, hi] using
        (le_mul_of_one_le_left (norm_nonneg (V i)) hB)
  | external | unit | transfer => simpa [pointMatrix, pointFactor] using hunit

omit [NeZero D] [NormedAlgebra ℂ A] in
/-- A bound for the matrix product of a word, and for the difference of two such products. -/
private theorem mats_bounds (T : LineAlgebra D A) (v : List (Point 4)) (U : Finset Photon) (V :
    Photon → A)
    (B : ℝ) (hB₀ : matrixConstant T ≤ B) (r : U → Fin D) (hv : v.length ≤ 9) (ho :
        ∀ i ∈ outerPhotons v U, v.count (.photon i) = 1)
    (S S' : ℕ → A) (d δ : ℕ → ℝ) (N : ℕ) {a : ℝ} (ha : 1 ≤ a)
    (hd : ∀ e < lineCount v, 0 ≤ d e) (hδ : ∀ e < lineCount v, 0 ≤ δ e)
    (hS : ∀ e < lineCount v, ‖S e‖ ≤ B * a ^ N * d e)
    (hS' : ∀ e < lineCount v, ‖S' e‖ ≤ B * a ^ N * d e)
    (hSS' : ∀ e < lineCount v, ‖S e - S' e‖ ≤ B * a ^ N * d e * δ e) :
    let G := pointMatrix T U V r
    let cap := B ^ 19 * a ^ (N * 9) * (∏ i ∈ outerPhotons v U, ‖V i‖) *
      ∏ e ∈ Finset.range (lineCount v), d e
    ‖Word.wordMatrix v S G‖ ≤ cap ∧
      ‖Word.wordMatrix v S G - Word.wordMatrix v S' G‖ ≤ cap * ∑ e ∈ Finset.range (lineCount v),
          δ e := by
  let G := pointMatrix T U V r
  let b := B ^ 2 * a ^ N
  let factor (F : ℕ → A) (i : Fin v.length) :=
    (if i.val < lineCount v then F i.val else 1) * G (v.get i)
  let w (i : Fin v.length) :=
    b * ((if i.val < lineCount v then d i.val else 1) * pointFactor U V (v.get i))
  let rate (i : Fin v.length) := if i.val < lineCount v then δ i.val else 0
  have hB : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 256).trans ((le_matrixConstant T).trans hB₀)
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ ha)
  have hpoint (p : Point 4) : ‖G p‖ ≤ B * pointFactor U V p := by
    exact (point_bound T U V r p).trans (mul_le_mul_of_nonneg_right hB₀
        (by cases p <;> simp [pointFactor]; split <;> positivity))
  have hfactor (F : ℕ → A) (hF : ∀ e < lineCount v, ‖F e‖ ≤ B * a ^ N * d e)
      (i : Fin v.length) : ‖factor F i‖ ≤ w i := by
    have hline : ‖(if i.val < lineCount v then F i.val else (1 : A))‖ ≤
        B * a ^ N * (if i.val < lineCount v then d i.val else 1) := by
      by_cases hi : i.val < lineCount v
      · simpa only [ite_eq_left hi] using hF i hi
      · simpa only [ite_eq_right hi, mul_one] using
          ((matrix_constant_unit T).trans hB₀).trans
            (le_mul_of_one_le_right (zero_le_one.trans hB) (one_le_pow₀ ha : 1 ≤ a ^ N))
    exact (mul_bound hline (hpoint (v.get i))).trans_eq (by
      dsimp only [b, w]
      ring)
  have hdiff (i : Fin v.length) : ‖factor S i - factor S' i‖ ≤ w i * rate i := by
    by_cases hi : i.val < lineCount v
    · simp only [factor, w, rate, ite_eq_left hi, ← sub_mul]
      exact (mul_bound (hSS' i hi) (hpoint (v.get i))).trans_eq (by
        dsimp only [b]
        ring)
    · simp [factor, rate, hi]
  have hprod : (∏ i : Fin v.length, w i) =
      b ^ v.length * (∏ i ∈ outerPhotons v U, ‖V i‖) * ∏ e ∈ Finset.range (lineCount v), d e := by
    simp only [w, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [gap_prod v d, point_prod v U V ho]
    ring
  have hscale : B * b ^ v.length ≤ B ^ 19 * a ^ (N * 9) := calc
    _ ≤ B * b ^ 9 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hv) (zero_le_one.trans hB)
    _ = _ := by dsimp only [b]; rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have hprod_bound : B * (∏ i : Fin v.length, w i) ≤
      B ^ 19 * a ^ (N * 9) * (∏ i ∈ outerPhotons v U, ‖V i‖) *
        ∏ e ∈ Finset.range (lineCount v), d e := calc
    _ = (B * b ^ v.length) * (∏ i ∈ outerPhotons v U, ‖V i‖) *
        ∏ e ∈ Finset.range (lineCount v), d e := by rw [hprod]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hscale (Finset.prod_nonneg fun i _ => norm_nonneg (V i)))
      (Finset.prod_nonneg fun e he => hd e (Finset.mem_range.mp he))
  obtain ⟨hfirst, _, hchange⟩ := list_bounds (List.finRange v.length).reverse
    (factor S) (factor S') w rate ((matrix_constant_unit T).trans hB₀)
    (hfactor S hS) (hfactor S' hS') hdiff
  simp only [List.map_reverse, ← List.ofFn_eq_map] at hfirst hchange
  rw [List.prod_reverse (List.ofFn w), List.prod_ofFn] at hfirst
  rw [List.prod_reverse (List.ofFn w), List.prod_ofFn, List.sum_reverse, List.sum_ofFn,
    gap_sum v δ] at hchange
  exact ⟨hfirst.trans hprod_bound, hchange.trans (mul_le_mul_of_nonneg_right hprod_bound
    (Finset.sum_nonneg fun e he => hδ e (Finset.mem_range.mp he)))⟩

omit [NormedAlgebra ℂ A] in
private theorem contract_bound (U : Finset Photon) (F : (U → Fin D) → A) (m : ℝ)
    (hF : ∀ r, ‖F r‖ ≤ m) : ‖∑ r, F r‖ ≤ (D : ℝ) ^ 4 * m := by
  have hm : 0 ≤ m := (norm_nonneg _).trans (hF (fun _ => 0))
  have hs : U.card ≤ 4 := by simpa using (Finset.card_le_univ U)
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  calc
    _ ≤ ∑ r, ‖F r‖ := norm_sum_le _ _
    _ ≤ ∑ _ : U → Fin D, m := Finset.sum_le_sum fun r _ => hF r
    _ = (D : ℝ) ^ U.card * m := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD hs) hm

private theorem dens_norm {t u : Times} (htime : t ∈ orth Photon) (hu : u ∈ unitScales)
    {U : Finset Photon} (y : Samples D U) :
    ‖∏ i : U, photonDensity ⟨u i, t i⟩ (y i)‖ =
      (∏ i ∈ U, u i ^ 2) * ∏ i : U, ‖photonDensity ⟨1, t i⟩ (y i)‖ := by
  rw [norm_prod]
  calc
    _ = ∏ i : U, u i ^ 2 * ‖photonDensity ⟨1, t i⟩ (y i)‖ := Finset.prod_congr rfl fun i _ =>
      (integrable_photonDensity_mul_aspect_pow D ⟨u i,
          t i⟩ (isAdmissible_photon htime hu i)).2.1 (y i)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_coe_sort U (fun i : Photon => u i ^ 2)]

/-- The density of one photon at scale one, times a power of its aspect ratio. -/
private def densityMoment (t : ℝ) (n : ℕ) (z : Fin D → ℝ) : ℝ :=
  ‖photonDensity ⟨1, t⟩ z‖ * aspect (scaledMomentum 1 z) ^ n

/-- The product of `densityMoment` over the integrated photons. -/
private def densityMomentProd (t : Times) (n : ℕ) {U : Finset Photon} (y : Samples D U) : ℝ :=
  ∏ i : U, densityMoment (t i) n (y i)

private theorem profile_eq (t : Times) (n : ℕ) {U : Finset Photon} (y : Samples D U) :
    densityMomentProd t n y = (∏ i : U, ‖photonDensity ⟨1, t i⟩ (y i)‖) * innerAspect y ^ n := by
  simp only [densityMomentProd, densityMoment, innerAspect, Finset.prod_mul_distrib,
      Finset.prod_pow]

private theorem moment_nonneg (s : ℝ) (n : ℕ) (z : Fin D → ℝ) :
    0 ≤ densityMoment s n z :=
  mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_aspect_scaled z)) n)

/-- The product of the densities and of the powers of the aspect ratios is integrable. -/
private theorem profile_integrable {t : Times} (htime : t ∈ orth Photon) (n : ℕ) (U :
    Finset Photon) :
    Integrable (densityMomentProd (D := D) t n (U := U)) :=
  Integrable.fintype_prod fun i : U =>
    (integrable_photonDensity_mul_aspect_pow D ⟨1, t i⟩ ⟨zero_lt_one, le_rfl,
        mem_orth.mp htime i⟩).2.2 n

/-- A constant that is larger than the integral of `densityMoment` for every photon. -/
private def momentConstant (D : ℕ) [NeZero D] (t : Times) (n : ℕ) : ℝ :=
  1 + ∑ i : Photon, ∫ z : Fin D → ℝ, densityMoment (t i) n z

private theorem moment_constant_one (t : Times) (n : ℕ) :
    1 ≤ momentConstant D t n := by
  unfold momentConstant
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    integral_nonneg fun z => moment_nonneg (t i) n z)

/-- The integral of this product is bounded uniformly in the set of integrated photons. -/
private theorem profile_integral (t : Times) (n : ℕ) (U : Finset Photon) :
    (∫ y : Samples D U, densityMomentProd t n y) ≤ momentConstant D t n ^ 4 := by
  let m (i : Photon) := ∫ z : Fin D → ℝ, densityMoment (t i) n z
  have hm (i : Photon) : 0 ≤ m i := integral_nonneg fun z => moment_nonneg (t i) n z
  have hc (i : Photon) : m i ≤ momentConstant D t n :=
    (Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hcard : U.card ≤ 4 := by simpa using (Finset.card_le_univ U)
  unfold densityMomentProd
  rw [integral_fintype_prod_volume_eq_prod (fun i : U => densityMoment (D := D) (t i) n)]
  calc
    _ ≤ ∏ _ : U, momentConstant D t n :=
      Finset.prod_le_prod₀ (fun i _ => hm i) (fun i _ => hc i)
    _ = momentConstant D t n ^ U.card := by simp
    _ ≤ _ := pow_le_pow_right₀ (moment_constant_one t n) hcard

private theorem integral_bound {X : Type*} [MeasureSpace X]
    {F : X → A} {w : X → ℝ} {B M : ℝ} (hw : Integrable w)
    (hM : (∫ y, w y) ≤ M) (hB : 0 ≤ B) (hF : ∀ y, ‖F y‖ ≤ B * w y) :
    ‖∫ y, F y‖ ≤ B * M := calc
  _ ≤ ∫ y, B * w y := norm_integral_le_of_norm_le (hw.const_mul B) (ae_of_all _ hF)
  _ = B * ∫ y, w y := integral_const_mul _ _
  _ ≤ _ := mul_le_mul_of_nonneg_left hM hB

/-- A gamma matrix at the photons of `U`, the matrix `V a` at the others, and one at the other
points. -/
def vertexOn (T : LineAlgebra D A) (U : Finset Photon) (V : Photon → A) (r : Polarizations D) :
    Point 4 → A
  | .photon a => if a ∈ U then T.gamma (r a) else V a
  | _ => 1

/-- The matrix product of a word with the lines `F` and the vertices `G`. -/
def wordEval (w : List (Point 4)) (F : MomentumSample D → ℕ → A) (G : Polarizations D → Point 4 →
    A) : SampleKernel D A :=
  fun z r => Word.wordMatrix w (F z) (G r)

omit [NormedAlgebra ℂ A] in
/-- The matrix product of a word is moderate if its lines are. -/
theorem isModerate_wordEval (w : List (Point 4)) (F : MomentumSample D → ℕ → A) (G :
    Polarizations D → Point 4 → A)
    (hF : ∀ e < lineCount w, IsModerate (fun z (_ : Polarizations D) => F z e)) :
        IsModerate (wordEval w F G) := by
  induction w generalizing F with
  | nil => exact isModerate_const (D := D) (fun _ => (1 : A))
  | cons p w ih =>
    cases w with
    | nil =>
      have h : wordEval [p] F G = fun z r => G r p :=
          by funext z r; simp [wordEval, Word.wordMatrix, List.ofFn_succ, lineCount]
      rw [h]
      exact isModerate_const (fun r => G r p)
    | cons q qs =>
      have hgap : lineCount (p :: q :: qs) = lineCount (q :: qs) + 1 := by simp [lineCount]
      have h : wordEval (p :: q :: qs) F G = fun z r =>
          wordEval (q :: qs) (fun z e => F z (e+1)) G z r * F z 0 * G r p := by
        funext z r
        apply wordMatrix_cons
      rw [h]
      exact isModerate_mul (isModerate_mul (ih (fun z e => F z (e+1)) (fun e he => hF (e+1)
          (by omega)))
        (hF 0 (by omega))) (isModerate_const (fun r => G r p))

omit [NeZero D] [NormedAlgebra ℂ A] in
/-- The matrix product of a word depends only on the photons on which its lines and vertices
depend. -/
theorem dependsOn_wordEval (w : List (Point 4)) (F : MomentumSample D → ℕ → A) (G :
    Polarizations D → Point 4 → A)
    (J : Finset Photon) (hF : ∀ e < lineCount w, DependsOn J (fun z (_ : Polarizations D) => F z e))
    (hG : ∀ p ∈ w, DependsOn J (fun _ r => G r p)) : DependsOn J (wordEval w F G) := by
  intro z r z' r' hz hr
  exact mats_congr_used (fun e he => hF e he z r z' r' hz hr) (fun p hp => hG p hp z r z' r' hz hr)

/-- The integral of a skeleton as an integral over its photons. -/
theorem contractPhotons_wordEval (T : LineAlgebra D A) (t u : Times) (x : MomentumSample D) (U :
    Finset Photon)
    (w : List (Point 4)) (L : ℕ → Momentum D → A) (V : Photon → A) :
    contractPhotons t u U (wordEval w (fun z e => L e (momenta u z (photonsOver w e))) (vertexOn T
        U V)) x 0 =
      skeletonIntegral T t u x U 0 w L V := by
  unfold contractPhotons skeletonIntegral skeletonIntegrand photonWeight
  apply integral_congr_ae
  filter_upwards [] with y
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simp only [wordEval, photonFlow, momenta, mergeSample, zero_add]
  apply mats_congr_used
  · intro _ _
    rfl
  · intro p _
    cases p with
    | photon a => by_cases ha : a ∈ U <;> simp [vertexOn, mergeSample, ha]
    | unit | transfer | external => rfl

private theorem aspect_merge {x : MomentumSample D} {Z U : Finset Photon} (h : Disjoint Z U) (y :
    Samples D U) :
    aspectProd (mergeSample U x y) (Z ∪ U) = aspectProd x Z * innerAspect y := by
  unfold aspectProd innerAspect
  rw [Finset.prod_union h]
  congr 1
  · exact Finset.prod_congr rfl fun a ha => by simp [mergeSample,
      fun hu => Finset.disjoint_left.mp h ha hu]
  · rw [← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl fun a _ => by simp [mergeSample, a.property]

omit [NormedAlgebra ℂ A] in
private theorem matrix_merge (T : LineAlgebra D A) (U : Finset Photon) (V : Photon → A) (r : U →
    Fin D) :
    vertexOn T U V (mergeSample U 0 r) = pointMatrix T U V r := by
  funext p
  cases p with
  | photon a => by_cases ha : a ∈ U <;> simp [vertexOn, mergeSample, pointMatrix, ha]
  | unit | transfer | external => rfl

/-- The bound of the difference of two matrix products after the integration, with all powers of
the scales. -/
theorem contract_difference (T : LineAlgebra D A) (t : Times) (ht₀ : t ∈ orth Photon)
    (B : ℝ) (hB : matrixConstant T ≤ B) (N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (S Z U : Finset Photon) (x : MomentumSample D) (τ : ℝ), τ ∈ Ioc (0 : ℝ) 1 → Disjoint Z U →
    ∀ f ∈ halfWords Z U, ∀ (V : Photon → A) (F F' : MomentumSample D → ℕ → A),
    let w := wordPoints (List.ofFn f)
    let u := softScales S τ
    (softGaps w S).card ≤ (Z ∩ S).card + 2 * (U ∩ S).card →
    (∀ z e, e < lineCount w →
      let cap := B * aspectProd z (Z ∪ U) ^ N * (1 / topScale u w e)
      ‖F z e‖ ≤ cap ∧ ‖F' z e‖ ≤ cap ∧ ‖F z e - F' z e‖ ≤ cap * τ) →
    IsModerate (wordEval w F (vertexOn T U V)) → IsModerate (wordEval w F' (vertexOn T U V)) →
    contractPhotons t u U (wordEval w F' (vertexOn T U V)) x 0 * T.shellProj = 0 →
    ‖contractPhotons t u U (wordEval w F (vertexOn T U V)) x 0 * T.shellProj‖ * ∏ a ∈ Z, u a ≤
      τ * C * aspectWeight Z x (N * 9) * ∏ a ∈ Z, ‖V a‖ := by
  let n := N * 9
  let M := momentConstant D t n
  let C : ℝ := 8 * (D : ℝ) ^ 4 * B ^ 19 * M ^ 4 * (1 + ‖T.shellProj‖)
  have hBp : 0 < B := (by norm_num : (0 : ℝ) < 256).trans_le ((le_matrixConstant T).trans hB)
  have hMp : 0 < M := zero_lt_one.trans_le (moment_constant_one t n)
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro S Z U x τ hτ hZU f hf V F F' w u hcount hcap hF hF' hzero
  let d (e : ℕ) : ℝ := 1 / topScale u w e
  let c0 : ℝ := 8 * (D : ℝ) ^ 4 * B ^ 19 * aspectWeight Z x n * (∏ a ∈ Z, ‖V a‖)
  let p0 : ℝ := (∏ a ∈ U, u a ^ 2) / τ ^ (softGaps w S).card
  let G := vertexOn T U V
  let g (y : Samples D U) := photonWeight t u U y • ∑ r : U → Fin D,
      wordEval w F G (mergeSample U x y) (mergeSample U 0 r)
  let g' (y : Samples D U) := photonWeight t u U y • ∑ r : U → Fin D,
      wordEval w F' G (mergeSample U x y) (mergeSample U 0 r)
  have hu : u ∈ unitScales := scales_inside hτ
  have htops : (∏ e ∈ Finset.range (lineCount w), topScale u w e) = τ ^ (softGaps w S).card :=
    prod_topScale hτ (halfWord_data hZU hf).2
  have hrec : (∏ e ∈ Finset.range (lineCount w), d e) = 1 / τ ^ (softGaps w S).card := by
    simp only [d, Finset.prod_div_distrib, Finset.prod_const_one, htops]
  have hthin (e : ℕ) (he : e < lineCount w) : 0 < topScale u w e := by
    rw [top_scales hτ he ((halfWord_data hZU hf).2 e he)]
    split <;> first | exact hτ.1 | exact zero_lt_one
  have hlength : w.length ≤ 9 := length_wordPoints_le hZU f
  have hgaps : lineCount w ≤ 8 := by unfold lineCount; omega
  have hmr (y : Samples D U) (r : U → Fin D) :
      ‖wordEval w F G (mergeSample U x y) (mergeSample U 0 r) - wordEval w F' G (mergeSample U x y)
          (mergeSample U 0 r)‖ ≤
        8 * B ^ 19 * (aspectProd (mergeSample U x y) (Z ∪ U)) ^ n * (∏ a ∈ Z, ‖V a‖) *
          (1 / τ ^ (softGaps w S).card) * τ := by
    let z := mergeSample U x y
    have hm := (mats_bounds T w U V B hB r hlength (halfWord_data hZU hf).1
      (F z) (F' z) d (fun _ => τ) N (one_le_aspectProd z (Z ∪ U))
      (fun e he => div_nonneg zero_le_one (hthin e he).le) (fun _ _ => hτ.1.le)
      (fun e he => (hcap z e he).1) (fun e he => (hcap z e he).2.1) (fun e he => (hcap z e
          he).2.2)).2
    change ‖Word.wordMatrix w (F z) (G (mergeSample U 0 r)) - Word.wordMatrix w (F' z) (G
        (mergeSample U 0 r))‖ ≤ _
    rw [show G (mergeSample U 0 r) = pointMatrix T U V r from matrix_merge T U V r]
    have hout : outerPhotons w U = Z := outerPhotons_wordPoints hZU hf
    rw [hout, hrec, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hm
    have hg' : (lineCount w : ℝ) ≤ 8 := by exact_mod_cast hgaps
    refine hm.trans ?_
    have hm' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg' hτ.1.le)
      (show 0 ≤ B ^ 19 * aspectProd z (Z ∪ U) ^ n * (∏ a ∈ Z,
          ‖V a‖) * (1 / τ ^ (softGaps w S).card) by
        have hz := zero_le_one.trans (one_le_aspectProd z (Z ∪ U))
        exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hBp.le _) (pow_nonneg hz _))
          (Finset.prod_nonneg fun a _ => norm_nonneg (V a))) (div_nonneg zero_le_one (pow_pos hτ.1
              _).le))
    convert hm' using 1
    ring
  have hdiff (y : Samples D U) : ‖g y - g' y‖ ≤ (τ * c0 * p0) * densityMomentProd t n y := by
    simp only [g, g', ← smul_sub, norm_smul, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (contract_bound U _ _ (hmr y)) (norm_nonneg _) |>.trans ?_
    rw [show ‖photonWeight t u U y‖ = _ from dens_norm ht₀ hu y,
      aspect_merge hZU y, mul_pow, profile_eq]
    simp only [c0, p0, aspectWeight, aspectProd]
    apply le_of_eq
    ring
  have hzero' : (∫ y, g' y) * T.shellProj = 0 := hzero
  have hgi : Integrable g := integrable_contractPhotons ht₀ hu hF U x 0
  have hgi' : Integrable g' := integrable_contractPhotons ht₀ hu hF' U x 0
  have hc0 : 0 ≤ c0 := by
    have hx : 0 ≤ aspectWeight Z x n := pow_nonneg (zero_le_one.trans (one_le_aspectProd x Z)) _
    dsimp [c0]; positivity
  have hp0 : 0 ≤ p0 := div_nonneg (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) (pow_pos hτ.1 _).le
  have hb := integral_bound (profile_integrable ht₀ n U)
    (profile_integral t n U) (mul_nonneg (mul_nonneg hτ.1.le hc0) hp0) hdiff
  have hpay : p0 * (∏ a ∈ Z, u a) ≤ 1 := by
    change ((∏ a ∈ U, u a ^ 2) / τ ^ (softGaps w S).card) * (∏ a ∈ Z, u a) ≤ 1
    have huZ (W : Finset Photon) : (∏ a ∈ W, u a) = τ ^ (W ∩ S).card := prod_softScales S W τ
    rw [div_mul_eq_mul_div, Finset.prod_pow, huZ, huZ,
      ← pow_mul, mul_comm _ (τ ^ (Z ∩ S).card), ← pow_add, Nat.mul_comm (U ∩ S).card 2]
    rw [div_le_one (pow_pos hτ.1 _)]
    exact pow_le_pow_of_le_one hτ.1.le hτ.2 hcount
  change ‖(∫ y, g y) * T.shellProj‖ * (∏ a ∈ Z, u a) ≤ _
  rw [← sub_zero ((∫ y, g y) * T.shellProj), ← hzero', ← sub_mul, ← integral_sub hgi hgi']
  have hprod : 0 ≤ ∏ a ∈ Z, u a := Finset.prod_nonneg fun a _ => (softScales_pos hτ.1 a).le
  calc
    _ ≤ ((τ * c0 * p0) * M ^ 4) * ‖T.shellProj‖ * (∏ a ∈ Z, u a) :=
      mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) hprod
    _ = (τ * c0 * M ^ 4 * ‖T.shellProj‖) * (p0 * ∏ a ∈ Z, u a) := by ring
    _ ≤ (τ * c0 * M ^ 4 * (1 + ‖T.shellProj‖)) * 1 := by
      have hn : 0 ≤ τ * c0 * M ^ 4 := mul_nonneg (mul_nonneg hτ.1.le hc0) (pow_nonneg hMp.le _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hn)
        hpay (mul_nonneg hp0 hprod) (mul_nonneg hn (add_nonneg zero_le_one (norm_nonneg _)))
    _ = _ := by dsimp only [C, c0, n]; ring

end

end

end QED.FourLoop.GroupV.SoftLimit
