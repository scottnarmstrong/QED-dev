/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.HalfWordTerms

/-!
# A half is the sum over its skeletons with strings in the gaps

It is enough to compare the terms in which the photons have their first ends in a fixed order, for
one pair of sets for each pair of numbers of photons. This is done by evaluation.

* `FormalWords.half_eq_sum_skeletons`: the sum over the half words with all powers of
  the mass is the sum over the skeletons with a string in each gap.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

namespace HalfWordSum

/-- The four photons. -/
private def allPhotons : List Photon := [0, 1, 2, 3]

/-- `allPhotons` is the list of all photons. -/
private theorem allPhotons_eq : allPhotons = List.finRange 4 :=
    by decide +kernel

/-- Membership in a list of photons, for a fast evaluation. -/
private def has (l : List Photon) (i : Photon) : Bool :=
  l.any fun j => Nat.beq i.val j.val

/-- `subsets` for a set that is given as a list. -/
private def listSubsets (X : List Photon) : List (List Photon) :=
  X.sublists

/-- `nonemptySubsets` for a set that is given as a list. -/
private def listNonemptySubsets (X : List Photon) : List (List Photon) :=
  (listSubsets X).filter fun U => !U.isEmpty

/-- The difference of two sets that are given as lists. -/
private def listDiff (X U : List Photon) : List Photon :=
  X.filter fun i => !has U i

/-- `arrange`, with the fast test of membership. -/
private def listArrange : ℕ → List Photon → List (List Photon)
  | 0, _ => [[]]
  | n + 1, pool =>
    (allPhotons.filter (has pool)).flatMap fun i =>
      (listArrange n (pool.erase i)).map (i :: ·)

/-- One more end of the photon `i`: its bit changes. -/
private def markBit (a : ℕ) (i : Photon) : ℕ :=
  a ^^^ (2 ^ i.val)

/-- The parities of the numbers of ends before each cut of a word, as bits, with the bits `a` at the
beginning. This is `List.scanl`, whose definition is not visible here for an evaluation. -/
private def cutBits : ℕ → List Photon → List ℕ
  | a, [] => [a]
  | a, i :: w => a :: cutBits (markBit a i) w

/-- `cutBits` is `List.scanl`. -/
private theorem cutBits_eq (a : ℕ) (w : List Photon) : cutBits a w = w.scanl markBit a := by
  induction w generalizing a with
  | nil => simp [cutBits]
  | cons i w ih => simp [cutBits, ih, List.scanl_cons]

/-- `hasOpenPhotons`, with the parities of the numbers of ends as bits. -/
private def listHasOpenPhotons (closed : Bool) (w : List Photon) : Bool :=
  ((cutBits 0 w).drop 1 |>.take (w.length - if closed then 1 else 0)).all
    fun a => !Nat.beq a 0

/-- The numbers of the list are different. -/
private def listDistinct : List ℕ → Bool
  | [] => true
  | a :: l => !(l.any (Nat.beq a)) && listDistinct l

/-- A word is a skeleton exactly if the parities at its cuts are all different. -/
private def listIsSkeleton (w : List Photon) : Bool :=
  listDistinct (cutBits 0 w)

/-- All words with one end of each photon of `Z` and two ends of each photon of `U`. -/
private def listArrangements (Z U : List Photon) : List (List Photon) :=
  let pool := Z ++ U ++ U
  listArrange pool.length pool

/-- `halves` for sets that are given as lists. -/
private def listHalves (Z U : List Photon) : List (List Photon) :=
  (listArrangements Z U).filter (listHasOpenPhotons false)

/-- `irreducibles` for a set that is given as a list. -/
private def listIrreducibles (U : List Photon) : List (List Photon) :=
  if U.isEmpty then [] else
    let pool := U ++ U
    (listArrange pool.length pool).filter (listHasOpenPhotons true)

/-- `massLabels` for a set that is given as a list. -/
private def listMassLabels : ℕ → List Photon → List (List (List Photon))
  | 0, X => if X.isEmpty then [[]] else []
  | n + 1, X => (listNonemptySubsets X).flatMap fun U =>
      (listMassLabels n (listDiff X U)).map (U :: ·)

/-- `parts` for a set that is given as a list. -/
private def listParts : ℕ → List Photon → List (List (List Photon))
  | 0, X => if X.isEmpty then [[]] else []
  | n + 1, X => (listSubsets X).flatMap fun U =>
      (listParts n (listDiff X U)).map (U :: ·)

/-- A term whose sets are given as lists. -/
private abbrev ListTerm := List (List Photon) × (List (Point 4))

/-- `decorate` for sets that are given as lists. -/
private def listDecorate (w : List Photon) (counts : List (List ℕ)) (labels :
    List (List (List Photon))) :
    List ListTerm :=
  if labels.isEmpty then [] else
    counts.flatMap fun l => labels.map fun L => (L, wordWithUnits w l)

/-- `mulTerms` for sets that are given as lists. -/
private def listMulTerms (xs ys : List ListTerm) :
    List ListTerm :=
  xs.flatMap fun x => ys.map fun y => (x.1 ++ y.1, x.2 ++ y.2)

/-- `selfEnergyTerms` for a set that is given as a list. -/
private def listSelfEnergyTerms (B : List Photon) : List ListTerm :=
  (listSubsets B).flatMap fun U =>
    let X := listDiff B U
    (listIrreducibles U).flatMap fun w =>
      (List.range 5).flatMap fun j =>
        listDecorate w (closedCounts w.length j)
            (listMassLabels j X)

/-- `stringTerms` for a set that is given as a list. -/
private def listStringTerms : ℕ → List Photon → List ListTerm
  | 0, B => if B.isEmpty then [([], [])] else []
  | n + 1, B => if B.isEmpty then [([], [])] else
      (listNonemptySubsets B).flatMap fun U =>
        listMulTerms (listStringTerms n (listDiff B U))
          (listSelfEnergyTerms U ++ [([U], [.unit])])

/-- The terms of a string. On one photon they are its two ends and one unit. -/
private def listInsertion (U : List Photon) : List ListTerm :=
  match U with
  | [i] => [([], [.photon i, .photon i]), ([[i]], [.unit])]
  | _ => listStringTerms U.length U

/-- `fillTerms` for sets that are given as lists. -/
private def listFillTerms : List Photon → List (List Photon) → List ListTerm
  | x :: w, U :: Us =>
    let tail := listFillTerms w Us
    let filled := if U.isEmpty then tail else listMulTerms (listInsertion
        U) tail
    filled.map fun t => (t.1, .photon x :: t.2)
  | _, _ => [([], [])]

/-- `halfTerms` for sets that are given as lists. -/
private def listHalfTerms (Z B : List Photon) : List ListTerm :=
  (listSubsets B).flatMap fun U =>
    let X := listDiff B U
    let halves := listHalves Z U
    if X.isEmpty then halves.map (fun w => ([], w.map Word.Point.photon)) else
      halves.flatMap fun w =>
        (List.range (X.length + 1)).flatMap fun j =>
          listDecorate w (counts w.length j) (listMassLabels j
              X)

/-- `skeletonTerms` for sets that are given as lists. -/
private def listSkeletonTerms (Z B : List Photon) : List ListTerm :=
  (listSubsets B).flatMap fun U =>
    let X := listDiff B U
    let halves := (listHalves Z U).filter listIsSkeleton
    if X.isEmpty then halves.map (fun w => ([], w.map Word.Point.photon)) else
      halves.flatMap fun w => (listParts w.length X).flatMap (listFillTerms
          w)

/-- `setDigit` for a set that is given as a list. -/
private def listSetDigit (L : List Photon) : ℕ :=
  8 + Nat.ofDigits 2 (allPhotons.map fun i => if has L i then 1 else 0)

/-- `termCode` for a term whose sets are given as lists. -/
private def listTermCode (t : ListTerm) : ℕ :=
  Nat.ofDigits 32 (t.2.map pointDigit ++ t.1.map listSetDigit)

/-- Removes a number from a list, if it is there. -/
private def eraseCode (x : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | y :: l => if Nat.beq x y then some l else (eraseCode x l).map (y :: ·)

/-- Two lists of numbers agree up to the order. -/
private def matchCodes : List ℕ → List ℕ → Bool
  | [], r => r.isEmpty
  | x :: l, r => match eraseCode x r with
    | none => false
    | some r' => matchCodes l r'

/-- Two lists of numbers agree up to the order. They are first divided by their residues modulo
`127`. -/
private def compareCodes : ℕ → List ℕ → List ℕ → Bool
  | 0, l, r => matchCodes l r
  | n + 1, l, r =>
    if l.isEmpty then r.isEmpty else
      let p (k : ℕ) := (k % 127).testBit n
      match l.partition p, r.partition p with
      | (l₁, l₂), (r₁, r₂) => compareCodes n l₁ r₁ && compareCodes n l₂ r₂

/-- The bit of a photon is the parity of the number of its ends. -/
private theorem testBit_foldl_markBit (w : List Photon) (i : Photon) (a : ℕ) :
    (w.foldl markBit a).testBit i.val =
      (a.testBit i.val ^^ decide (w.count i % 2 = 1)) := by
  induction w generalizing a with
  | nil => simp
  | cons j w ih =>
    rw [List.foldl_cons, ih, markBit, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h : j = i
    · subst j
      have hp : (w.count i + 1) % 2 = 1 ↔ ¬ w.count i % 2 = 1 := by omega
      have hd : decide ((w.count i + 1) % 2 = 1) = !decide (w.count i % 2 = 1) :=
        Bool.eq_iff_iff.mpr (by simpa using hp)
      rw [List.count_cons_self, hd]
      cases a.testBit i.val <;> cases (decide (w.count i % 2 = 1)) <;> simp
    · have hval : j.val ≠ i.val := fun he => h (Fin.ext he)
      simp [h, hval]

/-- The bits from the fifth on do not change. -/
private theorem testBit_foldl_markBit_of_le (w : List Photon) (k a : ℕ) (hk : 4 ≤ k) :
    (w.foldl markBit a).testBit k = a.testBit k := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih =>
    have hne : i.val ≠ k := by have := i.isLt; omega
    simp [List.foldl_cons, ih, markBit, hne]

/-- If each photon has at most two ends, the bits are not all zero exactly if some photon has one
end. -/
private theorem foldl_markBit_ne_zero_iff (w : List Photon) (h : ∀ i, w.count i ≤ 2) :
    w.foldl markBit 0 ≠ 0 ↔ ∃ i, w.count i = 1 := by
  constructor
  · intro hne
    by_contra hn
    push Not at hn
    apply hne
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 4
    · let i : Photon := ⟨k, hk⟩
      have hp : w.count i % 2 ≠ 1 := by have := h i; have := hn i; omega
      change (w.foldl markBit 0).testBit i.val = _
      simp [testBit_foldl_markBit, hp]
    · exact testBit_foldl_markBit_of_le w k 0 (by omega)
  · rintro ⟨i, hi⟩ he
    simpa [testBit_foldl_markBit, hi] using congrArg (fun a => a.testBit i.val) he

/-- The two tests of the gaps agree. -/
private theorem listHasOpenPhotons_eq (w : List Photon) (c : Bool) (h : ∀ i,
    w.count i ≤ 2) :
    listHasOpenPhotons c w = hasOpenPhotons c w := by
  apply Bool.eq_iff_iff.mpr
  let n := w.length - (if c then 1 else 0)
  let l := ((w.scanl markBit 0).drop 1).take n
  have hl : l.length = n := by simp [l, n]
  have hget (a : ℕ) (ha : a < l.length) : l[a] = (w.take (a + 1)).foldl markBit 0 := by
    simp [l]
  have ho (a : ℕ) : (w.take (a + 1)).foldl markBit 0 ≠ 0 ↔
      ∃ i, (w.take (a + 1)).count i = 1 :=
    foldl_markBit_ne_zero_iff _ fun i => ((List.take_sublist _ _).count_le i).trans (h
        i)
  simp only [listHasOpenPhotons, cutBits_eq, hasOpenPhotons, List.all_eq_true,
      Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, Nat.beq_eq, List.mem_range, List.any_eq_true, List.mem_finRange,
        true_and, beq_iff_eq]
  change (∀ a ∈ l, a ≠ 0) ↔ ∀ k < n, ∃ i, (w.take (k + 1)).count i = 1
  constructor
  · intro H k hk
    have hk' : k < l.length := hl.symm ▸ hk
    exact (ho k).mp (hget k hk' ▸ H _ (List.getElem_mem hk'))
  · intro H a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [hget k hk]
    exact (ho k).mpr (H k (hl ▸ hk))

/-- The bits at the beginning are added. -/
private theorem foldl_markBit (w : List Photon) (a : ℕ) :
    w.foldl markBit a = a ^^^ w.foldl markBit 0 := by
  induction w generalizing a with
  | nil => simp
  | cons i w ih =>
    simp only [List.foldl_cons, markBit]
    rw [ih (a ^^^ 2 ^ i.val), ih (0 ^^^ 2 ^ i.val), Nat.zero_xor, Nat.xor_assoc]

/-- The bits at two cuts are equal exactly if the piece between the cuts has the bits zero. -/
private theorem foldl_markBit_take_eq_iff (w : List Photon) (a b : ℕ) (hab : a ≤ b) :
    (w.take a).foldl markBit 0 = (w.take b).foldl markBit 0 ↔
      ((w.drop a).take (b - a)).foldl markBit 0 = 0 := by
  conv_lhs => rhs; rw [← Nat.add_sub_of_le hab, List.take_add, List.foldl_append,
      foldl_markBit]
  let x := (w.take a).foldl markBit 0
  let y := ((w.drop a).take (b - a)).foldl markBit 0
  change x = x ^^^ y ↔ y = 0
  constructor
  · intro h
    have he := congrArg (fun b => x ^^^ b) h
    simpa [← Nat.xor_assoc] using he.symm
  · intro hy
    rw [hy, Nat.xor_zero]

/-- The meaning of `listDistinct`. -/
private theorem listDistinct_iff (l : List ℕ) : listDistinct l = true ↔
    l.Nodup := by
  induction l with
  | nil => simp [listDistinct]
  | cons a l ih =>
    have ha : l.any (Nat.beq a) = true ↔ a ∈ l := by
      simp only [List.any_eq_true, Nat.beq_eq]
      simp
    simp only [listDistinct, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
        ne_eq,
      ha, ih, List.nodup_cons]

/-- A skeleton has an open photon over each gap. -/
private theorem listHasOpenPhotons_of_listIsSkeleton (w : List Photon) (h :
    listIsSkeleton w = true) :
    listHasOpenPhotons false w = true := by
  have hn := (listDistinct_iff _).mp h
  rw [cutBits_eq] at hn
  have header : w.scanl markBit 0 = 0 :: (w.scanl markBit 0).drop 1 := by
    cases w <;> simp [List.scanl_cons]
  have nozero : 0 ∉ (w.scanl markBit 0).drop 1 :=
    (List.nodup_cons.mp (header ▸ hn)).1
  simp only [listHasOpenPhotons, cutBits_eq, List.all_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, Nat.beq_eq]
  intro a ha he
  have hm := List.mem_of_mem_take ha
  rw [he] at hm
  exact nozero hm

/-- The skeletons among all words are the skeletons among the half words. -/
private theorem filter_listIsSkeleton (Z U : List Photon) :
    (listArrangements Z U).filter listIsSkeleton =
        (listHalves Z U).filter listIsSkeleton := by
  simp only [listHalves, List.filter_filter]
  apply List.filter_congr
  intro w _
  cases h : listIsSkeleton w
  · rfl
  · simp [listHasOpenPhotons_of_listIsSkeleton w h]

/-- A piece of a half word before the external vertex. -/
private theorem take_drop_append_external (w : List Photon) {a n : ℕ} (h : a +
    n ≤ w.length) :
    (((w.map Word.Point.photon ++ [Word.Point.external]).drop a).take n) =
        ((w.drop a).take n).map Word.Point.photon := by
  rw [List.drop_append_of_le_length (by simpa using (show a ≤ w.length by omega)), ← List.map_drop]
  rw [List.take_append_of_le_length (by simp; omega), ← List.map_take]

/-- A half word is a skeleton exactly if each piece of its photons has a photon with one end in it.
-/
private theorem isSkeleton_append_external_iff (w : List Photon) :
    IsSkeleton (w.map Word.Point.photon ++ [Word.Point.external]) ↔
      ∀ a b, a < b → b ≤ w.length → ∃ i, ((w.drop a).take (b - a)).count i = 1 := by
  have hinj : Function.Injective (Word.Point.photon : Photon → Point 4) :=
      fun _ _ h => Word.Point.photon.inj h
  constructor
  · intro H a b ha hb
    let v := w.map Word.Point.photon ++ [Word.Point.external]
    let p := (v.drop a).take (b - a)
    have hp : p = ((w.drop a).take (b - a)).map Word.Point.photon :=
      take_drop_append_external w (a := a) (n := b - a) (by omega)
    have hlen : p.length = b - a := by
      simp only [hp, List.length_map, List.length_take, List.length_drop]
      omega
    have hv : v = v.take a ++ p ++ (v.drop a).drop (b - a) := by
      rw [List.append_assoc]
      simp [p, List.take_append_drop]
    have ht := H _ _ p hv
      (fun e => by rw [e, List.length_nil] at hlen; omega)
      (fun e => by have h' := congrArg List.length e; simp [hlen] at h'; omega)
      (by rw [hp]; simp only [List.mem_map]; rintro ⟨i, _, he⟩; cases he)
    simpa only [hp, List.count_map_of_injective _ _ hinj] using ht
  · intro H a b p hv hp _ hprobe
    have hb : b ≠ [] := by
      intro he
      subst b
      have hlast : p.getLast? = some Word.Point.external := by
        simpa [List.getLast?_append, List.getLast?_eq_none_iff, hp] using
          congrArg List.getLast? hv.symm
      exact hprobe (List.mem_of_getLast? hlast)
    have hl := congrArg List.length hv
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hl
    have hpn := List.length_pos_iff.mpr hp
    have hbn := List.length_pos_iff.mpr hb
    have hfit : a.length + p.length ≤ w.length := by omega
    have hpiece : ((w.drop a.length).take p.length).map Word.Point.photon = p := by
      rw [← take_drop_append_external w hfit, hv, List.append_assoc, List.drop_left,
          List.take_left]
    obtain ⟨i, hi⟩ := H a.length (a.length + p.length) (by omega) hfit
    refine ⟨i, ?_⟩
    rw [← hpiece, List.count_map_of_injective _ _ hinj]
    simpa using hi

/-- `listIsSkeleton` is `IsSkeleton` for half words. -/
private theorem listIsSkeleton_iff (w : List Photon) (h : ∀ i, w.count i ≤ 2) :
    listIsSkeleton w = true ↔ IsSkeleton (w.map Word.Point.photon ++
        [Word.Point.external]) := by
  rw [listIsSkeleton, cutBits_eq, listDistinct_iff, List.nodup_iff_pairwise_ne,
    List.pairwise_iff_getElem, isSkeleton_append_external_iff]
  simp only [List.length_scanl, List.getElem_scanl, Nat.lt_succ_iff]
  have step (a b : ℕ) (hab : a < b) :
      (w.take a).foldl markBit 0 ≠ (w.take b).foldl markBit 0 ↔
        ∃ i, ((w.drop a).take (b - a)).count i = 1 := by
    rw [ne_eq, foldl_markBit_take_eq_iff w a b hab.le]
    exact foldl_markBit_ne_zero_iff _ fun i =>
      (((List.take_sublist _ _).trans (List.drop_sublist _ _)).count_le i).trans (h i)
  exact ⟨fun H a b hab hb => (step a b hab).mp (H a b (hab.le.trans hb) hb hab),
    fun H a b _ hb hab => (step a b hab).mpr (H a b hab hb)⟩

/-- `has` is the membership. -/
private theorem has_iff (X : List Photon) (i : Photon) : has X i = true ↔
    i ∈ X := by
  simp only [has, List.any_eq_true, Nat.beq_eq, ← Fin.ext_iff]
  simp

/-- `listDiff` is the difference of sets. -/
private theorem toFinset_listDiff (X U : List Photon) :
    (listDiff X U).toFinset = X.toFinset \ U.toFinset := by
  ext i
  simp [listDiff, Bool.eq_false_iff, has_iff]

/-- `listDiff` has no repetition. -/
private theorem nodup_listDiff {X : List Photon} (hX : X.Nodup) (U : List Photon) :
    (listDiff X U).Nodup := hX.filter _

/-- The lists in `listSubsets` have no repetition. -/
private theorem nodup_of_mem_listSubsets {X U : List Photon} (hX : X.Nodup)
    (hU : U ∈ listSubsets X) : U.Nodup := (List.mem_sublists.mp hU).nodup hX

/-- The lists in `listSubsets` are subsets. -/
private theorem subset_of_mem_listSubsets {X U : List Photon} (hU :
    U ∈ listSubsets X) :
    U.toFinset ⊆ X.toFinset := by
  intro i hi
  exact List.mem_toFinset.mpr ((List.mem_sublists.mp hU).subset (List.mem_toFinset.mp hi))

/-- A sublist of a list without repetition is found by its members. -/
private theorem filter_mem_of_sublist {X U : List Photon} (hU : List.Sublist U X) (hX :
    X.Nodup) :
    X.filter (fun i => decide (i ∈ U.toFinset)) = U := by
  induction hU with
  | slnil => rfl
  | @cons U X a h ih =>
    have hn := List.nodup_cons.mp hX
    have ha : a ∉ U := fun hi => hn.1 (h.subset hi)
    have hb : decide (a ∈ U.toFinset) = false := by simp [ha]
    simp only [List.filter_cons, hb, Bool.false_eq_true, ite_false, ih hn.2]
  | @cons_cons U X a h ih =>
    have hn := List.nodup_cons.mp hX
    have H : X.filter (fun i => decide (i ∈ (a :: U).toFinset)) =
        X.filter (fun i => decide (i ∈ U.toFinset)) := by
      apply List.filter_congr
      intro i hi
      have hia : i ≠ a := fun he => hn.1 (he ▸ hi)
      simp [hia]
    have hb : decide (a ∈ (a :: U).toFinset) = true := by simp
    simp only [List.filter_cons, hb, ite_true, H, ih hn.2]

/-- `listSubsets` and `subsets` agree up to the order. -/
private theorem listSubsets_perm (X : List Photon) (hX : X.Nodup) :
    ((listSubsets X).map List.toFinset).Perm (subsets X.toFinset) := by
  have hinj : ∀ U ∈ listSubsets X, ∀ V ∈ listSubsets X,
      List.toFinset U = V.toFinset → U = V := by
    intro U hU V hV he
    exact (filter_mem_of_sublist (List.mem_sublists.mp hU) hX).symm.trans
      (he.symm ▸ filter_mem_of_sublist (List.mem_sublists.mp hV) hX)
  refine (List.perm_ext_iff_of_nodup (hX.sublists.map_on hinj) (nodup_subsets _)).mpr ?_
  intro U
  simp only [List.mem_map, mem_subsets]
  constructor
  · rintro ⟨V, hV, rfl⟩
    exact subset_of_mem_listSubsets hV
  · intro hU
    let V := X.filter (fun i => decide (i ∈ U))
    refine ⟨V, List.mem_sublists.mpr List.filter_sublist, ?_⟩
    ext i
    simpa [V] using (show i ∈ X ∧ i ∈ U ↔ i ∈ U from
      ⟨And.right, fun hi => ⟨List.mem_toFinset.mp (hU hi), hi⟩⟩)

/-- `listNonemptySubsets` and `nonemptySubsets` agree up to the order. -/
private theorem listNonemptySubsets_perm (X : List Photon) (hX : X.Nodup) :
    ((listNonemptySubsets X).map List.toFinset).Perm (nonemptySubsets
        X.toFinset) := by
  apply map_filter_perm _ (listSubsets_perm X hX)
  intro U
  apply Bool.eq_iff_iff.mpr
  simp [Finset.nonempty_iff_ne_empty]

/-- `listArrange` is `arrange`. -/
private theorem listArrange_eq (n : ℕ) (pool : List Photon) :
    listArrange n pool = arrange n pool := by
  induction n generalizing pool with
  | zero => rfl
  | succ n ih =>
    have hb (i : Photon) : has pool i = decide (i ∈ pool) :=
      Bool.eq_iff_iff.mpr (by simp [has_iff])
    have eqPred : has pool = fun i => decide (i ∈ pool) := funext hb
    simp only [listArrange, arrange, allPhotons_eq, eqPred, ih]

/-- `arrange` depends on the order of the list only by the order of its words. -/
private theorem arrange_perm (pool q : List Photon) (hp : pool.Perm q) :
    (arrange pool.length pool).Perm (arrange q.length q) := by
  refine (List.perm_ext_iff_of_nodup (nodup_arrange _ _) (nodup_arrange _
      _)).mpr ?_
  intro w
  simp only [mem_arrange]
  exact ⟨fun hw => hw.trans hp, fun hw => hw.trans hp.symm⟩

/-- A list without repetition is `photonList` up to the order. -/
private theorem perm_photonList (X : List Photon) (hX : X.Nodup) :
    X.Perm (photonList X.toFinset) :=
  (List.perm_ext_iff_of_nodup hX (nodup_photonList _)).mpr (by simp)

/-- The list of the ends up to the order. -/
private theorem perm_ends (Z U : List Photon) (hZ : Z.Nodup) (hU : U.Nodup) :
    (Z ++ U ++ U).Perm (ends Z.toFinset U.toFinset) :=
  ((perm_photonList Z hZ).append (perm_photonList U hU)).append
      (perm_photonList U hU)

/-- A photon has at most two ends. -/
private theorem count_le_two_of_perm_ends {Z U : Finset Photon} (hd :
    Disjoint Z U) {w : List Photon}
    (hw : w.Perm (ends Z U)) (i : Photon) : w.count i ≤ 2 := by
  rw [hw.count_eq, count_ends]
  by_cases hZ : i ∈ Z
  · simp [hZ, show i ∉ U from fun hU => Finset.disjoint_left.mp hd hZ hU]
  · by_cases hu : i ∈ U <;> simp [hZ, hu]

/-- `listHalves` and `halves` agree up to the order. -/
private theorem listHalves_perm (Z U : List Photon) (hZ : Z.Nodup) (hU : U.Nodup)
    (hd : Disjoint Z.toFinset U.toFinset) :
    (listHalves Z U).Perm (halves Z.toFinset U.toFinset) := by
  have hp := perm_ends Z U hZ hU
  simp only [listHalves, listArrangements, halves,
      listArrange_eq]
  refine (List.Perm.of_eq (List.filter_congr ?_)).trans ((arrange_perm _ _ hp).filter _)
  intro w hw
  exact listHasOpenPhotons_eq w false
    (count_le_two_of_perm_ends hd ((mem_arrange _ _).mp hw |>.trans hp))

/-- `listIrreducibles` and `irreducibles` agree up to the order. -/
private theorem listIrreducibles_perm (U : List Photon) (hU : U.Nodup) :
    (listIrreducibles U).Perm (irreducibles U.toFinset) := by
  cases U with
  | nil => simp [listIrreducibles, irreducibles]
  | cons a U =>
    have hp : ((a :: U) ++ (a :: U)).Perm (ends ∅ (a :: U).toFinset) :=
      perm_ends [] (a :: U) List.nodup_nil hU
    simp only [listIrreducibles, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      irreducibles, List.toFinset_eq_empty_iff, List.cons_ne_nil,
          listArrange_eq]
    refine (List.Perm.of_eq (List.filter_congr ?_)).trans ((arrange_perm _ _ hp).filter
        _)
    intro w hw
    exact listHasOpenPhotons_eq w true
      (count_le_two_of_perm_ends (by simp) ((mem_arrange _ _).mp hw
          |>.trans hp))

/-- The skeletons of `listHalves` and `skeletonHalves` agree up to the order. -/
private theorem listSkeletonHalves_perm (Z U : List Photon) (hZ : Z.Nodup) (hU :
    U.Nodup)
    (hd : Disjoint Z.toFinset U.toFinset) :
    ((listHalves Z U).filter listIsSkeleton).Perm
      (skeletonHalves Z.toFinset U.toFinset) := by
  refine ((listHalves_perm Z U hZ hU hd).filter _).trans (List.Perm.of_eq
      (List.filter_congr ?_))
  intro w hw
  simp only [halves, List.mem_filter, mem_arrange] at hw
  have small := count_le_two_of_perm_ends hd hw.1
  exact Bool.eq_iff_iff.mpr ((listIsSkeleton_iff _ small).trans
      (skeletonTest_iff _).symm)

/-- `listMassLabels` and `massLabels` agree up to the order. -/
private theorem listMassLabels_perm (n : ℕ) (X : List Photon) (hX : X.Nodup) :
    ((listMassLabels n X).map (List.map List.toFinset)).Perm (massLabels n
        X.toFinset) := by
  induction n generalizing X with
  | zero => cases X <;> simp [listMassLabels, massLabels]
  | succ n ih =>
    simp only [listMassLabels, massLabels]
    refine map_flatMap_perm _ _ (listNonemptySubsets_perm X hX) fun U _ =>
        ?_
    simpa only [List.map_map, Function.comp_def, List.map_cons, toFinset_listDiff] using
      (ih _ (nodup_listDiff hX U)).map (U.toFinset :: ·)

/-- `listParts` and `parts` agree up to the order. -/
private theorem listParts_perm (n : ℕ) (X : List Photon) (hX : X.Nodup) :
    ((listParts n X).map (List.map List.toFinset)).Perm (parts n
        X.toFinset) := by
  induction n generalizing X with
  | zero => cases X <;> simp [listParts, parts]
  | succ n ih =>
    simp only [listParts, parts]
    refine map_flatMap_perm _ _ (listSubsets_perm X hX) fun U _ => ?_
    simpa only [List.map_map, Function.comp_def, List.map_cons, toFinset_listDiff] using
      (ih _ (nodup_listDiff hX U)).map (U.toFinset :: ·)

/-- A term whose sets are given as lists, as a term with sets. -/
private def toTerm (t : ListTerm) : Term :=
  (t.1.map List.toFinset, t.2)

/-- `listDecorate` and `decorate` agree up to the order. -/
private theorem listDecorate_perm (w : List Photon) (c : List (List ℕ))
    (l : List (List (List Photon))) (r : List (List (Finset Photon))) (h :
        (l.map (List.map List.toFinset)).Perm r) :
    ((listDecorate w c l).map toTerm).Perm (decorate w c r) :=
        by
  have he : l.isEmpty = r.isEmpty := by simpa only [List.isEmpty_map] using h.isEmpty_eq
  simp only [listDecorate, decorate, ← he]
  split
  · simp
  · rw [List.map_flatMap]
    apply List.Perm.flatMap_left
    intro k _
    simpa only [List.map_map, Function.comp_def, toTerm] using
      h.map (fun L => (L, wordWithUnits w k))

/-- `listMulTerms` and `mulTerms` agree up to the order. -/
private theorem listMulTerms_perm {xs ys : List ListTerm} {xs' ys' :
    List Term}
    (hx : (xs.map toTerm).Perm xs') (hy : (ys.map toTerm).Perm ys') :
    ((listMulTerms xs ys).map toTerm).Perm (mulTerms xs' ys')
        := by
  unfold listMulTerms mulTerms
  refine map_flatMap_perm _ _ hx fun x _ => ?_
  simpa only [List.map_map, Function.comp_def, toTerm, concat,
      List.map_append] using
    hy.map (concat (toTerm x))

/-- `listSelfEnergyTerms` and `selfEnergyTerms` agree up to the order. -/
private theorem listSelfEnergyTerms_perm (B : List Photon) (hB : B.Nodup) :
    ((listSelfEnergyTerms B).map toTerm).Perm (selfEnergyTerms
        B.toFinset) := by
  unfold listSelfEnergyTerms selfEnergyTerms
  refine map_flatMap_perm _ _ (listSubsets_perm B hB) fun U hU => ?_
  let X := listDiff B U
  have hX := nodup_listDiff hB U
  refine map_flatMap_perm id _
      (by simpa using listIrreducibles_perm U (nodup_of_mem_listSubsets hB
          hU))
    fun w _ => ?_
  rw [List.map_flatMap]
  apply List.Perm.flatMap_left
  intro j _
  exact listDecorate_perm w _ _ _
      (by rw [← toFinset_listDiff]; exact listMassLabels_perm j X hX)

/-- `listStringTerms` and `stringTerms` agree up to the order. -/
private theorem listStringTerms_perm (n : ℕ) (B : List Photon) (hB : B.Nodup) :
    ((listStringTerms n B).map toTerm).Perm (stringTerms n
        B.toFinset) := by
  induction n generalizing B with
  | zero => cases B <;> simp [listStringTerms, stringTerms,
      toTerm]
  | succ n ih =>
    cases B with
    | nil => simp [listStringTerms, stringTerms, toTerm]
    | cons a B =>
      simp only [listStringTerms, stringTerms, List.isEmpty_cons,
          Bool.false_eq_true,
        ite_false, List.toFinset_eq_empty_iff, List.cons_ne_nil]
      refine map_flatMap_perm _ _ (listNonemptySubsets_perm _ hB) fun U hU
          => ?_
      rw [← toFinset_listDiff]
      apply listMulTerms_perm (ih _ (nodup_listDiff hB U))
      have hU' := nodup_of_mem_listSubsets hB (List.mem_filter.mp hU).1
      simpa only [List.map_append, List.map_cons, List.map_nil, toTerm] using
        (listSelfEnergyTerms_perm U hU').append (List.Perm.refl [([U.toFinset],
            [Word.Point.unit])])

/-- `listInsertion` is `listStringTerms`. -/
private theorem listInsertion_eq (U : List Photon) :
    listInsertion U = listStringTerms U.length U := by
  have singleton : ∀ i : Photon, listInsertion [i] =
      listStringTerms 1 [i] := by decide +kernel
  rcases U with _ | ⟨i, _ | ⟨j, U⟩⟩
  · rfl
  · exact singleton i
  · rfl

/-- `listFillTerms` and `fillTerms` agree up to the order. -/
private theorem listFillTerms_perm (w : List Photon) (A : List (List Photon))
    (hA : ∀ U ∈ A, List.Nodup U) :
    ((listFillTerms w A).map toTerm).Perm (fillTerms w (A.map
        List.toFinset)) := by
  induction w generalizing A with
  | nil => cases A <;> simp [listFillTerms, fillTerms, toTerm]
  | cons i w ih =>
    cases A with
    | nil => simp [listFillTerms, fillTerms, toTerm]
    | cons U A =>
      have hu := hA U List.mem_cons_self
      have ht := ih A fun V hv => hA V (List.mem_cons_of_mem _ hv)
      have hs : ((listStringTerms U.length U).map toTerm).Perm
          (stringTerms U.toFinset.card U.toFinset) := by
        rw [List.toFinset_card_of_nodup hu]
        exact listStringTerms_perm U.length U hu
      have hf := listMulTerms_perm hs ht
      have hpre (ts : List Term) : mulTerms [([],
          [Word.Point.photon i])] ts =
          ts.map (fun t => (t.1, Word.Point.photon i :: t.2)) := by simp [mulTerms,
              concat]
      cases U with
      | nil =>
        simpa [listFillTerms, fillTerms, toTerm,
            stringTerms,
          mulTerms, concat, List.map_map, Function.comp_def] using
          ht.map (fun t => (t.1, Word.Point.photon i :: t.2))
      | cons a U =>
        simpa only [listFillTerms, List.isEmpty_cons, Bool.false_eq_true, ite_false,
            listInsertion_eq,
          List.map_cons, fillTerms, hpre, List.map_map, Function.comp_def,
              toTerm] using
          hf.map (fun t => (t.1, Word.Point.photon i :: t.2))

/-- Without units all numbers are zero. -/
private theorem counts_zero (n : ℕ) :
    counts n 0 = [List.replicate n 0] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [counts, ih, List.replicate_succ]

/-- Without units only the photons are left. -/
private theorem wordWithUnits_zero (w : List Photon) :
    wordWithUnits w (List.replicate w.length 0) = w.map Word.Point.photon := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [wordWithUnits, List.replicate_succ,
      wordWithUnits] at ih ⊢; exact ih

/-- Without photons for the mass there are no units. -/
private theorem decorate_empty (w : List Photon) :
    ((List.range ((∅ : Finset Photon).card + 1)).flatMap fun j =>
      decorate w (counts w.length j) (massLabels j ∅)) = [([],
          w.map Word.Point.photon)] := by
  simp [decorate, counts_zero, massLabels,
      wordWithUnits_zero]

/-- All parts of the empty set are empty. -/
private theorem parts_empty (n : ℕ) : parts n ∅ = [List.replicate n ∅] := by
  have h : subsets ∅ = [∅] := by decide +kernel
  induction n with
  | zero => simp [parts]
  | succ n ih => simp [parts, h, ih, List.replicate_succ]

/-- With empty sets in all gaps only the skeleton is left. -/
private theorem fillTerms_empty (w : List Photon) :
    fillTerms w (List.replicate w.length ∅) = [([], w.map Word.Point.photon)] := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp [List.replicate_succ, fillTerms, mulTerms, concat, ih,
        stringTerms]

/-- `listHalfTerms` and `halfTerms` agree up to the order. -/
private theorem listHalfTerms_perm (Z B : List Photon) (hZ : Z.Nodup) (hB : B.Nodup)
    (hd : Disjoint Z.toFinset B.toFinset) :
    ((listHalfTerms Z B).map toTerm).Perm (halfTerms Z.toFinset
        B.toFinset) := by
  unfold listHalfTerms halfTerms
  refine map_flatMap_perm _ _ (listSubsets_perm B hB) fun U hU => ?_
  let X := listDiff B U
  have hX := nodup_listDiff hB U
  have W := listHalves_perm Z U hZ (nodup_of_mem_listSubsets hB hU)
    (hd.mono_right (subset_of_mem_listSubsets hU))
  rw [← toFinset_listDiff]
  change (List.map toTerm (if X.isEmpty then _ else _)).Perm _
  split
  · have he : X = [] := List.isEmpty_iff.mp ‹X.isEmpty = true›
    have hx : (listDiff B U).toFinset = ∅ := by
      change X.toFinset = ∅
      rw [he, List.toFinset_nil]
    simp only [hx, decorate_empty, ← List.map_eq_flatMap, List.map_map,
      Function.comp_def, toTerm, List.map_nil]
    exact W.map _
  · refine map_flatMap_perm id _ (by simpa using W) fun w _ => ?_
    dsimp only [id]
    rw [List.toFinset_card_of_nodup hX, List.map_flatMap]
    apply List.Perm.flatMap_left
    intro j _
    exact listDecorate_perm w _ _ _ (listMassLabels_perm j X hX)

/-- The lists in `listParts` have no repetition. -/
private theorem nodup_of_mem_listParts (n : ℕ) (X : List Photon) (hX : X.Nodup)
    (A : List (List Photon)) (hA : A ∈ listParts n X) : ∀ U ∈ A, List.Nodup U := by
  induction n generalizing X A with
  | zero =>
    cases X <;> simp [listParts] at hA
    subst A
    simp
  | succ n ih =>
    simp only [listParts, List.mem_flatMap, List.mem_map] at hA
    obtain ⟨V, hV, A, hA, rfl⟩ := hA
    intro U hU
    rcases List.mem_cons.mp hU with rfl | hU
    · exact nodup_of_mem_listSubsets hX hV
    · exact ih _ (nodup_listDiff hX V) _ hA U hU

/-- `listSkeletonTerms` and `skeletonTerms` agree up to the order. -/
private theorem listSkeletonTerms_perm (Z B : List Photon) (hZ : Z.Nodup) (hB : B.Nodup)
    (hd : Disjoint Z.toFinset B.toFinset) :
    ((listSkeletonTerms Z B).map toTerm).Perm
      (skeletonTerms Z.toFinset B.toFinset) := by
  unfold listSkeletonTerms skeletonTerms
  refine map_flatMap_perm _ _ (listSubsets_perm B hB) fun U hU => ?_
  let X := listDiff B U
  have hX := nodup_listDiff hB U
  have W := listSkeletonHalves_perm Z U hZ (nodup_of_mem_listSubsets hB hU)
    (hd.mono_right (subset_of_mem_listSubsets hU))
  rw [← toFinset_listDiff]
  change (List.map toTerm (if X.isEmpty then _ else _)).Perm _
  split
  · have he : X = [] := List.isEmpty_iff.mp ‹X.isEmpty = true›
    have hx : (listDiff B U).toFinset = ∅ := by
      change X.toFinset = ∅
      rw [he, List.toFinset_nil]
    simp only [hx, parts_empty, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, fillTerms_empty, ← List.map_eq_flatMap, List.map_map,
          Function.comp_def,
      toTerm, List.map_nil]
    exact W.map _
  · refine map_flatMap_perm id _ (by simpa using W) fun w _ => ?_
    exact map_flatMap_perm _ _ (listParts_perm w.length X hX)
      (fun A hA => listFillTerms_perm w A (nodup_of_mem_listParts w.length
          X hX A hA))

/-- Reads one photon: it is the first of the photons of the list that have not yet occurred, or it
is not in the list. -/
private def orderStep (i : Photon) : List Photon → Option (List Photon)
  | [] => some []
  | j :: B => if Nat.beq i.val j.val then some B
    else if has B i then none else some (j :: B)

/-- The photons of the list occur in the word for the first time in the order of the list; the last
ones may be missing. -/
private def inOrder (B : List Photon) : List (Point 4) → Bool
  | [] => true
  | .photon i :: v => match orderStep i B with
    | none => false
    | some B' => inOrder B' v
  | _ :: v => inOrder B v

/-- The photons of `Z` and those of `B` occur for the first time in the order of these lists. -/
private def isInOrder (Z B : List Photon) (v : List (Point 4)) : Bool :=
  inOrder Z v && inOrder B v

/-- The words of `listArrange` in which the photons occur in the right order. -/
private def arrangeOrdered : ℕ → List Photon → List Photon → List Photon →
    List (List Photon)
  | 0, _, _, _ => [[]]
  | n + 1, pool, Z, B =>
    (allPhotons.filter (has pool)).flatMap fun i =>
      match orderStep i Z, orderStep i B with
      | some Z', some B' => (arrangeOrdered n (pool.erase i) Z' B').map (i :: ·)
      | _, _ => []

/-- The half words in which the photons occur in the right order. -/
private def orderedHalves (Z B U : List Photon) : List (List Photon) :=
  let pool := Z ++ U ++ U
  (arrangeOrdered pool.length pool Z B).filter (listHasOpenPhotons false)

/-- The words in the right order that satisfy a test, as terms without units. -/
private def orderedWords (Z B U : List Photon) (test : List Photon → Bool) :
    List ListTerm :=
  let pool := Z ++ U ++ U
  ((arrangeOrdered pool.length pool Z B).filter test).map (fun w => ([],
      w.map Word.Point.photon))

/-- All words with `j` units behind the photons of `w`. -/
private def wordsWithUnits : List Photon → ℕ → List (List (Point 4))
  | [], j => if j = 0 then [[]] else []
  | i :: w, 0 => [(i :: w).map Word.Point.photon]
  | i :: w, j + 1 => (List.range (j + 2)).flatMap fun k =>
      (wordsWithUnits w (j + 1 - k)).map (fun v => Word.Point.photon i ::
          List.replicate k Word.Point.unit ++ v)

/-- The terms of one half word with `j` units. -/
private def orderedDecorate (w : List Photon) (j : ℕ) (L : List (List (List Photon))) :
    List ListTerm :=
  if L.isEmpty then [] else
    (wordsWithUnits w j).flatMap fun v => L.map fun t => (t, v)

/-- The terms of a half in which the photons occur in the right order. -/
private def orderedHalfTerms (Z B : List Photon) : List ListTerm :=
  (listSubsets B).flatMap fun U =>
    let X := listDiff B U
    if X.isEmpty then orderedWords Z B U (listHasOpenPhotons false) else
      (orderedHalves Z B U).flatMap fun w =>
        (List.range (X.length + 1)).flatMap fun j =>
          orderedDecorate w j (listMassLabels j X)

/-- The terms of the skeletons with strings in which the photons occur in the right order. -/
private def orderedSkeletonTerms (Z B : List Photon) : List ListTerm :=
  (listSubsets B).flatMap fun U =>
    let X := listDiff B U
    if X.isEmpty then orderedWords Z B U listIsSkeleton else
      (((listArrangements Z U).filter listIsSkeleton).flatMap fun w =>
        (listParts w.length X).flatMap (listFillTerms w)).filter
        (fun t => isInOrder Z B t.2)

/-- The numbers of the terms, evaluated one after the other. -/
private def codes : List ListTerm → List ℕ
  | [] => []
  | t :: ts =>
    match listTermCode t with
    | 0 => 0 :: codes ts
    | n + 1 => (n + 1) :: codes ts

/-- `codes` is the list of the numbers. -/
private theorem codes_eq (ts : List ListTerm) :
    codes ts = ts.map listTermCode := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases h : listTermCode t <;> simp [codes, h, ih]

/-- The terms in the right order agree, up to their order in the list. -/
private def orderedCheck (Z B : List Photon) : Bool :=
  compareCodes 5 (codes (orderedHalfTerms Z B))
      (codes (orderedSkeletonTerms Z B))

/-- `arrangeOrdered` is a part of `listArrange`. -/
private theorem arrangeOrdered_eq (n : ℕ) (pool Z B : List Photon) :
    arrangeOrdered n pool Z B =
      (listArrange n pool).filter (fun w => isInOrder Z B (w.map
          Word.Point.photon)) := by
  induction n generalizing pool Z B with
  | zero => rfl
  | succ n ih =>
    simp only [arrangeOrdered, listArrange, List.filter_flatMap]
    congr 1
    funext i
    cases hZ : orderStep i Z <;> cases hB : orderStep i B <;>
      simp [hZ, hB, ih, List.filter_map, Function.comp_def, isInOrder,
          inOrder]

/-- `orderedWords` is a part of all words. -/
private theorem orderedWords_eq (Z B U : List Photon) (test : List Photon → Bool) :
    orderedWords Z B U test =
      (((listArrangements Z U).filter test).map (fun w => (([] : List (List Photon)),
          w.map Word.Point.photon))).filter
        (fun t => isInOrder Z B t.2) := by
  simp only [orderedWords, arrangeOrdered_eq, listArrangements,
    List.filter_map, List.filter_filter, Function.comp_def]
  congr 2
  funext w
  exact Bool.and_comm _ _

/-- Units do not change the order of the photons. -/
private theorem inOrder_replicate_append (S : List Photon) (n : ℕ) (v :
    List (Point 4)) :
    inOrder S (List.replicate n .unit ++ v) = inOrder S v := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.cons_append, inOrder] using ih

/-- Units behind the photons do not change their order. -/
private theorem inOrder_wordWithUnits (S w : List Photon) (c : List ℕ) (h : c.length =
    w.length) :
    inOrder S (wordWithUnits w c) =
        inOrder S (w.map Word.Point.photon) := by
  induction w generalizing S c with
  | nil => cases c <;> rfl
  | cons i w ih =>
    obtain ⟨a, c, rfl⟩ := List.exists_cons_of_length_eq_add_one h
    have h' : c.length = w.length := Nat.succ.inj h
    simp only [wordWithUnits, List.zipWith_cons_cons, List.flatten_cons,
        List.cons_append,
      inOrder, List.map_cons]
    cases he : orderStep i S with
    | none => rfl
    | some T => exact (inOrder_replicate_append T a (wordWithUnits w
        c)).trans (ih _ _ h')

/-- A filter that depends only on the first index can be applied before the expansion. -/
private theorem filter_flatMap_of_key {α β : Type*} (l : List α) (f : α → List β)
    (p : β → Bool) (q : α → Bool) (h : ∀ a b, b ∈ f a → p b = q a) :
    (l.flatMap f).filter p = (l.filter q).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hf : (f a).filter p = (f a).filter (fun _ => q a) :=
      List.filter_congr (h a)
    simp only [List.flatMap_cons, List.filter_append, List.filter_cons, hf, ih]
    cases q a <;> simp

/-- `orderedHalves` is a part of `listHalves`. -/
private theorem orderedHalves_eq (Z B U : List Photon) :
    orderedHalves Z B U =
      (listHalves Z U).filter (fun w => isInOrder Z B (w.map
          Word.Point.photon)) := by
  simp only [orderedHalves, arrangeOrdered_eq, listHalves,
      listArrangements, List.filter_filter]
  congr 1
  funext w
  exact Bool.and_comm _ _

/-- The words of `wordsWithUnits` come from `counts`. -/
private theorem wordsWithUnits_eq (w : List Photon) (j : ℕ) :
    wordsWithUnits w j = (counts w.length j).map (wordWithUnits
        w) := by
  induction w generalizing j with
  | nil => by_cases h : j = 0 <;> simp [wordsWithUnits, counts,
      wordWithUnits, h]
  | cons i w ih =>
    cases j with
    | zero =>
      have he := wordWithUnits_zero (i :: w)
      simp only [List.length_cons, List.map_cons] at he
      simp only [wordsWithUnits, List.length_cons, counts_zero,
          List.map_cons, List.map_nil, he]
    | succ j =>
      simp only [wordsWithUnits, List.length_cons, counts,
          List.map_flatMap, List.map_map,
        Function.comp_def, ih, wordWithUnits, List.zipWith_cons_cons,
            List.flatten_cons, List.cons_append]

/-- `orderedDecorate` is `listDecorate`. -/
private theorem orderedDecorate_eq (w : List Photon) (j : ℕ) (L :
    List (List (List Photon))) :
    orderedDecorate w j L = listDecorate w (counts w.length j)
        L := by
  simp only [orderedDecorate, listDecorate, wordsWithUnits_eq,
      List.flatMap_map]

/-- `orderedHalfTerms` is a part of `listHalfTerms`. -/
private theorem orderedHalfTerms_eq (Z B : List Photon) :
    orderedHalfTerms Z B =
    (listHalfTerms Z B).filter (fun t => isInOrder Z B t.2) := by
  simp only [orderedHalfTerms, listHalfTerms, List.filter_flatMap]
  congr 1
  funext U
  by_cases h : (listDiff B U).isEmpty = true
  · simp [h, orderedWords_eq, listHalves]
  · simp only [h, orderedHalves_eq, orderedDecorate_eq]
    symm
    apply filter_flatMap_of_key
    intro w t ht
    obtain ⟨j, _, ht⟩ := List.mem_flatMap.mp ht
    simp only [listDecorate] at ht
    split at ht
    · simp at ht
    · obtain ⟨l, hl, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨L, _, rfl⟩ := List.mem_map.mp ht
      have he := (mem_counts _ _ _).mp hl
      simp only [isInOrder, inOrder_wordWithUnits _ _ _ he.1]

/-- `orderedSkeletonTerms` is a part of `listSkeletonTerms`. -/
private theorem orderedSkeletonTerms_eq (Z B : List Photon) :
    orderedSkeletonTerms Z B =
    (listSkeletonTerms Z B).filter (fun t => isInOrder Z B t.2) := by
  simp only [orderedSkeletonTerms, listSkeletonTerms, List.filter_flatMap]
  congr 1
  funext U
  by_cases h : (listDiff B U).isEmpty = true <;>
    simp [h, orderedWords_eq, filter_listIsSkeleton, List.filter_flatMap]

/-- A photon that is not in the list changes nothing. -/
private theorem orderStep_of_notMem (S : List Photon) (i : Photon) (hi : i ∉ S) :
    orderStep i S = some S := by
  cases S with
  | nil => rfl
  | cons j S =>
    have h : i ≠ j ∧ i ∉ S := by simpa only [List.mem_cons, not_or] using hi
    have hval : i.val ≠ j.val := fun e => h.1 (Fin.ext e)
    simp [orderStep, Nat.beq_eq, hval, has_iff, h.2]

/-- Two permutations, one after the other. -/
private theorem mapPoint_trans (e f : Equiv.Perm Photon) (p : Point 4) :
    mapPoint (e.trans f) p = mapPoint f (mapPoint e p) :=
        by cases p <;> rfl

/-- For each word there is a permutation of the photons of `S` that brings them into the right
order. -/
private theorem exists_perm_inOrder (S : List Photon) (hS : S.Nodup) (v :
    List (Point 4)) :
    ∃ e : Equiv.Perm Photon, (∀ i ∉ S, e i = i) ∧ inOrder S (v.map (mapPoint
        e)) = true := by
  suffices H : ∀ n (v : List (Point 4)) (S : List Photon), v.length ≤ n → S.Nodup →
      ∃ e : Equiv.Perm Photon, (∀ i ∉ S, e i = i) ∧
          inOrder S (v.map (mapPoint e)) = true from
    H v.length v S le_rfl hS
  intro n
  induction n with
  | zero =>
    intro v S hv _
    have he : v = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hv)
    subst v
    exact ⟨Equiv.refl _, by simp, rfl⟩
  | succ n ih =>
    intro v S hl hs
    cases v with
    | nil => exact ⟨Equiv.refl _, by simp, rfl⟩
    | cons p v =>
      have hl' : v.length ≤ n := Nat.le_of_succ_le_succ hl
      cases p with
      | unit => exact ih v S hl' hs
      | external => exact ih v S hl' hs
      | transfer => exact ih v S hl' hs
      | photon i =>
        by_cases hi : i ∈ S
        · obtain ⟨j, S, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hi)
          have hj := List.nodup_cons.mp hs
          let s := Equiv.swap i j
          obtain ⟨e, hf, he⟩ := ih (v.map (mapPoint s)) S (by simpa using hl') hj.2
          refine ⟨s.trans e, ?_, ?_⟩
          · intro a ha
            have ha' : a ≠ j ∧ a ∉ S := by simpa only [List.mem_cons, not_or] using ha
            have hne : a ≠ i := fun eq => ha (eq.symm ▸ hi)
            change e (s a) = a
            rw [show s a = a from Equiv.swap_apply_of_ne_of_ne hne ha'.1]
            exact hf a ha'.2
          · have hm : v.map (mapPoint (s.trans e)) =
                  (v.map (mapPoint s)).map (mapPoint e) := by
                rw [List.map_map]
                exact List.map_congr_left (fun p _ => mapPoint_trans s e p)
            simpa only [List.map_cons, mapPoint, Equiv.trans_apply, s,
                Equiv.swap_apply_left,
              hf j hj.1, inOrder, orderStep, Nat.beq_refl, ite_true,
                  hm] using he
        · obtain ⟨e, hf, he⟩ := ih v S hl' hs
          refine ⟨e, hf, ?_⟩
          simpa only [List.map_cons, mapPoint, hf i hi, inOrder,
            orderStep_of_notMem S i hi] using he

/-- The photons that have not yet occurred belong to the list. -/
private theorem orderStep_subset {i : Photon} {S T : List Photon} (h :
    orderStep i S = some T) :
    T ⊆ S := by
  cases S with
  | nil => simpa [orderStep] using h
  | cons j S =>
    simp only [orderStep] at h
    split at h
    · cases h
      exact fun _ hi => List.mem_cons_of_mem _ hi
    · split at h
      · contradiction
      · cases h
        exact fun _ hi => hi

/-- A permutation that fixes the photons of the list does not change `orderStep`. -/
private theorem orderStep_of_fixed (e : Equiv.Perm Photon) (i : Photon) (S :
    List Photon)
    (h : ∀ a ∈ S, e a = a) : orderStep (e i) S = orderStep i S := by
  cases S with
  | nil => rfl
  | cons j S =>
    have heq (a : Photon) (ha : a ∈ j :: S) : (e i).val = a.val ↔ i.val = a.val := by
      rw [← Fin.ext_iff, ← Fin.ext_iff]
      exact ⟨fun he => e.injective (he.trans (h a ha).symm), fun he => he.symm ▸ h a ha⟩
    have hh : has S (e i) = has S i := by
      apply Bool.eq_iff_iff.mpr
      simp only [has, List.any_eq_true, Nat.beq_eq]
      exact exists_congr fun a => and_congr_right fun ha => heq a (List.mem_cons_of_mem _ ha)
    have hb : Nat.beq (e i).val j.val = Nat.beq i.val j.val :=
      Bool.eq_iff_iff.mpr (by simpa only [Nat.beq_eq] using heq j List.mem_cons_self)
    simp only [orderStep, hb, hh]

/-- A permutation that fixes the photons of the list does not change `inOrder`. -/
private theorem inOrder_of_fixed (e : Equiv.Perm Photon) (S : List Photon) (v :
    List (Point 4))
    (h : ∀ a ∈ S, e a = a) : inOrder S (v.map (mapPoint e)) =
        inOrder S v := by
  induction v generalizing S with
  | nil => rfl
  | cons p v ih =>
    cases p with
    | unit => exact ih S h
    | external => exact ih S h
    | transfer => exact ih S h
    | photon i =>
      simp only [List.map_cons, mapPoint, inOrder,
          orderStep_of_fixed e i S h]
      cases he : orderStep i S with
      | none => rfl
      | some T => exact ih T fun a ha => h a (orderStep_subset he ha)

/-- A permutation that fixes the photons of a set does not change the set. -/
private theorem mapSet_of_fixed (S : List Photon) (e : Equiv.Perm Photon) (h : ∀ a ∈ S,
    e a = a) :
    mapSet e S.toFinset = S.toFinset := by
  apply Finset.eq_of_subset_of_card_le _ (by simp [Equiv.finsetCongr_apply])
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  exact (h i (List.mem_toFinset.mp hi)).symm ▸ hi

/-- A permutation that fixes all photons outside a set does not change the set. -/
private theorem mapSet_of_fixed_outside (S : List Photon) (e : Equiv.Perm Photon)
    (h : ∀ a ∉ S, e a = a) : mapSet e S.toFinset = S.toFinset := by
  apply Finset.map_perm (σ := e)
  intro i hi
  apply List.mem_toFinset.mpr
  by_contra hn
  exact hi (h i hn)

/-- Two permutations of a set, one after the other. -/
private theorem mapSet_trans (e f : Equiv.Perm Photon) (X : Finset Photon) :
    mapSet (e.trans f) X = mapSet f (mapSet e X) := by
  simp only [Equiv.finsetCongr_apply, Finset.map_map]
  rfl

/-- For each word a permutation that keeps `Z` and `B` brings the photons into the right order. -/
private theorem exists_perm_isInOrder (Z B : List Photon) (hZ : Z.Nodup) (hB : B.Nodup)
    (hd : Disjoint Z.toFinset B.toFinset) (v : List (Point 4)) :
    ∃ e : Equiv.Perm Photon, mapSet e Z.toFinset = Z.toFinset ∧
      mapSet e B.toFinset = B.toFinset ∧
      isInOrder Z B (v.map (mapPoint e)) = true := by
  obtain ⟨e, he, h₁⟩ := exists_perm_inOrder Z hZ v
  obtain ⟨f, hf, h₂⟩ := exists_perm_inOrder B hB (v.map (mapPoint e))
  have heB (i : Photon) (hi : i ∈ B) : e i = i :=
    he i fun hz => Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr hi)
  have hfZ (i : Photon) (hi : i ∈ Z) : f i = i :=
    hf i fun hb => Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hb)
  refine ⟨e.trans f, ?_, ?_, ?_⟩
  · rw [mapSet_trans, mapSet_of_fixed_outside Z e he,
      mapSet_of_fixed Z f hfZ]
  · rw [mapSet_trans, mapSet_of_fixed B e heB,
      mapSet_of_fixed_outside B f hf]
  · rw [isInOrder, Bool.and_eq_true]
    rw [show v.map (mapPoint (e.trans f)) =
        (v.map (mapPoint e)).map (mapPoint f) by
      rw [List.map_map]
      exact List.map_congr_left (fun p _ => mapPoint_trans e f p)]
    exact ⟨(inOrder_of_fixed f Z _ hfZ).trans h₁, h₂⟩

/-- `mapTerm e` is injective. -/
private theorem mapTerm_injective (e : Equiv.Perm Photon) :
    Function.Injective (mapTerm e) := by
  intro t u h
  exact Prod.ext
    (List.map_injective_iff.mpr (mapSet e).injective (congrArg Prod.fst h))
    (List.map_injective_iff.mpr (mapPoint_injective e) (congrArg Prod.snd h))

/-- If the terms in the right order agree, all terms agree. -/
private theorem perm_of_perm_isInOrder (Z B : List Photon) (hZ : Z.Nodup) (hB : B.Nodup)
    (hd : Disjoint Z.toFinset B.toFinset)
    (hc : ((halfTerms Z.toFinset B.toFinset).filter (fun t => isInOrder Z B
        t.2)).Perm
      ((skeletonTerms Z.toFinset B.toFinset).filter (fun t => isInOrder Z B
          t.2))) :
    (halfTerms Z.toFinset B.toFinset).Perm (skeletonTerms Z.toFinset
        B.toFinset) := by
  apply List.perm_iff_count.mpr
  intro t
  obtain ⟨e, heZ, heB, h⟩ := exists_perm_isInOrder Z B hZ hB hd t.2
  let u := mapTerm e t
  have hu : isInOrder Z B u.2 = true := h
  have hcount (l : List Term) (hl : (l.map (mapTerm e)).Perm l) :
      l.count t = (l.filter (fun x => isInOrder Z B x.2)).count u := by
    rw [List.count_filter (p := fun x : Term => isInOrder Z B x.2) hu]
    exact (List.count_map_of_injective _ _ (mapTerm_injective e) t).symm.trans
        (hl.count_eq u)
  have hl := halfTerms_map e Z.toFinset B.toFinset
  have hr := skeletonTerms_map e Z.toFinset B.toFinset
  rw [heZ, heB] at hl hr
  exact (hcount _ hl).trans ((hc.count_eq u).trans (hcount _ hr).symm)

/-- `listTermCode` is `termCode`. -/
private theorem listTermCode_eq (t : ListTerm) :
    listTermCode t = termCode (toTerm t) := by
  have h (L : List Photon) (i : Photon) : has L i = decide (i ∈ L.toFinset) :=
    Bool.eq_iff_iff.mpr (by simp [has_iff])
  have hd : listSetDigit = fun L => setDigit L.toFinset := by
    funext L
    simp only [listSetDigit, setDigit, setBits,
        allPhotons_eq, h, decide_eq_true_eq]
  simp only [listTermCode, termCode, termDigits,
      toTerm, List.map_map,
    Function.comp_def, hd]

/-- The meaning of `eraseCode`. -/
private theorem perm_of_eraseCode (x : ℕ) (l r : List ℕ)
    (h : eraseCode x l = some r) : l.Perm (x :: r) := by
  induction l generalizing r with
  | nil => simp [eraseCode] at h
  | cons y l ih =>
    by_cases hy : x = y
    · subst y
      simp only [eraseCode, Nat.beq_refl, ite_true, Option.some.injEq] at h
      subst r
      exact List.Perm.refl _
    · have hb : Nat.beq x y = false := Bool.eq_false_iff.mpr (fun ht => hy (Nat.beq_eq.mp ht))
      simp only [eraseCode, hb, Bool.false_eq_true, ite_false] at h
      cases he : eraseCode x l with
      | none => simp [he] at h
      | some r' =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        subst r
        exact ((ih _ he).cons y).trans (List.Perm.swap _ _ _)

/-- The meaning of `matchCodes`. -/
private theorem perm_of_matchCodes (l r : List ℕ) (h : matchCodes l r =
    true) : l.Perm r := by
  induction l generalizing r with
  | nil => simpa [matchCodes] using h
  | cons x l ih =>
    cases he : eraseCode x r with
    | none => simp [matchCodes, he] at h
    | some r' =>
      exact ((ih _ (by simpa [matchCodes, he] using h)).cons x).trans
        (perm_of_eraseCode x r r' he).symm

/-- The meaning of `compareCodes`. -/
private theorem perm_of_compareCodes (n : ℕ) (l r : List ℕ)
    (h : compareCodes n l r = true) : l.Perm r := by
  induction n generalizing l r with
  | zero => exact perm_of_matchCodes l r h
  | succ n ih =>
    cases l with
    | nil => simpa [compareCodes] using h
    | cons a l =>
      let p (k : ℕ) := (k % 127).testBit n
      simp only [compareCodes, List.isEmpty_cons, Bool.false_eq_true, ite_false,
        List.partition_eq_filter_filter] at h
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      exact (List.filter_append_perm p (a :: l)).symm.trans
        (((ih _ _ h₁).append (ih _ _ h₂)).trans (List.filter_append_perm p r))

/-- If the test `orderedCheck` succeeds, the terms of the half and of its skeletons agree. -/
private theorem perm_of_orderedCheck (Z B : Finset Photon)
    (hd : Disjoint Z B) (h : orderedCheck (photonList Z)
        (photonList B) = true) :
    (halfTerms Z B).Perm (skeletonTerms Z B) := by
  let zl := photonList Z
  let bl := photonList B
  have hz : zl.toFinset = Z := toFinset_photonList _
  have hb : bl.toFinset = B := toFinset_photonList _
  have hZ := nodup_photonList Z
  have hB := nodup_photonList B
  have hd' : Disjoint zl.toFinset bl.toFinset := by simpa only [hz, hb] using hd
  have hL := (listHalfTerms_perm zl bl hZ hB hd').filter (fun t =>
      isInOrder zl bl t.2)
  have hR := (listSkeletonTerms_perm zl bl hZ hB hd').filter (fun t =>
      isInOrder zl bl t.2)
  simp only [List.filter_map, Function.comp_def, toTerm,
    ← orderedHalfTerms_eq, ← orderedSkeletonTerms_eq] at hL hR
  simp only [orderedCheck, codes_eq] at h
  have H := perm_of_compareCodes 5 _ _ h
  have H' : ((orderedHalfTerms zl bl).map toTerm).Perm
      ((orderedSkeletonTerms zl bl).map toTerm) :=
    (List.map_perm_map_iff termCode_injective).mp (by
      simpa only [List.map_map, Function.comp_def, funext listTermCode_eq] using H)
  have result := perm_of_perm_isInOrder zl bl hZ hB hd' (hL.symm.trans (H'.trans hR))
  simpa only [hz, hb] using result

/-- Two pairs of disjoint sets with the same numbers of photons differ by a permutation. -/
private theorem exists_perm_map_pair {Z₀ B₀ Z B : Finset Photon} (h₀ :
    Disjoint Z₀ B₀) (h : Disjoint Z B)
    (hz : Z₀.card = Z.card) (hb : B₀.card = B.card) :
    ∃ e : Equiv.Perm Photon, mapSet e Z₀ = Z ∧ mapSet e B₀ = B := by
  let e₀ := Equiv.Finset.disjUnionEquiv Z₀ B₀ h₀
  let e₁ := ((Z₀.equivOfCardEq hz).sumCongr (B₀.equivOfCardEq hb)).trans
    (Equiv.Finset.disjUnionEquiv Z B h)
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (fun x => (e₀ x).val) (fun x => (e₁ x).val)
    (Subtype.val_injective.comp e₀.injective) (Subtype.val_injective.comp e₁.injective)
  refine ⟨e, Finset.eq_of_subset_of_card_le ?_ (by simpa using hz.symm.le),
    Finset.eq_of_subset_of_card_le ?_ (by simpa using hb.symm.le)⟩
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    have he' := he (Sum.inl ⟨a, ha⟩)
    have ha' := ((Z₀.equivOfCardEq hz) ⟨a, ha⟩).property
    simp [e₀, e₁] at he'
    exact he'.symm ▸ ha'
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    have he' := he (Sum.inr ⟨a, ha⟩)
    have ha' := ((B₀.equivOfCardEq hb) ⟨a, ha⟩).property
    simp [e₀, e₁] at he'
    exact he'.symm ▸ ha'

/-- One pair of disjoint sets for each possible pair of numbers of photons. -/
private def pairs : List ((Finset Photon) × (Finset Photon)) :=
  [({0}, ∅), ({0}, {1}), ({0}, {1, 2}), ({0}, {1, 2, 3}),
    ({0, 1}, ∅), ({0, 1}, {2}), ({0, 1}, {2, 3}),
    ({0, 1, 2}, ∅), ({0, 1, 2}, {3}), ({0, 1, 2, 3}, ∅)]

/-- Each pair of disjoint sets has the numbers of photons of a pair in `pairs`. -/
private theorem exists_mem_pairs (Z B : Finset Photon) (hz : Z.Nonempty) (hd :
    Disjoint Z B) :
    ∃ p ∈ pairs, p.1.card = Z.card ∧ p.2.card = B.card ∧ Disjoint p.1 p.2 := by
  have htot : Z.card + B.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hd]
    simpa using Finset.card_le_univ (Z ∪ B)
  have h : ∀ z b : Fin 5, 0 < z.val → z.val + b.val ≤ 4 →
      pairs.any (fun p => Nat.beq p.1.card z.val && Nat.beq p.2.card b.val &&
        decide (Disjoint p.1 p.2)) = true := by decide +kernel
  simpa only [List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, and_assoc] using
    h ⟨Z.card, by omega⟩ ⟨B.card, by omega⟩ (Finset.card_pos.mpr hz) htot

/-- The test for one crossing photon and no side photon. -/
private theorem orderedCheck_one_zero :
    orderedCheck (photonList {0})
    (photonList ∅) = true := by decide +kernel

/-- The test for one crossing photon and one side photon. -/
private theorem orderedCheck_one_one : orderedCheck (photonList
    {0})
    (photonList {1}) = true := by decide +kernel

/-- The test for one crossing photon and two side photons. -/
private theorem orderedCheck_one_two : orderedCheck (photonList
    {0})
    (photonList {1, 2}) = true := by decide +kernel

/-- The test for one crossing photon and three side photons. -/
private theorem orderedCheck_one_three :
    orderedCheck (photonList {0})
    (photonList {1, 2, 3}) = true := by decide +kernel

/-- The test for two crossing photons and no side photon. -/
private theorem orderedCheck_two_zero :
    orderedCheck (photonList {0, 1})
    (photonList ∅) = true := by decide +kernel

/-- The test for two crossing photons and one side photon. -/
private theorem orderedCheck_two_one : orderedCheck (photonList
    {0, 1})
    (photonList {2}) = true := by decide +kernel

/-- The test for two crossing photons and two side photons. -/
private theorem orderedCheck_two_two : orderedCheck (photonList
    {0, 1})
    (photonList {2, 3}) = true := by decide +kernel

/-- The test for three crossing photons and no side photon. -/
private theorem orderedCheck_three_zero :
    orderedCheck (photonList {0, 1, 2})
    (photonList ∅) = true := by decide +kernel

/-- The test for three crossing photons and one side photon. -/
private theorem orderedCheck_three_one :
    orderedCheck (photonList {0, 1, 2})
    (photonList {3}) = true := by decide +kernel

/-- The test for four crossing photons. -/
private theorem orderedCheck_four_zero :
    orderedCheck (photonList {0, 1, 2, 3})
    (photonList ∅) = true := by decide +kernel

/-- The terms of a half and of its skeletons with strings agree. -/
private theorem perm_halfTerms_skeletonTerms (Z B : Finset Photon) (hZ :
    Z.Nonempty) (hd : Disjoint Z B) :
    (halfTerms Z B).Perm (skeletonTerms Z B) := by
  have checked : pairs.all (fun p => orderedCheck (photonList
      p.1) (photonList p.2)) = true := by
    simp only [pairs, List.all_cons, List.all_nil, Bool.true_and,
      orderedCheck_one_zero, orderedCheck_one_one,
          orderedCheck_one_two, orderedCheck_one_three,
              orderedCheck_two_zero,
      orderedCheck_two_one, orderedCheck_two_two,
          orderedCheck_three_zero, orderedCheck_three_one,
              orderedCheck_four_zero]
  obtain ⟨p, hp, hZc, hBc, hD⟩ := exists_mem_pairs Z B hZ hd
  obtain ⟨e, heZ, heB⟩ := exists_perm_map_pair hD hd hZc hBc
  have hc := perm_of_orderedCheck p.1 p.2 hD (List.all_eq_true.mp checked p hp)
  simpa only [heZ, heB] using perm_map e p.1 p.2 hc

end HalfWordSum

open scoped Classical in
/-- **Every half word is a skeleton with strings in its gaps.** -/
theorem FormalWords.half_eq_sum_skeletons (m : Series) (hm : m ∅ = 0) (Z B : Finset Photon)
    (hZ : Z.Nonempty) (hZB : Disjoint Z B) :
    FormalWords.half m Z B = ∑ U ∈ B.powerset,
      ∑ f ∈ halfWords Z U with IsSkeleton ((List.ofFn f).map Point.photon ++ [.external]),
        ∑ A ∈ gapFillings (Z.card + 2 * U.card) (B \ U),
          FormalWords.filled m (List.ofFn f) _ A := by
  rw [← HalfWordSum.eval_halfTerms m hm Z B hZB, ← HalfWordSum.eval_skeletonTerms m hm Z B hZB]
  exact ((HalfWordSum.perm_halfTerms_skeletonTerms Z B hZ hZB).map (HalfWordSum.evalTerm m)).sum_eq

end

end QED.FourLoop.GroupV.SoftLimit
