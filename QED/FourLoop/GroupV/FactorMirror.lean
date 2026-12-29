/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordReverse
public import QED.FourLoop.GroupV.ReadingFactors

/-!
# The mirror image of a factor

A self-energy or a vertex with its word read backwards has the same value
(`ReadingFactor.mirror_spec`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal
open QED.DimReg.F3cJet (insPow)
open QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

section Mirror

/-- All allocations of a given number of units to a fixed number of gaps. -/
private def unitWays : ℕ → ℕ → List (List ℕ)
  | 0, j => if j = 0 then [[]] else []
  | m + 1, j => (List.range (j + 1)).flatMap fun a => (unitWays m (j - a)).map (List.cons a)

/-- The allocation list contains exactly the lists of the specified size and sum. -/
private theorem mem_unitWays (m j : ℕ) (a : List ℕ) :
    a ∈ unitWays m j ↔ a.length = m ∧ a.sum = j := by
  induction m generalizing j a with
  | zero => cases a <;> simp [unitWays, eq_comm]
  | succ m ih =>
    cases a with
    | nil => simp [unitWays]
    | cons a l =>
      simp only [unitWays, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq, ih,
        List.length_cons, Nat.succ.injEq, List.sum_cons]
      constructor
      · rintro ⟨b, hb, c, ⟨hc, hsum⟩, rfl, rfl⟩
        exact ⟨hc, by omega⟩
      · rintro ⟨hl, hsum⟩
        exact ⟨a, by omega, l, ⟨hl, by omega⟩, rfl, rfl⟩

/-- Distinct choices of the first gap give disjoint parts of the allocation list. -/
private theorem unitWays_nodup (m j : ℕ) : (unitWays m j).Nodup := by
  induction m generalizing j with
  | zero => by_cases h : j = 0 <;> simp [unitWays, h]
  | succ m ih =>
    rw [unitWays, List.nodup_flatMap]
    refine ⟨fun a _ => (ih (j - a)).map (fun _ _ h => (List.cons.inj h).2),
      List.nodup_range.imp (fun {a b} hn x hx hy => ?_)⟩
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨l', _, h'⟩ := List.mem_map.mp hy
    exact hn (List.cons.inj h').1.symm

/-- Reading an allocation backwards permutes the allocations of the same size and sum. -/
private theorem unitWays_reverse (m j : ℕ) :
    ((unitWays m j).map List.reverse).Perm (unitWays m j) := by
  refine (List.perm_ext_iff_of_nodup ((unitWays_nodup m j).map List.reverse_injective)
    (unitWays_nodup m j)).mpr fun a => ?_
  constructor
  · rintro ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    simpa [mem_unitWays, List.sum_reverse] using (mem_unitWays m j b).mp hb
  · intro ha
    refine List.mem_map.mpr ⟨a.reverse, ?_, List.reverse_reverse _⟩
    simpa [mem_unitWays, List.sum_reverse] using (mem_unitWays m j a).mp ha

/-- Add each number of units after its corresponding point. -/
private def putUnits (v : List (Option Photon)) (a : List ℕ) : List (Point 4) :=
  (v.zipWith (fun x k => Point.ofMark x :: List.replicate k .unit) a).flatten

/-- Allocations with a free last gap give the list `unitWords false`. -/
private theorem unitWords_false_eq (v : List (Option Photon)) (j : ℕ) :
    unitWords false v j = (unitWays v.length j).map (putUnits v) := by
  induction v generalizing j with
  | nil => by_cases h : j = 0 <;> simp [unitWords, unitWays, putUnits, h]
  | cons x l ih =>
    simp only [unitWords, Bool.false_and, Bool.false_eq_true, ite_false, List.length_cons, unitWays,
      List.map_flatMap]
    congr 1
    funext a
    simp [ih, putUnits, List.map_map, Function.comp_def]

/-- A reserved final point adds no further units. -/
private theorem unitWords_true_append (v : List (Option Photon)) (x : Option Photon) (j : ℕ) :
    unitWords true (v ++ [x]) j = (unitWords false v j).map (· ++ [Point.ofMark x]) := by
  induction v generalizing j with
  | nil => by_cases h : j = 0 <;> simp [unitWords, h]
  | cons a v ih =>
    have hv : ¬ (v ++ [x]).isEmpty = true := by simp
    simp only [List.cons_append, unitWords, Bool.false_and, Bool.false_eq_true, ite_false,
      Bool.true_and, ite_eq_right hv, List.map_flatMap]
    congr 1
    funext m
    simp [ih, List.map_map, Function.comp_def, List.append_assoc]

/-- Blocks with matching lengths concatenate without shifting any allocation. -/
private theorem putUnits_append {l r : List (Option Photon)} {a b : List ℕ} (h : l.length =
    a.length) :
    putUnits (l ++ r) (a ++ b) = putUnits l a ++ putUnits r b := by
  simp [putUnits, List.zipWith_append h]

/-- A half-word reversed about a fixed point has its units before the corresponding points. -/
private theorem putUnits_reverse (x : Option Photon) (r : List (Option Photon)) (a : List ℕ)
    (h : r.length = a.length) (k : ℕ) :
    putUnits (x :: r.reverse) (a.reverse ++ [k]) =
      Point.ofMark x :: (putUnits r a).reverse ++ List.replicate k .unit := by
  induction r generalizing a k with
  | nil =>
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    simp [ha, putUnits]
  | cons y r ih =>
    cases a with
    | nil => simp at h
    | cons m a =>
      have ha : r.length = a.length := by simpa using h
      simp only [List.reverse_cons, List.append_assoc]
      rw [show x :: (r.reverse ++ [y]) = (x :: r.reverse) ++ [y] from rfl,
        ← List.append_assoc a.reverse [m] [k],
        putUnits_append (by simp [ha]), ih a ha]
      simp [putUnits, List.reverse_append, List.reverse_replicate, List.append_assoc]

/-- The last point of a decorated word is carried unchanged. -/
private theorem putUnits_snoc {v : List (Option Photon)} {a : List ℕ} (ha : v.length =
    a.length) (x : Option Photon) :
    putUnits (v ++ [x]) (a ++ [0]) = putUnits v a ++ [Point.ofMark x] := by
  rw [putUnits_append ha]
  rfl

/-- The gap allocations of a reflected half swap the final point for the initial one. -/
private theorem unitWords_reflect_half (x : Option Photon) (r : List (Option Photon)) (j : ℕ) :
    (unitWords true (x :: r.reverse) j).Perm
      ((unitWords false r j).map fun a => Point.ofMark x :: a.reverse) := by
  have hu : ∀ v : List (Option Photon), unitWords true v j =
      if v = [] then unitWords false v j else (unitWays (v.length - 1) j).map
        (fun a => putUnits v (a ++ [0])) := by
    intro v
    induction v using List.reverseRecOn with
    | nil => simp [unitWords]
    | append_singleton v y _ =>
      rw [unitWords_true_append, unitWords_false_eq]
      simp only [List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ite_false,
          List.length_append,
        List.length_singleton, Nat.add_sub_cancel, List.map_map]
      exact List.map_congr_left fun a ha =>
          (putUnits_snoc (mem_unitWays _ _ _ |>.mp ha).1.symm y).symm
  rw [hu (x :: r.reverse)]
  simp only [List.cons_ne_nil, ite_false, List.length_cons, List.length_reverse, Nat.add_sub_cancel]
  rw [unitWords_false_eq, List.map_map]
  refine ((unitWays_reverse r.length j).map (fun a => putUnits (x :: r.reverse) (a ++
      [0]))).symm.trans ?_
  rw [List.map_map]
  apply List.Perm.of_eq
  exact List.map_congr_left fun a ha => by
    simp [putUnits_reverse x r a (mem_unitWays _ _ _ |>.mp ha).1.symm]

/-- Reversing the input to `unitWords true` reverses all its words up to a permutation. -/
private theorem unitWords_true_reverse (v : List (Option Photon)) (j : ℕ) :
    (unitWords true v.reverse j).Perm ((unitWords true v j).map List.reverse) := by
  induction v using List.reverseRecOn with
  | nil => by_cases h : j = 0 <;> simp [unitWords, h]
  | append_singleton v x _ =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, unitWords_true_append]
    simpa only [List.map_map, Function.comp_def, List.reverse_append, List.reverse_singleton,
      List.singleton_append] using unitWords_reflect_half x v j

/-- The mass spreading rules are just the rules for units with the final point fixed. -/
private theorem insertedWords_mass_reverse (w : List Photon) (j : ℕ) :
    (insertedWords (markedWord w.reverse none) (markedWord w.reverse none).length j 0).Perm
      ((insertedWords (markedWord w none) (markedWord w none).length j 0).map List.reverse) := by
  simp only [markedWord, List.map_reverse, insertedWords, lt_self_iff_false, ite_false, ite_true]
  exact unitWords_true_reverse (w.map some) j

/-- Build a marked word from the incoming and outgoing halves, each stored from its outside end. -/
private def joinedWords (l r : List (Option Photon)) (j k : ℕ) : List (List (Point 4)) :=
  (unitWords false l j).flatMap fun a => (unitWords false r k).map fun b => a ++ [.external] ++
      b.reverse

/-- Splitting a marked word identifies the distributions on its two halves. -/
private theorem insertedWords_vertex (w : List Photon) (p j k : ℕ) (hpt : p ≤ w.length) :
    (insertedWords (markedWord w (some p)) p j k).Perm
      (joinedWords ((w.take p).map some) ((w.drop p).reverse.map some) j k) := by
  let l := (w.take p).map some
  let r := (w.drop p).reverse.map some
  have hl : l.length = p := by simp [l, Nat.min_eq_left hpt]
  have hm : markedWord w (some p) = l ++ none :: r.reverse := by simp [markedWord, l, r,
      List.map_reverse]
  rw [insertedWords, hm, ite_eq_left (by simp [hl])]
  conv_lhs => rw [← hl, List.take_left, List.drop_left]
  unfold joinedWords
  apply List.Perm.flatMap_left
  intro a _
  simpa only [List.map_map, Function.comp_def, Point.ofMark, List.append_assoc,
      List.singleton_append]
    using (unitWords_reflect_half (none : Option Photon) r k).map (a ++ ·)

/-- Choosing the right half first permutes the concatenated list of all choices. -/
private theorem flatMap_swap {α β γ : Type*} (a : List α) (b : List β) (f : α → β → γ) :
    (a.flatMap fun x => b.map (f x)).Perm (b.flatMap fun y => a.map (fun x => f x y)) := by
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.flatMap_cons, List.map_cons]
    exact (ih.append_left _).trans (List.map_append_flatMap_perm b _ _)

/-- Swapping the halves and their allocations reflects every marked spreading. -/
private theorem insertedWords_vertex_reverse (w : List Photon) (p j k : ℕ) (hpt : p ≤ w.length) :
    (insertedWords (markedWord w.reverse (some (w.length - p))) (w.length - p) k j).Perm
      ((insertedWords (markedWord w (some p)) p j k).map List.reverse) := by
  let l := (w.take p).map some
  let r := (w.drop p).reverse.map some
  have h₁ : w.reverse.take (w.length - p) = (w.drop p).reverse := by
    rw [List.take_reverse, show w.length - (w.length - p) = p by omega]
  have h₂ : (w.reverse.drop (w.length - p)).reverse = w.take p := by
    rw [List.drop_reverse, List.reverse_reverse, show w.length - (w.length - p) = p by omega]
  refine (insertedWords_vertex w.reverse _ k j (by simp)).trans ?_
  rw [h₁, h₂]
  refine (show (joinedWords r l k j).Perm ((joinedWords l r j k).map List.reverse) from ?_).trans
    ((insertedWords_vertex w p j k hpt).map List.reverse).symm
  unfold joinedWords
  simp only [List.map_flatMap, List.map_map, Function.comp_def, List.reverse_append,
    List.reverse_reverse, List.reverse_singleton, List.append_assoc]
  exact flatMap_swap _ _ _

/-- The reading of a reversed word changes sign precisely for a transfer reading. -/
private theorem readingValue_reverse {n : ℕ} {v : List (Point n)} {k : ReadingKind}
    (h : IsReadable k v) (d : ℝ) (t : Fin n → ℝ) :
    readingValue v.reverse k d t = (if k = .transfer then -1 else 1) * readingValue v k d t := by
  have ha (F : List (Factor ℝ)) (pr ki : Letter ℝ) (hm : (F, pr, ki) ∈ readingFrames k) :
      wordIntegral v d t 1 F pr ki = wordIntegral v.reverse d t 1 F.reverse pr ki :=
          (wordIntegral_reverse v F pr ki (hasPairedIndices_of_mem_readingFrames k v h _ hm).1 d t
              1).symm
  cases k with
  | charge =>
    simpa [readingValue,
        applyReading] using congrArg Neg.neg (ha [restFactor] (.vec 1) (.idx 1) (by simp
            [readingFrames])).symm
  | mass =>
    simpa [readingValue,
        applyReading] using (ha [restFactor] (.idx 0) (.idx 1) (by simp [readingFrames])).symm
  | rest | transfer =>
    simp (disch := simp [readingFrames]) only [readingValue, applyReading, ha, smul_eq_mul,
        List.reverse_cons,
      List.reverse_nil, List.cons_append, List.nil_append, reduceCtorEq, ite_true, ite_false]
    ring

/-- Splitting a list accounts for every occurrence of a given point. -/
private theorem count_take_add_count_drop {α : Type*} [BEq α] (v : List α) (a : α) (p : ℕ) :
    (v.take p).count a + (v.drop p).count a = v.count a := by
  simpa only [List.count_append] using congrArg (List.count a) (List.take_append_drop p v)

/-- A proper word stays proper because either side of a cut contains one end of a crossing photon.
-/
private theorem isIrreducibleWord_reverse (w : List Photon) (h : IsIrreducibleWord w.toFinset w) :
    IsIrreducibleWord w.reverse.toFinset w.reverse := by
  have ht : w.reverse.toFinset = w.toFinset := by ext i; simp
  refine ⟨by simpa [ht] using h.1, rfl, ?_, ?_⟩
  · intro i hi
    rw [List.count_reverse]
    exact h.2.2.1 i (ht ▸ hi)
  · intro j hj hj'
    rw [List.length_reverse] at hj'
    obtain ⟨i, hi, hpt⟩ := h.2.2.2 (w.length - j) (by omega) (by omega)
    refine ⟨i, ht.symm ▸ hi, ?_⟩
    rw [List.take_reverse, List.count_reverse]
    have hsum := count_take_add_count_drop w i (w.length - j)
    have htwo := h.2.2.1 i hi
    omega

/-- The mirror swaps the two unit counts and leaves the mark strictly inside the word. -/
private theorem isProper_mirror (q : ReadingFactor) (h : q.IsProper) : q.mirror.IsProper := by
  cases q with
  | mass w j => exact ⟨isIrreducibleWord_reverse w h.1, h.2⟩
  | vertex mag w p j k =>
    rcases h with ⟨hw, hpt, hp', hj, hk⟩
    exact ⟨isIrreducibleWord_reverse w hw, by omega, by simp; omega, hk, hj⟩

/-- Reflection changes an insertion position to the length minus that position. -/
private theorem reflected_position {n : ℕ} (v : List (Point n)) (e : Fin (lineCount v)) :
    (lineReverse v e).val + 1 = v.length - (e.val + 1) := by
  change lineCount v - (e.val + 1) + 1 = _
  have he := e.isLt
  simp only [lineCount] at he ⊢
  omega

/-- Reflecting an insertion reflects its position and reverses the original points. -/
private theorem reverse_insertIdx {α : Type*} (v : List α) (x : α) {p : ℕ}
    (h : p ≤ v.length) : (v.insertIdx p x).reverse = v.reverse.insertIdx (v.length - p) x := by
  rw [insertIdx_at_split v x h, insertIdx_at_split v.reverse x (by simp),
    List.take_reverse, List.drop_reverse, show v.length - (v.length - p) = p by omega]
  simp [List.reverse_append, List.append_assoc]

/-- The coefficient of a transfer is determined by its position relative to the probe. -/
private def transferWeight (v : List (Point 4)) (e : ℕ) : ℚ :=
  if Point.external ∈ v.take (e + 1) then 1 / 2 else -1 / 2

/-- With a single probe, the coefficient flips sign when the transfer goes to the opposite side. -/
private theorem transferWeight_reverse (v : List (Point 4)) (h : v.count .external = 1) (e :
    Fin (lineCount v)) :
    transferWeight v.reverse (lineReverse v e) = -transferWeight v e := by
  have he := e.isLt
  have hpos : v.length - (v.length - (e.val + 1)) = e.val + 1 := by
    simp only [lineCount] at he
    omega
  rw [transferWeight, transferWeight, reflected_position, List.take_reverse, hpos]
  simp only [List.mem_reverse]
  have hc := count_take_add_count_drop v Point.external (e.val + 1)
  by_cases hpt : Point.external ∈ v.take (e.val + 1)
  · have hh := List.count_pos_iff.mpr hpt
    have hn : Point.external ∉ v.drop (e.val + 1) := List.count_eq_zero.mp (by omega)
    norm_num [hpt, hn]
  · have hh := List.count_eq_zero_of_not_mem hpt
    have hn : Point.external ∈ v.drop (e.val + 1) := List.count_pos_iff.mp (by omega)
    norm_num [hpt, hn]

/-- Convert the gap list to a finite sum indexed by the gaps themselves. -/
private theorem weightedSum_transferWords (v : List (Point 4)) (d : ℝ) (t : Times) :
    weightedSum (transferWords v) d t = ∑ e : Fin (lineCount v), (transferWeight v e : ℝ) *
      readingValue (v.insertIdx (e.val + 1) .transfer) .transfer d t := by
  have hrange : List.range (lineCount v) = List.ofFn (fun e : Fin (lineCount v) => e.val) := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp
  rw [weightedSum, transferWords, hrange, List.map_map, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The opposite signs of the coefficient and the transfer reading cancel. -/
private theorem weightedSum_transferWords_reverse (v : List (Point 4))
    (hprobe : v.count .external = 1) (hfair : ∀ x ∈ transferWords v, IsReadable x.2.1 x.2.2) (d :
        ℝ) (t : Times) :
    weightedSum (transferWords v.reverse) d t = weightedSum (transferWords v) d t := by
  rw [weightedSum_transferWords, weightedSum_transferWords]
  symm
  refine Fintype.sum_equiv (lineReverse v) _ _ (fun e => ?_)
  have he := e.isLt
  have hpt : e.val + 1 ≤ v.length := by simp only [lineCount] at he; omega
  have hf : IsReadable .transfer (v.insertIdx (e.val + 1) .transfer) := hfair
    (transferWeight v e, .transfer, v.insertIdx (e.val + 1) .transfer)
    (List.mem_map.mpr ⟨e.val, List.mem_range.mpr e.isLt, rfl⟩)
  rw [transferWeight_reverse v hprobe, Rat.cast_neg, reflected_position,
      ← reverse_insertIdx v .transfer hpt,
    readingValue_reverse hf]
  simp

/-- A list permutation can pair each summand with the reading of its reflected word. -/
private theorem sum_reflected {l l' : List (List (Point 4))} (h : l'.Perm (l.map List.reverse))
    (f g : List (Point 4) → ℝ) (heq : ∀ v ∈ l, f v.reverse = g v) :
    (l'.map f).sum = (l.map g).sum := by
  rw [(h.map f).sum_eq, List.map_map]
  exact congrArg List.sum (List.map_congr_left heq)

/-- A list of mass, charge, or rest readings uses the same unit coefficients after reflection. -/
private theorem weightedSum_reverse_single {l l' : List (List (Point 4))}
    (h : l'.Perm (l.map List.reverse)) (k : ReadingKind) (hk : k ≠ .transfer) (hfair : ∀ v ∈ l,
        IsReadable k v)
    (d : ℝ) (t : Times) :
    weightedSum (l'.map (fun v => (1, k, v))) d t = weightedSum (l.map (fun v => (1, k, v))) d t :=
        by
  simp only [weightedSum, List.map_map]
  exact sum_reflected h _ _ (fun v hv => by simp [readingValue_reverse (hfair v hv), hk])

/-- The full reading is the sum of the readings of its lists of cuts. -/
private theorem weightedSum_flatMap {α : Type*} (l : List α) (f : α → List WeightedWord) (d :
    ℝ) (t : Times) :
    weightedSum (l.flatMap f) d t = (l.map fun x => weightedSum (f x) d t).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [weightedSum] using congrArg (weightedSum (f x) d t + ·) ih

/-- All the cuts of a fine piece contribute the same sum after reflection. -/
private theorem weightedSum_words_mirror (q : ReadingFactor) (hq : q.IsProper)
    (d : ℝ) (t : Times) : weightedSum q.mirror.words d t = weightedSum q.words d t := by
  cases q with
  | mass w j =>
    apply weightedSum_reverse_single (insertedWords_mass_reverse w j) .mass (by decide)
    intro v hv
    exact (ReadingFactor.isReadable_of_mem_words (.mass w j) hq (1, .mass, v) (List.mem_map.mpr ⟨v,
        hv, rfl⟩)).1
  | vertex mag w p j k =>
    have hpt : p ≤ w.length := hq.2.2.1.le
    have hperm := insertedWords_vertex_reverse w p j k hpt
    cases mag with
    | false =>
      apply weightedSum_reverse_single hperm .charge (by decide)
      intro v hv
      exact (ReadingFactor.isReadable_of_mem_words (.vertex false w p j k) hq (1, .charge,
          v) (List.mem_map.mpr ⟨v, hv, rfl⟩)).1
    | true =>
      simp only [ReadingFactor.mirror, ReadingFactor.words, weightedSum_flatMap]
      refine sum_reflected hperm _ _ (fun v hv => ?_)
      have hrest : IsReadable .rest v :=
          (ReadingFactor.isReadable_of_mem_words (.vertex true w p j k) hq (1, .rest, v)
        (List.mem_flatMap.mpr ⟨v, hv, List.mem_cons_self ..⟩)).1
      have hkick : ∀ x ∈ transferWords v, IsReadable x.2.1 x.2.2 := fun x hx =>
        (ReadingFactor.isReadable_of_mem_words (.vertex true w p j k) hq x
          (List.mem_flatMap.mpr ⟨v, hv, List.mem_cons_of_mem _ hx⟩)).1
      simp only [weightedSum, List.map_cons, List.sum_cons, Rat.cast_one, one_mul]
      change readingValue v.reverse .rest d t + weightedSum (transferWords v.reverse) d t =
        readingValue v .rest d t + weightedSum (transferWords v) d t
      rw [weightedSum_transferWords_reverse v hrest.external hkick d t, readingValue_reverse hrest]
      simp

/-- Reflection preserves the photon names of a piece. -/
private theorem word_toFinset_mirror (q : ReadingFactor) : q.mirror.word.toFinset =
    q.word.toFinset := by
  cases q <;> ext i <;> simp [ReadingFactor.mirror, ReadingFactor.word]

/-- The normalization depends only on the kind of piece, which is fixed by reflection. -/
private theorem unit_mirror (q : ReadingFactor) (d : ℝ) : q.mirror.unit d = q.unit d := by
  cases q with
  | mass => rfl
  | vertex mag => cases mag <;> rfl

/-- **The mirror image of a factor has the same value.** The sign of the transfer and the sign of
the
reading at first order in the transfer both change. -/
theorem ReadingFactor.mirror_spec (q : ReadingFactor) (hq : q.IsProper) :
    q.mirror.IsProper ∧ ∀ d t, q.mirror.val wickWords d t = q.val wickWords d t := by
  have hm := isProper_mirror q hq
  refine ⟨hm, fun d t => ?_⟩
  rw [ReadingFactor.val_eq_weightedSum _ hm d t, ReadingFactor.val_eq_weightedSum _ hq d t,
      word_toFinset_mirror, unit_mirror,
    weightedSum_words_mirror q hq]

end Mirror

end

end QED.FourLoop.GroupV.Word

end
