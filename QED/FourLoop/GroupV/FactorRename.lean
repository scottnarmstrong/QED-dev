/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.ReadingFactors

/-!
# New names for the photons of a factor

The value of a factor of the reading depends on the names of its photons only through their times
(`ReadingFactor.rename_spec`).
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

/-- A reading depends only on the amplitude at its listed frames. -/
private theorem applyReading_congr (d : ℝ) (k : ReadingKind)
    (f g : List (Factor ℝ) → Letter ℝ → Letter ℝ → ℝ)
    (h : ∀ x ∈ readingFrames k, f x.1 x.2.1 x.2.2 = g x.1 x.2.1 x.2.2) :
    applyReading d f k = applyReading d g k := by
  have eq (F : List (Factor ℝ)) (pr ki : Letter ℝ) (hx : (F, pr, ki) ∈ readingFrames k) :
      f F pr ki = g F pr ki := h (F, pr, ki) hx
  cases k with
  | rest | transfer => simp (disch := simp [readingFrames]) only [applyReading, eq]
  | charge => exact congrArg Neg.neg (eq [restFactor] (.vec 1) (.idx 1) (by simp [readingFrames]))
  | mass => exact eq [restFactor] (.idx 0) (.idx 1) (by simp [readingFrames])

/-- **A reading with new names of the photons** is the reading at the times with these names. -/
theorem readingValue_rename {n m : ℕ} (f : Fin n ↪ Fin m) (k : ReadingKind) (v : List (Point n))
    (hv : IsReadable k v) (d : ℝ) (t : Fin m → ℝ) :
    readingValue (v.map (Point.rename f)) k d t = readingValue v k d fun i => t (f i) := by
  unfold readingValue
  apply applyReading_congr
  intro x hx
  obtain ⟨hclosed, hnames⟩ := hasPairedIndices_of_mem_readingFrames k v hv x hx
  exact wordIntegral_rename f v hnames d t 1

/-- The set of photon names is mapped by the renaming permutation. -/
private theorem toFinset_map_perm (π : Equiv.Perm Photon) (w : List Photon) :
    (w.map π).toFinset = w.toFinset.map π.toEmbedding := by
  ext i
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]

/-- A proper word stays proper after an injective renaming. -/
private theorem isIrreducibleWord_map (π : Equiv.Perm Photon) {w : List Photon} (h :
    IsIrreducibleWord w.toFinset w) :
    IsIrreducibleWord (w.map π).toFinset (w.map π) := by
  rw [toFinset_map_perm π w]
  refine ⟨h.1.map, toFinset_map_perm π w, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    exact (List.count_map_of_injective w π π.injective a).trans (h.2.2.1 a ha)
  · intro j hj hlen
    rw [List.length_map] at hlen
    obtain ⟨i, hi, hc⟩ := h.2.2.2 j hj hlen
    refine ⟨π i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
    rw [← List.map_take, List.count_map_of_injective _ π π.injective, hc]

/-- Renaming preserves the word condition and all the bounds of a fine factor. -/
private theorem isProper_rename (π : Equiv.Perm Photon) (q : ReadingFactor) (h : q.IsProper) :
    (q.rename π).IsProper := by
  cases q with
  | mass w j => exact ⟨isIrreducibleWord_map π h.1, h.2⟩
  | vertex mag w p j k =>
    refine ⟨isIrreducibleWord_map π h.1, ?_⟩
    simpa only [List.length_map] using h.2

/-- A probe mark stays fixed while its neighbouring letters are renamed. -/
private theorem markedWord_map (f : Photon → Photon) (w : List Photon) (p : Option ℕ) :
    markedWord (w.map f) p = (markedWord w p).map (Option.map f) := by
  cases p <;> simp [markedWord, ← List.map_take, ← List.map_drop, Function.comp_def]

/-- Converting a marked letter to a point commutes with renaming. -/
private theorem rename_ofMark (f : Photon → Photon) (i : Option Photon) :
    Point.ofMark (i.map f) = Point.rename f (Point.ofMark i) := by
  cases i <;> rfl

/-- Inserting unit points commutes with renaming, with the same list order. -/
private theorem unitWords_map (f : Photon → Photon) (last : Bool) (v : List (Option Photon)) (n :
    ℕ) :
    unitWords last (v.map (Option.map f)) n =
        (unitWords last v n).map (List.map (Point.rename f)) := by
  induction v generalizing n with
  | nil => by_cases h : n = 0 <;> simp [unitWords, h]
  | cons a v ih =>
    simp only [List.map_cons, unitWords, List.isEmpty_map]
    split
    · split <;> simp [rename_ofMark]
    · simp [List.map_flatMap, List.map_map, Function.comp_def, rename_ofMark, ih, Point.rename]

/-- The spread across a probe is natural under renaming. -/
private theorem insertedWords_map (f : Photon → Photon) (v : List (Option Photon)) (p j k : ℕ) :
    insertedWords (v.map (Option.map f)) p j k =
        (insertedWords v p j k).map (List.map (Point.rename f)) := by
  unfold insertedWords
  simp only [List.length_map, ← List.map_take, ← List.map_drop]
  split
  · simp only [unitWords_map, List.flatMap_map, List.map_flatMap,
      List.map_map, Function.comp_def, List.map_append]
  · split <;> simp [unitWords_map]

/-- Renaming preserves the probe and cannot introduce one. -/
private theorem external_mem_map (f : Photon → Photon) (v : List (Point 4)) :
    Point.external ∈ v.map (Point.rename f) ↔ Point.external ∈ v := by
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hpt, he⟩
    cases p <;> simp_all [Point.rename]
  · intro hv
    exact ⟨.external, hv, rfl⟩

/-- Transfer-point positions and signs are preserved when the photons are renamed. -/
private theorem transferWords_map (f : Photon → Photon) (v : List (Point 4)) :
    transferWords (v.map (Point.rename f)) =
      (transferWords v).map (fun x => (x.1, x.2.1, x.2.2.map (Point.rename f))) := by
  simp only [transferWords, lineCount, List.length_map, List.map_map, Function.comp_def,
      ← List.map_take,
    external_mem_map, List.map_insertIdx, Point.rename]

/-- Renaming a factor maps the words of its cuts while preserving their coefficients. -/
private theorem words_rename (f : Photon → Photon) (q : ReadingFactor) :
    (q.rename f).words = q.words.map (fun x => (x.1, x.2.1, x.2.2.map (Point.rename f))) := by
  cases q with
  | mass w j =>
    simp [ReadingFactor.rename, ReadingFactor.words, markedWord_map, insertedWords_map,
        Function.comp_def]
  | vertex mag w p j k =>
    cases mag <;> simp [ReadingFactor.rename, ReadingFactor.words, markedWord_map,
        insertedWords_map, List.flatMap_map,
      List.map_flatMap, Function.comp_def, transferWords_map]

/-- The word of a renamed factor is its renamed word. -/
private theorem word_rename (f : Photon → Photon) (q : ReadingFactor) :
    (q.rename f).word = q.word.map f := by
  cases q <;> rfl

/-- Renamed fair cuts have the same sum with the photon times pulled back. -/
private theorem weightedSum_rename (π : Equiv.Perm Photon) (q : ReadingFactor) (hf : q.IsProper)
    (d : ℝ) (t : Times) : weightedSum (q.rename π).words d t = weightedSum q.words d fun i =>
        t (π i) := by
  rw [words_rename]
  unfold weightedSum
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have hs := readingValue_rename π.toEmbedding x.2.1 x.2.2 (ReadingFactor.isReadable_of_mem_words q
      hf x hx).1 d t
  exact congrArg (fun r => (x.1 : ℝ) * r) hs

/-- **A factor with new names of the photons**: its words are the words with the new names, and its
value is the value at the times with these names. -/
theorem ReadingFactor.rename_spec (π : Equiv.Perm Photon) (q : ReadingFactor) (hf : q.IsProper) :
    (q.rename π).IsProper ∧
      (q.rename π).words = q.words.map (fun x => (x.1, x.2.1, x.2.2.map (Point.rename π))) ∧
      ∀ d t, (q.rename π).val wickWords d t = q.val wickWords d fun i => t (π i) := by
  have hf' := isProper_rename π q hf
  refine ⟨hf', words_rename π q, fun d t => ?_⟩
  rw [ReadingFactor.val_eq_weightedSum (q.rename π) hf' d t,
      ReadingFactor.val_eq_weightedSum q hf d (fun i => t (π i)),
    weightedSum_rename π q hf d t, word_rename, toFinset_map_perm, Finset.prod_map]
  cases q with
  | mass => rfl
  | vertex mag => cases mag <;> rfl

end

end QED.FourLoop.GroupV.Word

end
