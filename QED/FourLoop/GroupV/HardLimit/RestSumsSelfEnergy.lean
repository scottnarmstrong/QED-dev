/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.FaceDefinitions
import QED.FourLoop.GroupV.HardLimit.SeriesLaws

/-!
# The self-energy as a sum over words

`subst_bareSelfEnergy_eq_restSum`: the self-energy of one side with the mass shift `m` is a sum over
words of points (`restSum` from the beginning). A word of points without external vertex is a word
of photons together with the numbers of unit points behind them (`Run`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The conditions for a word of a self-energy, as conditions for all its cuts. -/
private structure SelfWord (U : Finset Photon) (v : PhotonWord) : Prop where
  support : U.Nonempty
  count_ph : ∀ i, v.count (.photon i) = if i ∈ U then 2 else 0
  noExternal : Point.external ∉ v
  noTransfer : Point.transfer ∉ v
  open_prefix : ∀ p q : PhotonWord, v = p ++ q → p ≠ [] → q ≠ [] →
    ∃ i ∈ U, p.count (.photon i) = 1

/-- If no photon comes in, a photon is open after `u` exactly if it occurs once in `u`. -/
private theorem openAfter_nonempty (U : Finset Photon) (p : PhotonWord) :
    (openAfter ∅ U p).Nonempty ↔ ∃ i ∈ U, p.count (.photon i) = 1 := by
  simp [openAfter, Finset.Nonempty]

/-- These are the words from the beginning without external vertex and without transfer point. -/
private theorem isRestWord_self (c : Sides) (a : Side) (U : Finset Photon) (v : PhotonWord) :
    IsRestWord c a true ∅ false false U v ↔ SelfWord U v ∧ ∀ i ∈ U, c i = a := by
  simp only [IsRestWord, Finset.disjoint_empty_left, true_implies, Finset.notMem_empty,
    Bool.false_eq_true, ite_false,
    true_and, false_implies, implies_true, and_true, List.count_eq_zero,
    openAfter_nonempty]
  constructor
  · rintro ⟨hn, hc, hp, hk, ho, hcol⟩
    refine ⟨⟨hn, hc, hp, hk, ?_⟩, hcol⟩
    rintro p q rfl hp' hq'
    have hp0 := List.length_pos_iff.mpr hp'
    have hq0 := List.length_pos_iff.mpr hq'
    have hlt : p.length < (p ++ q).length := by simp [List.length_append, hq0]
    simpa only [List.take_left] using ho p.length hlt hp0
  · rintro ⟨h, hcol⟩
    refine ⟨h.support, h.count_ph, h.noExternal, h.noTransfer, ?_, hcol⟩
    intro n hn hn0
    apply h.open_prefix (v.take n) (v.drop n) (List.take_append_drop n v).symm
    · exact List.length_pos_iff.mp (by rwa [List.length_take, Nat.min_eq_left hn.le])
    · exact List.length_pos_iff.mp (by simpa using Nat.sub_pos_of_lt hn)

/-- A word of a self-energy has at least two points. -/
private theorem self_length_two {U : Finset Photon} {v : PhotonWord} (hv : SelfWord U v) :
    2 ≤ v.length := by
  obtain ⟨i, hi⟩ := hv.support
  simpa [hv.count_ph i, hi] using (List.count_le_length (l := v) (a := Point.photon i))

/-- The first point of a word of a self-energy is a photon point. -/
private theorem self_head {U : Finset Photon} {v : PhotonWord} (hv : SelfWord U v) :
    ∃ i, v.head? = some (Point.photon i) := by
  have hlen := self_length_two hv
  cases v with
  | nil => simp at hlen
  | cons x xs =>
    have hxs : xs ≠ [] := by
      rintro rfl
      simp at hlen
    obtain ⟨i, _, hi⟩ := hv.open_prefix [x] xs rfl (by simp) hxs
    cases x <;> simp_all

/-- The last point of a word of a self-energy is a photon point. -/
private theorem self_last {U : Finset Photon} {v : PhotonWord} (hv : SelfWord U v) :
    ∃ i, v.getLast? = some (Point.photon i) := by
  have hlen := self_length_two hv
  rcases List.eq_nil_or_concat v with rfl | ⟨p, x, hpx⟩
  · simp at hlen
  · rw [List.concat_eq_append] at hpx
    have hp : p ≠ [] := by
      rintro rfl
      simp [hpx] at hlen
    obtain ⟨i, hi, hcount⟩ := hv.open_prefix p [x] hpx hp (by simp)
    have hc := hv.count_ph i
    rw [hpx, List.count_append, hcount, ite_eq_left hi] at hc
    cases x <;> simp_all

/-- The photon of a photon point. -/
private def photonName : Point 4 → Option Photon
  | .photon i => some i
  | _ => none

/-- The photons of a word in their order; all other points are left out. -/
private def photons (v : PhotonWord) : List Photon := v.filterMap photonName

/-- A photon occurs in the list of the photons as often as in the word. -/
private theorem count_photons (v : PhotonWord) (i : Photon) :
    (photons v).count i = v.count (.photon i) := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [photons, photonName, List.filterMap_cons, List.count_cons, ← ih]

/-- A part at the beginning of a word that begins with a photon point has a photon. -/
private theorem photons_left {p q : PhotonWord} (hp : p ≠ [])
    (h : ∃ i, (p ++ q).head? = some (Point.photon i)) : photons p ≠ [] := by
  obtain ⟨i, hi⟩ := h
  rw [List.head?_append_of_ne_nil p hp] at hi
  intro hnil
  have hnone := (List.filterMap_eq_nil_iff.mp hnil) _ (List.mem_of_head? hi)
  simp [photonName] at hnone

/-- A part at the end of a word that ends with a photon point has a photon. -/
private theorem photons_right {p q : PhotonWord} (hq : q ≠ [])
    (h : ∃ i, (p ++ q).getLast? = some (Point.photon i)) : photons q ≠ [] := by
  obtain ⟨i, hi⟩ := h
  rw [List.getLast?_append_of_ne_nil p hq] at hi
  intro hnil
  have hnone := (List.filterMap_eq_nil_iff.mp hnil) _ (List.mem_of_getLast? hi)
  simp [photonName] at hnone

/-- In an irreducible word each photon of `U` occurs twice, and no other photon. -/
private theorem irreducible_counts {U : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord U w) (i : Photon) :
    w.count i = if i ∈ U then 2 else 0 := by
  by_cases hi : i ∈ U
  · exact (hw.2.2.1 i hi).trans (ite_eq_left hi).symm
  · rw [ite_eq_right hi]
    exact List.count_eq_zero_of_not_mem (by simpa [← List.mem_toFinset, hw.2.1] using hi)

/-- An irreducible word has two points for each photon. -/
private theorem irreducible_length {U : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord U w) :
    w.length = 2 * U.card := by
  have hp : w.Perm (U.toList ++ U.toList) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [irreducible_counts hw]
    by_cases hi : i ∈ U
    · have ht := List.count_eq_one_of_mem U.nodup_toList (Finset.mem_toList.mpr hi)
      simp [hi, ht]
    · have ht : i ∉ U.toList := by simpa using hi
      simp [hi, List.count_eq_zero_of_not_mem ht]
  simpa [two_mul] using hp.length_eq

/-- The photons of a word of a self-energy are an irreducible word. -/
private theorem irreducible_photons {U : Finset Photon} {v : PhotonWord} (hv : SelfWord U v) :
    IsIrreducibleWord U (photons v) := by
  refine ⟨hv.support, ?_, ?_, ?_⟩
  · ext i
    rw [List.mem_toFinset, ← List.count_pos_iff, count_photons, hv.count_ph]
    by_cases hi : i ∈ U <;> simp [hi]
  · intro i hi
    simp [count_photons, hv.count_ph, hi]
  · intro n hn hlt
    have hsplit : photons v = (photons v).take n ++ (photons v).drop n :=
      (List.take_append_drop n (photons v)).symm
    obtain ⟨p, q, hpq, hp, hq⟩ := List.filterMap_eq_append_iff.mp hsplit
    change photons p = _ at hp
    change photons q = _ at hq
    have hp' : p ≠ [] := by
      rintro rfl
      have hh := congrArg List.length hp
      change 0 = ((photons v).take n).length at hh
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)] at hh
      omega
    have hq' : q ≠ [] := by
      rintro rfl
      have hh := congrArg List.length hq
      change 0 = ((photons v).drop n).length at hh
      rw [List.length_drop] at hh
      omega
    obtain ⟨i, hi, hc⟩ := hv.open_prefix p q hpq hp' hq'
    exact ⟨i, hi, by rwa [← hp, count_photons]⟩

/-- If the photons are an irreducible word and the ends are photon points, the word is a word of a
self-energy. -/
private theorem self_of_irreducible {U : Finset Photon} {v : PhotonWord}
    (hw : IsIrreducibleWord U (photons v)) (hp : Point.external ∉ v) (hk : Point.transfer ∉ v)
    (hfirst : ∃ i, v.head? = some (Point.photon i))
    (hlast : ∃ i, v.getLast? = some (Point.photon i)) :
    SelfWord U v := by
  refine ⟨hw.1, fun i => (count_photons v i).symm.trans (irreducible_counts hw i), hp, hk, ?_⟩
  rintro p q rfl hp' hq'
  have hleft := List.length_pos_iff.mpr (photons_left hp' hfirst)
  have hright := List.length_pos_iff.mpr (photons_right hq' hlast)
  have hsplit : photons (p ++ q) = photons p ++ photons q := List.filterMap_append
  have hlt : (photons p).length < (photons (p ++ q)).length := by
    rw [hsplit, List.length_append]
    omega
  obtain ⟨i, hi, hc⟩ := hw.2.2.2 _ hleft hlt
  rw [hsplit, List.take_left, count_photons] at hc
  exact ⟨i, hi, hc⟩

/-- A photon together with the number of the unit points behind it. -/
private abbrev Run := Photon × ℕ

/-- The word of points with these photons and units. -/
private def ofRuns (g : List Run) : PhotonWord :=
  (g.map fun e => Point.photon e.1 :: List.replicate e.2 .unit).flatten

/-- The first photon with its units, then the others. -/
private theorem ofRuns_cons (e : Run) (g : List Run) :
    ofRuns (e :: g) = Point.photon e.1 :: (List.replicate e.2 .unit ++ ofRuns g) := by
  simp [ofRuns]

/-- The number of the units at the beginning, and the photons with their units. External vertices
and transfer points are left out. -/
private def readRuns : PhotonWord → ℕ × List Run
  | [] => (0, [])
  | .unit :: xs => ((readRuns xs).1 + 1, (readRuns xs).2)
  | .photon i :: xs => (0, (i, (readRuns xs).1) :: (readRuns xs).2)
  | .external :: xs | .transfer :: xs => readRuns xs

/-- More units at the beginning change only the first number. -/
private theorem readRuns_units (n : ℕ) (v : PhotonWord) :
    readRuns (List.replicate n .unit ++ v) = ((readRuns v).1 + n, (readRuns v).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, readRuns, ih, Nat.add_assoc]

/-- The photons and their numbers of units can be read from the word. -/
private theorem readRuns_ofRuns (g : List Run) : readRuns (ofRuns g) = (0, g) := by
  induction g with
  | nil => rfl
  | cons e g ih => simp [ofRuns_cons, readRuns, readRuns_units, ih]

/-- A word of photon and unit points is given by the units at the beginning and the photons with
their units. -/
private theorem readRuns_reconstruct (v : PhotonWord) (hp : Point.external ∉ v)
    (hk : Point.transfer ∉ v) :
    List.replicate (readRuns v).1 .unit ++ ofRuns (readRuns v).2 = v := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun h => hp (List.mem_cons_of_mem _ h))
      (fun h => hk (List.mem_cons_of_mem _ h))
    cases x with
    | photon i => simpa [readRuns, ofRuns_cons] using congrArg (List.cons (Point.photon i)) ht
    | unit =>
      simpa [readRuns, List.replicate_succ] using congrArg (List.cons Point.unit) ht
    | external => exact (hp (by simp)).elim
    | transfer => exact (hk (by simp)).elim

/-- If the word begins with a photon point, it is given by the photons with their units. -/
private theorem ofRuns_readRuns {U : Finset Photon} {v : PhotonWord} (hv : SelfWord U v) :
    ofRuns (readRuns v).2 = v := by
  have h := readRuns_reconstruct v hv.noExternal hv.noTransfer
  obtain ⟨i, hi⟩ := self_head hv
  cases v with
  | nil => simp at hi
  | cons x xs =>
    have hx : x = Point.photon i := Option.some.inj hi
    simpa [hx, readRuns] using h

/-- The photons of such a word. -/
private theorem photons_ofRuns (g : List Run) : photons (ofRuns g) = g.map Prod.fst := by
  have hunit (n : ℕ) : photons (List.replicate n Point.unit) = [] := by
    simp [photons, List.mem_replicate, photonName]
  induction g with
  | nil => rfl
  | cons e g ih =>
    rw [ofRuns_cons]
    change e.1 :: (List.replicate e.2 Point.unit ++ ofRuns g).filterMap photonName = _
    rw [List.filterMap_append]
    change e.1 :: (photons (List.replicate e.2 .unit) ++ photons (ofRuns g)) = _
    simp [hunit, ih]

/-- Such a word has no external vertex and no transfer point. -/
private theorem not_mem_ofRuns (g : List Run) :
    Point.external ∉ ofRuns g ∧ Point.transfer ∉ ofRuns g := by
  induction g with
  | nil => simp [ofRuns]
  | cons e g ih => simp [ofRuns_cons, List.mem_replicate, ih.1, ih.2]

/-- The number of the units in such a word. -/
private theorem count_ofRuns (g : List Run) :
    (ofRuns g).count .unit = (g.map Prod.snd).sum := by
  induction g with
  | nil => rfl
  | cons e g ih => simp [ofRuns_cons, List.count_append, ih]

/-- The number of the points in such a word. -/
private theorem length_ofRuns (g : List Run) :
    (ofRuns g).length = g.length + (ofRuns g).count .unit := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    simp [ofRuns_cons, List.count_append]
    omega

/-- The first point of such a word is a photon point. -/
private theorem ofRuns_head {g : List Run} (hg : g ≠ []) :
    ∃ i, (ofRuns g).head? = some (Point.photon i) := by
  cases g with
  | nil => contradiction
  | cons e g => exact ⟨e.1, by simp [ofRuns_cons]⟩

/-- The last point is a photon point exactly if the last number is zero. -/
private theorem ofRuns_last (g : List Run) :
    (ofRuns g).getLast? =
      g.getLast?.map (fun e => if e.2 = 0 then Point.photon e.1 else Point.unit) := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    cases g with
    | nil =>
      have heq : ofRuns [e] = [Point.photon e.1] ++ List.replicate e.2 Point.unit := by
        simp [ofRuns]
      rw [heq, List.getLast?_append, List.getLast?_replicate]
      by_cases he : e.2 = 0 <;> simp [he]
    | cons x xs =>
      rw [show ofRuns (e :: x :: xs) =
        (Point.photon e.1 :: List.replicate e.2 .unit) ++ ofRuns (x :: xs)
          from by simp [ofRuns_cons],
        List.getLast?_append_of_ne_nil _ (by simp [ofRuns_cons]), ih]
      rfl

/-- Without the external vertex the marked word has as many points as the word. -/
private theorem markedWord_length (w : List Photon) : (markedWord w none).length = w.length := by
  simp [markedWord]

/-- The photons of a word with the numbers `a` of the units. -/
private def runs (w : List Photon) (a : Fin (markedWord w none).length → Fin 5) : List Run :=
  List.ofFn fun i => (w.get (i.cast (markedWord_length w)), (a i).val)

/-- The word with its units in this form. -/
private theorem insertUnits_eq_ofRuns (w : List Photon)
    (a : Fin (markedWord w none).length → Fin 5) :
    insertUnits (markedWord w none) a = ofRuns (runs w a) := by
  have hget (i : Fin (markedWord w none).length) :
      Point.ofMark ((markedWord w none).get i) =
          Point.photon (w.get (i.cast (markedWord_length w))) := by
    exact congrArg Point.ofMark (List.getElem_map (some : Photon →
        Option Photon) (l := w) (i := i.val) (h := i.isLt))
  simp only [insertUnits, ofRuns, runs, List.map_ofFn, hget]
  rfl

/-- The photons are those of the word. -/
private theorem photons_runs (w : List Photon) (a : Fin (markedWord w none).length → Fin 5) :
    (runs w a).map Prod.fst = w := by
  simp only [runs, List.map_ofFn]
  rw [List.ofFn_congr (markedWord_length w)]
  simp

/-- The number of the units is the sum of the numbers `a`. -/
private theorem count_runs (w : List Photon) (a : Fin (markedWord w none).length → Fin 5) :
    (ofRuns (runs w a)).count .unit = ∑ i, (a i).val := by
  simp [count_ofRuns, runs, List.map_ofFn, Function.comp_def, List.sum_ofFn]

/-- The last point of such a word is a photon point exactly if the last number is zero. -/
private theorem ofRuns_ofFn_last {n : ℕ} (f : Fin n → Run) (hn : 0 < n) :
    (∃ i, (ofRuns (List.ofFn f)).getLast? = some (Point.photon i)) ↔
      ∀ k, k.val + 1 = n → (f k).2 = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [ofRuns_last, List.ofFn_succ_last]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some]
    have hlast : (∀ k, k.val + 1 = n + 1 → (f k).2 = 0) ↔ (f (Fin.last n)).2 = 0 := by
      refine ⟨fun h => h (Fin.last n) rfl, ?_⟩
      intro h k hk
      have he : k = Fin.last n := Fin.ext (by change k.val = n; omega)
      rwa [he]
    rw [hlast]
    by_cases h : (f (Fin.last n)).2 = 0 <;> simp [h]

/-- The last point of the word with its units is a photon point exactly if the last number of `a` is
zero. -/
private theorem runs_last {w : List Photon} (a : Fin (markedWord w none).length → Fin 5)
    (hw : w ≠ []) :
    (∃ i, (ofRuns (runs w a)).getLast? = some (Point.photon i)) ↔
      ∀ i, i.val + 1 = (markedWord w none).length → a i = 0 := by
  unfold runs
  rw [ofRuns_ofFn_last _ (by simpa [markedWord_length, List.length_pos_iff] using hw)]
  exact ⟨fun h i hi => Fin.ext (h i hi), fun h i hi => congrArg Fin.val (h i hi)⟩

/-- The numbers of the units behind the points, with the sum `j` and with zero at the end. -/
private def runNumbers (w : List Photon) (j : ℕ) :
    Finset (Fin (markedWord w none).length → Fin 5) :=
  Reference.massOrders (markedWord w none) (markedWord w none).length j 0

/-- The members of this set. -/
private theorem mem_runNumbers {w : List Photon} {j : ℕ}
    {a : Fin (markedWord w none).length → Fin 5} :
    a ∈ runNumbers w j ↔
      (∀ i, i.val + 1 = (markedWord w none).length → a i = 0) ∧ ∑ i, (a i).val = j := by
  simp [runNumbers, Reference.massOrders, Nat.not_le_of_lt]

/-- An irreducible word is not empty. -/
private theorem irreducible_ne_nil {U : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord U w) : w ≠ [] := by
  obtain ⟨i, hi⟩ := hw.1
  intro h
  rw [← hw.2.1, h] at hi
  simp at hi

/-- With such numbers the word with its units is a word of a self-energy with `j` units. -/
private theorem indexed_insertUnits {U : Finset Photon} {w : List Photon} {j : ℕ}
    (hw : IsIrreducibleWord U w) {a : Fin (markedWord w none).length → Fin 5}
    (ha : a ∈ runNumbers w j) :
    SelfWord U (insertUnits (markedWord w none) a) ∧
    (insertUnits (markedWord w none) a).count .unit = j ∧
    (insertUnits (markedWord w none) a).length = w.length + j := by
  obtain ⟨ha0, haj⟩ := mem_runNumbers.mp ha
  rw [insertUnits_eq_ofRuns]
  have hphot : photons (ofRuns (runs w a)) = w := (photons_ofRuns _).trans (photons_runs _ _)
  have hnonempty : runs w a ≠ [] := fun h =>
      irreducible_ne_nil hw (by simpa [h, ofRuns, photons] using hphot.symm)
  have hExtra := not_mem_ofRuns (runs w a)
  have hu := (count_runs w a).trans haj
  refine ⟨self_of_irreducible (by rwa [hphot]) hExtra.1 hExtra.2 (ofRuns_head hnonempty)
    ((runs_last a (irreducible_ne_nil hw)).mpr ha0), hu, ?_⟩
  rw [length_ofRuns, hu]
  simp [runs, markedWord_length]

/-- With fewer than five units each photon with its units comes from a number in `Fin 5`. -/
private theorem runs_of_count_lt (g : List Run) (hb : (ofRuns g).count .unit < 5) :
    ∃ a : Fin (markedWord (g.map Prod.fst) none).length → Fin 5,
      runs (g.map Prod.fst) a = g := by
  have hl : (markedWord (g.map Prod.fst) none).length = g.length := by simp [markedWord_length]
  let a (i : Fin (markedWord (g.map Prod.fst) none).length) : Fin 5 :=
    ⟨(g.get (i.cast hl)).2, by
      have hm := List.mem_map_of_mem (f := Prod.snd) (List.get_mem g (i.cast hl))
      exact (List.le_sum_of_mem hm).trans_lt ((count_ofRuns g).symm ▸ hb)⟩
  refine ⟨a, (List.ofFn_congr hl _).trans ?_⟩
  refine (congrArg List.ofFn ?_).trans (List.ofFn_get g)
  funext i
  exact Prod.ext (by simp [List.get_eq_getElem]) rfl

/-- An irreducible word as a function on its places. -/
private theorem word_of_irreducible {U : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord U w) :
    ∃ f ∈ irreducibleWords U, List.ofFn f = w := by
  let f (i : Fin (2 * U.card)) := w.get (i.cast (irreducible_length hw).symm)
  have hf : List.ofFn f = w :=
    (List.ofFn_congr (irreducible_length hw) w.get).symm.trans (List.ofFn_get w)
  exact ⟨f, by simpa [irreducibleWords, hf] using hw, hf⟩

/-- Every word of a self-energy with `j` units is an irreducible word with inserted units. -/
private theorem self_has_insertUnits {U : Finset Photon} {v : PhotonWord} {j : ℕ}
    (hv : SelfWord U v) (hc : v.count .unit = j) (hj : j < 5) :
    ∃ f ∈ irreducibleWords U, ∃ a ∈ runNumbers (List.ofFn f) j,
      insertUnits (markedWord (List.ofFn f) none) a = v := by
  let g := (readRuns v).2
  have hg : ofRuns g = v := ofRuns_readRuns hv
  have hnames : photons v = g.map Prod.fst := hg ▸ photons_ofRuns g
  have hw : IsIrreducibleWord U (g.map Prod.fst) := hnames ▸ irreducible_photons hv
  obtain ⟨a, ha⟩ := runs_of_count_lt g (by rwa [hg, hc])
  have hp : ofRuns (runs (g.map Prod.fst) a) = v := by rwa [ha]
  have hi : a ∈ runNumbers (g.map Prod.fst) j := by
    refine mem_runNumbers.mpr ⟨(runs_last a (irreducible_ne_nil hw)).mp ?_, ?_⟩
    · rw [hp]
      exact self_last hv
    · rwa [← count_runs, hp]
  obtain ⟨f, hf, hfw⟩ := word_of_irreducible hw
  refine ⟨f, hf, ?_⟩
  rw [hfw]
  exact ⟨a, hi, (insertUnits_eq_ofRuns _ _).trans hp⟩

/-- A set of photons has at most four elements. -/
private theorem card_le_four (U : Finset Photon) : U.card ≤ 4 := by
  simpa using Finset.card_le_univ U

/-- The words of the self-energies with the photons `U`. -/
private def selfLists (c : Sides) (a : Side) (U : Finset Photon) : Finset PhotonWord :=
  (wordsUpTo 14).filter (IsRestWord c a true ∅ false false U)

/-- The members of this set. -/
private theorem mem_selfLists {c : Sides} {a : Side} {U : Finset Photon} {v : PhotonWord} :
    v ∈ selfLists c a U ↔ v.length ≤ 14 ∧ IsRestWord c a true ∅ false false U v := by
  simp only [selfLists, Finset.mem_filter, mem_wordsUpTo]

-- Use the membership characterization without reducing the finite enumeration.
attribute [local irreducible] selfLists

/-- The sum over the irreducible words and the numbers of their units is a sum over the words of
points with `j` units. -/
private theorem sum_insertUnits (c : Sides) (a : Side) (U : Finset Photon) (j : ℕ) (hj : j < 5)
    (hcol : ∀ i ∈ U, c i = a) (F : PhotonWord → ℂ) :
    (∑ f ∈ irreducibleWords U, ∑ b ∈ runNumbers (List.ofFn f) j,
      F (insertUnits (markedWord (List.ofFn f) none) b)) =
      ∑ v ∈ (selfLists c a U).filter (fun v => v.count .unit = j), F v := by
  rw [Finset.sum_sigma' (irreducibleWords U) (fun f => runNumbers (List.ofFn f) j)
    (fun f b => F (insertUnits (markedWord (List.ofFn f) none) b))]
  refine Finset.sum_bij (fun p _ => insertUnits (markedWord (List.ofFn p.1) none) p.2) ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro p hp
    have hf : p.1 ∈ irreducibleWords U := (Finset.mem_sigma (s := irreducibleWords U)
      (t := fun f => runNumbers (List.ofFn f) j) (a := p)).mp hp |>.1
    have hb : p.2 ∈ runNumbers (List.ofFn p.1) j := (Finset.mem_sigma (s := irreducibleWords U)
      (t := fun f => runNumbers (List.ofFn f) j) (a := p)).mp hp |>.2
    have hproper : IsIrreducibleWord U (List.ofFn p.1) := by
      simpa only [irreducibleWords, Finset.mem_filter, Finset.mem_univ, true_and] using hf
    obtain ⟨hv, hc, hl⟩ := indexed_insertUnits hproper hb
    have hbound := card_le_four U
    have hlen : (insertUnits (markedWord (List.ofFn p.1) none) p.2).length ≤ 14 := by
      rw [hl, List.length_ofFn]
      omega
    simp only [Finset.mem_filter, mem_selfLists]
    exact ⟨⟨hlen, (isRestWord_self _ _ _ _).mpr ⟨hv, hcol⟩⟩, hc⟩
  · rintro ⟨f, b⟩ _ ⟨f', b'⟩ _ he
    have hruns := congrArg (fun v => (readRuns v).2) he
    simp only [insertUnits_eq_ofRuns, readRuns_ofRuns] at hruns
    have hf : f = f' := List.ofFn_injective
      (by simpa only [photons_runs] using congrArg (List.map Prod.fst) hruns)
    subst f'
    have hb : b = b' := by
      unfold runs at hruns
      funext i
      exact Fin.ext (congrArg Prod.snd (congrFun (List.ofFn_injective hruns) i))
    subst b'
    rfl
  · intro v hv
    simp only [Finset.mem_filter, mem_selfLists] at hv
    obtain ⟨f, hf, b, hb, he⟩ := self_has_insertUnits ((isRestWord_self c a U v).mp hv.1.2).1 hv.2
        hj
    refine ⟨⟨f, b⟩, ?_, he⟩
    simp only [Finset.mem_sigma]
    exact ⟨hf, hb⟩

/-- The blocks one after the other are the word. -/
private theorem blocksFrom_flatten (S : Finset Photon) (p cur v : PhotonWord) :
    (blocksFrom S p cur v).flatten = cur ++ v := by
  induction v generalizing p cur with
  | nil =>
    by_cases h : cur = [] <;> simp [blocksFrom, h]
  | cons x xs ih =>
    rw [blocksFrom]
    by_cases h : ∃ i ∈ S, (p ++ [x]).count (.photon i) = 1
    · rw [ite_eq_left h, ih]
      simp [List.append_assoc]
    · rw [ite_eq_right h, List.flatten_cons, ih]
      simp [List.append_assoc]

/-- If a hard photon is open at every cut, the word is one block. -/
private theorem blocksFrom_single (S : Finset Photon) (p v : PhotonWord) (hne : p ++ v ≠ [])
    (ho : ∀ n, 0 < n → n < v.length → ∃ i ∈ S, (p ++ v.take n).count (.photon i) = 1) :
    blocksFrom S p p v = [p ++ v] := by
  induction v generalizing p with
  | nil => simpa [blocksFrom] using hne
  | cons x xs ih =>
    by_cases hxs : xs = []
    · subst xs
      simp [blocksFrom]
    · have hpos := List.length_pos_iff.mpr hxs
      have hopen : ∃ i ∈ S, (p ++ [x]).count (.photon i) = 1 := by
        simpa using ho 1 (by omega) (by simpa using hpos)
      rw [blocksFrom, ite_eq_left hopen]
      have hcat : (p ++ [x]) ++ xs = p ++ x :: xs := by simp
      rw [← hcat]
      apply ih _ (by rwa [hcat])
      intro n hn hlt
      simpa only [List.take_succ_cons, List.append_assoc, List.singleton_append] using
        ho (n + 1) (by omega) (by simpa using hlt)

/-- The point of a photon is a hard point exactly if the photon is hard. -/
private theorem isHardPoint_photon_iff (S : Finset Photon) (i : Photon) :
    IsHardPoint S (Point.photon i) ↔ i ∈ S := by
  constructor
  · rintro ⟨_, hj, he⟩
    cases he
    exact hj
  · intro hi
    exact ⟨i, hi, rfl⟩

/-- A photon that is not hard stays in every replacement of a block. -/
private theorem replace_keeps_photon (D : BlockNumbers) {S : Finset Photon} {i : Photon}
    (hi : i ∉ S) {B : PhotonWord} (hB : Point.photon i ∈ B) {x : ℂ × PhotonWord}
    (hx : x ∈ blockReplacements D S B) : Point.photon i ∈ x.2 := by
  rcases x with ⟨r, u⟩
  by_cases h : B.length = 1
  · simp [blockReplacements, h] at hx
    exact hx.2.symm ▸ hB
  · simp only [blockReplacements, h, ite_false] at hx
    have hl : Point.photon i ∈ loosePoints S B := by
      simp [loosePoints, isHardPoint_photon_iff, hi, hB]
    generalize he : loosePoints S B = ys at hx hl
    rcases ys with _ | ⟨y, _ | ⟨z, zs⟩⟩
    · simp at hl
    · have hy : y = Point.photon i := (List.mem_singleton.mp hl).symm
      subst y
      simp at hx
      simp [hx.2]
    · simp at hx

/-- If the word has a photon that is not hard, only the values on words with this photon matter. -/
private theorem contractBlocks_congr_photon (D : BlockNumbers) {S : Finset Photon} {i : Photon}
    (hi : i ∉ S) (bs : List PhotonWord) (hardPart : Point.photon i ∈ bs.flatten)
    (F G : PhotonWord → ℂ) (hFG : ∀ y, Point.photon i ∈ y → F y = G y) :
    contractBlocks D S F bs = contractBlocks D S G bs := by
  induction bs generalizing F G with
  | nil => simp at hardPart
  | cons B bs ih =>
    simp only [contractBlocks]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    apply congrArg (fun z => x.1 * z)
    rcases (show Point.photon i ∈ B ∨
        Point.photon i ∈ bs.flatten by simpa using hardPart) with hB | hbs
    · have he : (fun y => F (x.2 ++ y)) = (fun y => G (x.2 ++ y)) := by
        funext y
        exact hFG _ (List.mem_append_left _ (replace_keeps_photon D hi hB hx))
      rw [he]
    · exact ih hbs _ _ (fun y hy => hFG _ (List.mem_append_right _ hy))

/-- If a word of a self-energy has exactly one loose point, this is a unit point. -/
private theorem single_loosePoints_unit {S U : Finset Photon} {v : PhotonWord} (hv : SelfWord U v)
    {x : Point 4} (h : loosePoints S v = [x]) : x = Point.unit := by
  have hx : x ∈ loosePoints S v := by simp [h]
  have ⟨hm, hf⟩ : x ∈ v ∧ ¬ IsHardPoint S x := by simpa [loosePoints] using hx
  cases x with
  | external => exact (hv.noExternal hm).elim
  | transfer => exact (hv.noTransfer hm).elim
  | unit => rfl
  | photon i =>
    have hc : (loosePoints S v).count (Point.photon i) = v.count (Point.photon i) :=
      List.count_filter (by simpa using hf)
    have ho := hv.count_ph i
    simp [h] at hc
    split at ho <;> omega

/-- The value of a word that is one block, with the value zero for the empty word and one for the
unit point. -/
private theorem contractBlocks_self_single (D : BlockNumbers) (S : Finset Photon) (V : SlowValues)
    {U : Finset Photon} {v : PhotonWord} (hv : SelfWord U v) (hs : blocksFrom S [] [] v = [v]) :
    reducedSelfEnergyWord D S V v = contractBlocks D S (selfEnergyEnd V.selfEnergy) [v] := by
  have hn : v.length ≠ 1 := by have h := self_length_two hv; omega
  simp only [reducedSelfEnergyWord, hs, List.length_singleton, ite_true, contractBlocks,
      blockReplacements, hn, ite_false]
  generalize h : loosePoints S v = L
  rcases L with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp [selfEnergyEnd]
  · have hx := single_loosePoints_unit hv h
    subst x
    simp [selfEnergyEnd]
  · simp

/-- The value of every word of a self-energy, with the value zero for the empty word and one for the
unit point. -/
private theorem contractBlocks_self (D : BlockNumbers) (S : Finset Photon) (V : SlowValues)
    {U : Finset Photon} {v : PhotonWord} (hv : SelfWord U v) :
    reducedSelfEnergyWord D S V v =
        contractBlocks D S (selfEnergyEnd V.selfEnergy) (blocksFrom S [] [] v) := by
  have hflat : (blocksFrom S [] [] v).flatten = v := by simpa using blocksFrom_flatten S [] [] v
  by_cases h : (blocksFrom S [] [] v).length = 1
  · obtain ⟨B, hB⟩ := List.length_eq_one_iff.mp h
    have he : B = v := by simpa [hB] using hflat
    subst B
    rw [hB]
    exact contractBlocks_self_single D S V hv hB
  · have hslow : ∃ i, Point.photon i ∈ v ∧ i ∉ S := by
      by_contra! hn
      have hne : [] ++ v ≠ [] := by
        have hvlen := self_length_two hv
        intro he
        simp at he
        simp [he] at hvlen
      have hs : blocksFrom S [] [] v = [[] ++ v] := by
        apply blocksFrom_single S [] v hne
        intro n hn0 hnv
        have htake : v.take n ≠ [] :=
            List.length_pos_iff.mp (by rwa [List.length_take, Nat.min_eq_left hnv.le])
        have hdrop : v.drop n ≠ [] := List.length_pos_iff.mp (by simpa using Nat.sub_pos_of_lt hnv)
        obtain ⟨i, _, hi⟩ := hv.open_prefix (v.take n) (v.drop n)
          (List.take_append_drop n v).symm htake hdrop
        have hm : Point.photon i ∈ v :=
            List.mem_of_mem_take (List.count_pos_iff.mp (hi ▸ Nat.one_pos))
        exact ⟨i, hn i hm, by simpa using hi⟩
      exact h (by simp [hs])
    obtain ⟨i, hi, hiS⟩ := hslow
    simp only [reducedSelfEnergyWord, h, ite_false]
    apply contractBlocks_congr_photon D hiS _ (by rwa [hflat])
    intro y hy
    have hy0 : y ≠ [] := by rintro rfl; simp at hy
    have hy1 : y ≠ [Point.unit] := by rintro rfl; simp at hy
    simp [selfEnergyEnd, hy0, hy1]

/-- The power `n` of a series without constant term has no term with fewer than `n` photons. -/
private theorem pow_eq_zero_of_card_lt {m : Series} (hm : m ∅ = 0) (n : ℕ)
    (T : Finset Photon) (hT : T.card < n) : Series.pow m n T = 0 := by
  induction n generalizing T with
  | zero => omega
  | succ n ih =>
    rw [Series.pow, Series.mul]
    apply Finset.sum_eq_zero
    intro U hU
    by_cases he : U = ∅
    · simp [he, hm]
    · have hsub := Finset.mem_powerset.mp hU
      have hle := Finset.card_le_card hsub
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      have hlt : (T \ U).card < n := by
        rw [Finset.card_sdiff_of_subset hsub]
        omega
      rw [ih (T \ U) hlt, mul_zero]

/-- The self-energy with `j` mass insertions is a sum over the words of points with `j` units. -/
private theorem bareSelfEnergy_fiber (D : BlockNumbers) (S : Finset Photon) (V : SlowValues) (d : ℝ)
    (t : Times) (c : Sides) (a : Side) (m : Series) (U B : Finset Photon) (j : ℕ) (hj : j < 5) :
    bareSelfEnergy (reducedValues D S V) d t c a j U * Series.pow m j B =
      ∑ v ∈ (selfLists c a U).filter (fun v => v.count .unit = j),
          reducedSelfEnergyWord D S V v * Series.pow m j B := by
  by_cases hcol : ∀ i ∈ U, c i = a
  · rw [bareSelfEnergy, ite_eq_left hcol]
    change (∑ f ∈ irreducibleWords U, ∑ b ∈ runNumbers (List.ofFn f) j,
      reducedSelfEnergyWord D S V (insertUnits (markedWord (List.ofFn f) none) b)) *
      Series.pow m j B = _
    simpa only [Finset.sum_mul] using
      sum_insertUnits c a U j hj hcol (fun v => reducedSelfEnergyWord D S V v * Series.pow m j B)
  · rw [bareSelfEnergy, ite_eq_right hcol, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    simp only [Finset.mem_filter, mem_selfLists] at hv
    exact (hcol ((isRestWord_self c a U v).mp hv.1.2).2).elim

/-- The sum over the numbers `j` below five gives all words with fewer than five units. -/
private theorem sum_count_fibers (s : Finset PhotonWord) (F : PhotonWord → ℂ) :
    (∑ j ∈ Finset.range 5, ∑ v ∈ s.filter (fun v => v.count .unit = j), F v) =
      ∑ v ∈ s.filter (fun v => v.count .unit < 5), F v := by
  let s' := s.filter (fun v => v.count Point.unit < 5)
  have hm : ∀ v ∈ s', v.count Point.unit ∈ Finset.range 5 :=
    fun _ hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
  rw [← Finset.sum_fiberwise_of_maps_to hm F]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ext v
  simp only [s', Finset.mem_filter]
  constructor
  · rintro ⟨hv, rfl⟩
    exact ⟨⟨hv, Finset.mem_range.mp hj⟩, rfl⟩
  · rintro ⟨⟨hv, _⟩, he⟩
    exact ⟨hv, he⟩

/-- The equation for given photons `U` in the word and `Q` in the mass shifts. -/
private theorem self_support_sum (D : BlockNumbers) (S : Finset Photon) (V : SlowValues) (d : ℝ)
    (t : Times) (c : Sides) (a : Side) (m : Series) (hm : m ∅ = 0) (U B : Finset Photon) :
    (∑ j ∈ Finset.range 5, bareSelfEnergy (reducedValues D S V) d t c a j U * Series.pow m j B) =
      ∑ v ∈ selfLists c a U,
        transferSign false v * contractBlocks D S (selfEnergyEnd V.selfEnergy)
        (blocksFrom S [] [] v) *
          unitMasses (fun _ => m) a false v B := by
  let s := selfLists c a U
  let F (v : PhotonWord) := reducedSelfEnergyWord D S V v * Series.pow m (v.count Point.unit) B
  calc
    _ = ∑ j ∈ Finset.range 5, ∑ v ∈ s.filter (fun v => v.count .unit = j), F v := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [bareSelfEnergy_fiber D S V d t c a m U B j (Finset.mem_range.mp hj)]
      apply Finset.sum_congr rfl
      intro v hv
      simp only [Finset.mem_filter] at hv
      simp only [F, hv.2]
    _ = ∑ v ∈ s.filter (fun v => v.count .unit < 5), F v := sum_count_fibers s F
    _ = ∑ v ∈ s, F v := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro v hv hnot
      have hj : ¬ v.count Point.unit < 5 := by
        simpa only [Finset.mem_filter, hv, true_and] using hnot
      have hb := card_le_four B
      change reducedSelfEnergyWord D S V v * Series.pow m (v.count .unit) B = 0
      rw [pow_eq_zero_of_card_lt hm _ B (by omega), mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v hv
      change v ∈ selfLists c a U at hv
      rw [mem_selfLists] at hv
      have hw := ((isRestWord_self c a U v).mp hv.2).1
      rw [transferSign, ite_eq_right hw.noTransfer, one_mul, ← contractBlocks_self D S V hw]
      rfl

/-- **The self-energy as a sum over words from the beginning**: the self-energy with the mass shift
`m` is a sum over words of points in which every unit point has the mass shift. -/
theorem subst_bareSelfEnergy_eq_restSum (D : BlockNumbers) (S : Finset Photon) (V : SlowValues)
    (d : ℝ) (t : Times) (c : Sides) (a : Side) (m : Series) (hm : m ∅ = 0) :
    Series.subst (bareSelfEnergy (reducedValues D S V) d t c a) m =
        restSum D S c a (fun _ => m) true ∅ false false (selfEnergyEnd V.selfEnergy) := by
  funext T
  simp only [Series.subst, Finset.sum_apply, Series.mul, restSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  simpa only [selfLists] using self_support_sum D S V d t c a m hm U (T \ U)

end

end QED.FourLoop.GroupV.Word

end
