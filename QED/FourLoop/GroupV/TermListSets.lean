/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TermListWords
import Mathlib.Data.List.GetD

/-!
# Every set as the sum of its terms

`isExpansion_termsOfSet`: for every set of group V and every value of the words, the renormalized
moment summed over the diagrams of the set is the sum of the terms `termsOfSet s` over all 24 names
of the photons.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- Indexing the table of powers within the truncation gives the corresponding power. -/
private theorem powers_getD (a : TermSeries) (j : ℕ) (hj : j < 5) :
    (TermSeries.powers a).getD j [] = TermSeries.pow a j := by
  unfold TermSeries.powers
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

/-- One Taylor summand in the reading, with its two mass insertions. -/
private def vertexSeriesSummand (W : WordValues) (mag : Bool) (d : ℝ) (t : Times) (c : Sides)
    (j k : ℕ) : Series :=
  Series.mul (bareVertex W mag d t c j k)
    (Series.mul (Series.pow (massShift W d t c Side.before) j)
      (Series.pow (massShift W d t c Side.after) k))

/-- The labelled reading with the constant term omitted. -/
private def vertexSeriesWithoutOne (W : WordValues) (mag : Bool) (d : ℝ) (t : Times) (c : Sides) :
    Series :=
  ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5, vertexSeriesSummand W mag d t c j k

/-- The two mass power tables and the bare vertex represent the double Taylor sum. -/
private theorem represents_vertexSeries (W : WordValues) (mag : Bool) (d : ℝ) (t : Times) (c :
    Sides) :
    Represents W d t c (TermSeries.vertexSeries mag) (vertexSeriesWithoutOne W mag d t c) := by
  have massPower (a : Side) (j : ℕ) (hj : j < 5) :
      Represents W d t c ((TermSeries.powers (TermSeries.massSolution (TermSeries.selfEnergy a)
          4)).getD j [])
        (Series.pow (massShift W d t c a) j) := by
    rw [powers_getD _ _ hj]
    exact represents_pow W d t c rfl
      (represents_massSolution W d t c (fun _ => rfl) (represents_selfEnergy W d t c a) 4) j
  let f (j k : ℕ) : TermSeries × Series :=
    (TermSeries.mul (TermSeries.vertex mag j k)
      (TermSeries.mul ((TermSeries.powers (TermSeries.massSolution (TermSeries.selfEnergy
          Side.before) 4)).getD j [])
        ((TermSeries.powers (TermSeries.massSolution (TermSeries.selfEnergy Side.after) 4)).getD k
            [])),
      vertexSeriesSummand W mag d t c j k)
  let l := (List.range 5).flatMap fun j => (List.range 5).map (f j)
  have hf : TermSeries.sum (l.map Prod.fst) = TermSeries.vertexSeries mag := by
    simp only [l, List.map_flatMap, List.map_map, Function.comp_def, f]
    rfl
  have he : (l.map Prod.snd).sum = vertexSeriesWithoutOne W mag d t c := by
    simp only [l, List.map_flatMap, List.map_map, Function.comp_def, f]
    simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def,
      sum_list_range, vertexSeriesWithoutOne]
  rw [← hf, ← he]
  apply represents_sum W d t c l Prod.fst Prod.snd
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨j, hj, hx⟩
  rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
  exact represents_mul W d t c (represents_vertex W d t c mag j k)
    (represents_mul W d t c (massPower _ j (List.mem_range.mp hj)) (massPower _ k (List.mem_range.mp
        hk)))

/-- Inverting the charge reading and multiplying by the Pauli reading preserves representation. -/
private theorem represents_fourthOrderTerms (W : WordValues) (d : ℝ) (t : Times) (c : Sides) :
    Represents W d t c (TermSeries.mul (TermSeries.vertexSeries true) (TermSeries.invOneAdd
        (TermSeries.vertexSeries false))) (renormalizedMoment W d t c) := by
  have hpauli : Represents W d t c (TermSeries.vertexSeries true) (vertexSeries W true d t c) := by
    simpa only [vertexSeries, ite_true, zero_add, vertexSeriesWithoutOne, vertexSeriesSummand]
      using represents_vertexSeries W true d t c
  exact represents_mul W d t c hpauli (represents_invOneAdd W d t c rfl (represents_vertexSeries W
      false d t c))

/-- At full degree the embeddings in the named sum are permutations. -/
private theorem sumOverNames_univ (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (l :
    List SidedTerm) :
    sumOverNames W d t c Finset.univ l =
      ∑ π : Equiv.Perm Photon, (l.map fun x =>
        if List.ofFn (fun i => c (π i)) = x.2.1 then x.val W d t π else 0).sum := by
  unfold sumOverNames
  symm
  refine Fintype.sum_equiv (Equiv.embeddingEquivOfFinite Photon).symm _ _ ?_
  intro π
  change _ = if Finset.univ.map π.toEmbedding = Finset.univ then
    (l.map fun x => if (List.finRange 4).map (fun i => c (π i)) = x.2.1
      then x.val W d t (extendNames π.toEmbedding) else 0).sum else 0
  have hext : extendNames π.toEmbedding = (π : Photon → Photon) := by
    funext i
    simp [extendNames, i.isLt]
  simp only [Finset.map_univ_equiv, ite_true, hext, List.ofFn_eq_map]

/-- Listing the colours in permutation order counts each named colour once. -/
private theorem count_ofFn (c : Sides) (π : Equiv.Perm Photon) (k : Side) :
    sideCount c k Finset.univ = (List.ofFn (fun i => c (π i))).count k := by
  have hrange : (List.finRange 4).toFinset = (Finset.univ : Finset Photon) := by
    ext i
    simp
  calc
    sideCount c k Finset.univ =
        ((List.finRange 4).toFinset.filter fun i => c (π i) = k).card := by
      rw [hrange]
      unfold sideCount
      conv_lhs => rw [← Finset.map_univ_equiv π, Finset.filter_map, Finset.card_map]
      rfl
    _ = (List.finRange 4).countP (fun i => decide (c (π i) = k)) :=
      (List.nodup_finRange 4).card_eq_countP
    _ = (List.ofFn (fun i => c (π i))).count k := by
      simp only [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, beq_eq_decide,
          Function.comp_def]

/-- The colour signature of a list, with the two sides in increasing order. -/
private def sideSignature (l : List Side) : ℕ × ℕ × ℕ :=
  (l.count Side.crossing, min (l.count Side.before) (l.count Side.after),
      max (l.count Side.before) (l.count Side.after))

/-- The weight test and the colour signature agree on four letters. -/
private theorem isInSetB_four : ∀ (s : SetIndex) (a b c d : Side),
    isInSetB s [a, b, c, d] = true ↔ sideSignature [a, b, c, d] = setType s := by
  decide

/-- The list test for a set agrees with the test on the named colouring. -/
private theorem isInSetB_iff (s : SetIndex) (c : Sides) (π : Equiv.Perm Photon) :
    isInSetB s (List.ofFn (fun i => c (π i))) = true ↔ IsInSet s c := by
  have hfour : List.ofFn (fun i => c (π i)) = [c (π 0), c (π 1), c (π 2), c (π 3)] := rfl
  have hcheck : isInSetB s (List.ofFn (fun i => c (π i))) = true ↔
      sideSignature (List.ofFn (fun i => c (π i))) = setType s := by
    rw [hfour]
    exact isInSetB_four _ _ _ _ _
  simpa only [sideSignature, ← count_ofFn c π, IsInSet] using hcheck

/-- A list with a prescribed length can be read as a function on its positions. -/
private theorem ofFn_cast_get {n : ℕ} {l : List Side} (h : l.length = n) :
    List.ofFn (fun i : Fin n => l.get (Fin.cast h.symm i)) = l := by
  subst n
  exact List.ofFn_get l

/-- Exactly one colouring matches the four colours in permutation order. -/
private theorem sum_sides_eq (s : SetIndex) (π : Equiv.Perm Photon) (l : List Side)
    (h : l.length = 4) (z : ℂ) :
    (∑ c : Sides, if List.ofFn (fun i => c (π i)) = l ∧ IsInSet s c then z else 0) =
      if isInSetB s l then z else 0 := by
  obtain ⟨a, rfl⟩ : ∃ a : Sides, List.ofFn a = l :=
    ⟨fun i => l.get (Fin.cast h.symm i), ofFn_cast_get h⟩
  have he (c : Sides) : List.ofFn (fun i => c (π i)) = List.ofFn a ↔ c = a ∘ π.symm := by
    rw [List.ofFn_inj]
    constructor
    · intro hc
      funext i
      simpa using congrFun hc (π.symm i)
    · rintro rfl
      funext i
      simp
  rw [Finset.sum_eq_single (a ∘ π.symm)]
  · have hs : isInSetB s (List.ofFn a) = true ↔ IsInSet s (a ∘ π.symm) := by
      simpa using isInSetB_iff s (a ∘ π.symm) π
    simp only [he, eq_self, true_and, ← hs]
  · intro c _ hc
    simp only [he, hc, false_and, ite_false]
  · simp

/-- A finite sum commutes with evaluation over a list, including repeated entries. -/
private theorem sum_list_comm {gram B M : Type} [Fintype gram] [AddCommMonoid M]
    (l : List B) (f : gram → B → M) :
    (∑ a, (l.map (f a)).sum) = (l.map fun b => ∑ a, f a b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- Summing over eligible colourings keeps exactly the terms selected by the set test. -/
private theorem sum_sides_sumOverNames (W : WordValues) (s : SetIndex) (d : ℝ) (t : Times) (l :
    List SidedTerm)
    (hl : ∀ x ∈ l, x.2.1.length = 4) :
    (∑ c : Sides, if IsInSet s c then sumOverNames W d t c Finset.univ l else 0) =
      ∑ π : Equiv.Perm Photon, (l.map fun x => if isInSetB s x.2.1 then x.val W d t π else 0).sum :=
          by
  calc
    _ = ∑ c : Sides, ∑ π : Equiv.Perm Photon, (l.map fun x =>
        if List.ofFn (fun i => c (π i)) = x.2.1 ∧ IsInSet s c then x.val W d t π else 0).sum := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : IsInSet s c <;> simp [hc, sumOverNames_univ]
    _ = ∑ π : Equiv.Perm Photon, (l.map fun x => ∑ c : Sides,
        if List.ofFn (fun i => c (π i)) = x.2.1 ∧ IsInSet s c then x.val W d t π else 0).sum := by
      rw [Finset.sum_comm]
      simp only [sum_list_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro π _
      congr 1
      apply List.map_congr_left
      intro x hx
      exact sum_sides_eq s π x.2.1 (hl x hx) (x.val W d t π)

/-- Evaluating the set terms equals evaluating the selected elements. -/
private theorem sum_termsOfSet_val (W : WordValues) (s : SetIndex) (d : ℝ) (t : Times) (π :
    Equiv.Perm Photon) :
    ((termsOfSet s).map fun κ => (κ.rename π).val W d t).sum =
      (fourthOrderTerms.map fun x => if isInSetB s x.2.1 then x.val W d t π else 0).sum := by
  have evaluate (x : SidedTerm) :
      ReadingTerm.val W d t (ReadingTerm.rename π ((x.1 : ℚ), x.2.2)) = x.val W d t π := by
    simp only [ReadingTerm.rename, ReadingTerm.val, SidedTerm.val, List.map_map, Function.comp_def,
        Rat.cast_intCast]
  simp only [termsOfSet, integerTerms, List.map_map, Function.comp_def, evaluate]
  generalize fourthOrderTerms = l
  induction l with
  | nil => rfl
  | cons x l ih => cases hx : isInSetB s x.2.1 <;> simp [hx, ih]

/-- **Every set of group V is the sum of its terms over the 24 names of the photons.** -/
theorem isExpansion_termsOfSet (W : WordValues) (s : SetIndex) : IsExpansion W s (termsOfSet s) :=
    by
  intro d t
  have hn (c : Sides) :
      sumOverNames W d t c Finset.univ fourthOrderTerms = renormalizedMoment W d t c Finset.univ :=
    (represents_fourthOrderTerms W d t c).sum Finset.univ
  have hs (x : SidedTerm) (hx : x ∈ fourthOrderTerms) : x.2.1.length = 4 :=
    ((represents_fourthOrderTerms W d t (fun _ => Side.crossing)).size 4 x hx).1
  simp_rw [← hn, sum_sides_sumOverNames W s d t fourthOrderTerms hs, sum_termsOfSet_val]

/-! ### The factors are proper -/

/-- The words of the list are irreducible. -/
private theorem wordList_isIrreducible {n : ℕ} (hn : n ≤ 4) {w : List Photon} (hw :
    w ∈ wordList n) :
    w.length = 2 * n ∧ IsIrreducibleWord w.toFinset w := by
  have hp := (wordList_sound hn hw).1
  exact ⟨(wordList_spec n hn w hw).1, by rw [hp.2.1]; exact hp⟩

/-- Injective renaming preserves all endpoint counts and proper prefixes. -/
private theorem isIrreducibleWord_map_of_injective {f : Photon → Photon} (hf :
    Function.Injective f) {w : List Photon}
    (h : IsIrreducibleWord w.toFinset w) : IsIrreducibleWord (w.map f).toFinset (w.map f) := by
  obtain ⟨hne, _, hc, hp⟩ := h
  refine ⟨?_, rfl, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hne
    exact ⟨f i, List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hi))⟩
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    rw [List.count_map_of_injective _ _ hf]
    exact hc a (List.mem_toFinset.mpr ha)
  · intro j hj hlt
    obtain ⟨a, ha, hcount⟩ := hp j hj (by simpa using hlt)
    refine ⟨f a, List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp ha)), ?_⟩
    rwa [← List.map_take, List.count_map_of_injective _ _ hf]

/-- A proper factor stays proper under an injective renaming of photons. -/
private theorem isProper_rename_of_injective {f : Photon → Photon} (hf : Function.Injective f) {x :
    ReadingFactor}
    (h : x.IsProper) : (x.rename f).IsProper := by
  cases x with
  | mass w j => exact ⟨isIrreducibleWord_map_of_injective hf h.1, h.2⟩
  | vertex mag w p j k =>
    obtain ⟨hw, hp, hlt, hj, hk⟩ := h
    exact ⟨isIrreducibleWord_map_of_injective hf hw, hp, by simpa using hlt, hj, hk⟩

/-- The shift used by `joinTerms` is addition in `Fin 4`, hence injective. -/
private theorem shift_injective (i : ℕ) :
    Function.Injective (fun l : Photon => Fin.ofNat 4 (l.val + i)) := by
  have hadd (l : Photon) : Fin.ofNat 4 (l.val + i) = l + Fin.ofNat 4 i := by
    apply Fin.ext
    simp only [Fin.val_ofNat, Fin.val_add, Nat.add_mod_mod]
  intro x y h
  have h' : x + Fin.ofNat 4 i = y + Fin.ofNat 4 i := by simpa only [hadd] using h
  exact add_right_cancel h'

/-- Every factor of every term of a list is proper. -/
private def AreProper (l : List SidedTerm) : Prop := ∀ x ∈ l, ∀ q ∈ x.2.2, q.IsProper

/-- Every coefficient list of a series satisfies `AreProper`. -/
private def IsProperSeries (a : TermSeries) : Prop := ∀ l ∈ a, AreProper l

/-- The empty coefficient list satisfies the invariant. -/
private theorem areProper_empty : AreProper [] := by simp [AreProper]

/-- List lookup preserves any predicate shared by its entries and the default. -/
private theorem getD_preserves {α : Type*} {P : α → Prop} {l : List α} {d : α}
    (h : ∀ x ∈ l, P x) (hd : P d) (n : ℕ) : P (l.getD n d) := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : l[n]? with
  | none => exact hd
  | some x => exact h x (List.mem_of_getElem? hget)

/-- Looking up a coefficient list preserves the invariant. -/
private theorem areProper_getD {a : TermSeries} (h : IsProperSeries a) (n : ℕ) :
    AreProper (a.getD n []) :=
  getD_preserves h areProper_empty n

/-- Tabulation checks exactly coefficients zero through four. -/
private theorem isProperSeries_ofSizes {f : ℕ → List SidedTerm} (h : ∀ n ≤ 4, AreProper (f n)) :
    IsProperSeries (TermSeries.ofSizes f) := by
  intro l hl
  simp only [TermSeries.ofSizes, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact h _ (by decide)

/-- The product joins proper factor lists, applying an injective shift on the right. -/
private theorem areProper_prod (i : ℕ) {a b : List SidedTerm}
    (ha : AreProper a) (hb : AreProper b) : AreProper (joinTerms i a b) := by
  intro x hx q hq
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hq with hq | hq
  · exact ha y hy q hq
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact isProper_rename_of_injective (shift_injective i) (hb z hz r hr)

/-- Each coefficient of a series product combines proper factors from its two inputs. -/
private theorem isProperSeries_mul {a b : TermSeries} (ha : IsProperSeries a) (hb :
    IsProperSeries b) :
    IsProperSeries (TermSeries.mul a b) := by
  unfold TermSeries.mul
  apply isProperSeries_ofSizes
  intro n _ x hx
  obtain ⟨⟨i, j⟩, _, hx⟩ := List.mem_flatMap.mp hx
  cases hleft : a.getD i [] with
  | nil => simp only [hleft, List.not_mem_nil] at hx
  | cons y l =>
    cases hright : b.getD j [] with
    | nil => simp only [hleft, hright, List.not_mem_nil] at hx
    | cons z m =>
      exact areProper_prod i (hleft ▸ areProper_getD ha i) (hright ▸ areProper_getD hb j) x
        (by simpa only [hleft, hright] using hx)

/-- Series addition draws its elements from the input coefficient lists. -/
private theorem isProperSeries_sum {l : List TermSeries} (h : ∀ a ∈ l, IsProperSeries a) :
    IsProperSeries (TermSeries.sum l) := by
  unfold TermSeries.sum
  apply isProperSeries_ofSizes
  intro n _ x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact areProper_getD (h a ha) n x hx

/-- Negating a series just changes the scalar coefficients. -/
private theorem isProperSeries_neg {a : TermSeries} (ha : IsProperSeries a) :
    IsProperSeries (TermSeries.neg a) := by
  unfold TermSeries.neg
  apply isProperSeries_ofSizes
  intro n _ x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact areProper_getD ha n y hy

/-- The multiplicative unit has no factors. -/
private theorem isProperSeries_one : IsProperSeries TermSeries.one := by
  unfold TermSeries.one
  apply isProperSeries_ofSizes
  intro n _
  split
  · intro x hx q hq
    obtain rfl := List.mem_singleton.mp hx
    simp at hq
  · exact areProper_empty

/-- Multiplication and truncation in the power recursion preserve the invariant. -/
private theorem isProperSeries_pow {a : TermSeries} (ha : IsProperSeries a) (m : ℕ) :
    IsProperSeries (TermSeries.pow a m) := by
  induction m with
  | zero => exact isProperSeries_one
  | succ m ih =>
    rw [TermSeries.pow]
    apply isProperSeries_ofSizes
    intro n _
    split
    · exact areProper_empty
    · exact areProper_getD (isProperSeries_mul ha ih) n

/-- All entries in the table of powers are proper series. -/
private theorem isProperSeries_powers {a : TermSeries} (ha : IsProperSeries a) :
    ∀ b ∈ TermSeries.powers a, IsProperSeries b := by
  intro b hb
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hb
  exact isProperSeries_pow ha m

/-- The inverse uses only powers, negation, and addition of proper series. -/
private theorem isProperSeries_invOneAdd {a : TermSeries} (ha : IsProperSeries a) :
    IsProperSeries (TermSeries.invOneAdd a) :=
  isProperSeries_sum (isProperSeries_powers (isProperSeries_neg ha))

/-- The pole recursion uses the first five input series and preserves proper factors. -/
private theorem isProperSeries_massSolution {p : ℕ → TermSeries} (hp : ∀ j ≤ 4,
    IsProperSeries (p j))
    (m : ℕ) : IsProperSeries (TermSeries.massSolution p m) := by
  induction m with
  | zero => exact isProperSeries_ofSizes (fun _ _ => areProper_empty)
  | succ m ih =>
    rw [TermSeries.massSolution]
    apply isProperSeries_neg
    unfold TermSeries.subst
    apply isProperSeries_sum
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    have hk' := List.mem_range.mp hk
    exact isProperSeries_mul (hp k (by omega)) (isProperSeries_pow ih k)

/-- The bare mass entries use proper generated words and a permitted power. -/
private theorem isProperSeries_selfEnergy (a : Side) {j : ℕ} (hj : j ≤ 4) :
    IsProperSeries (TermSeries.selfEnergy a j) := by
  unfold TermSeries.selfEnergy
  apply isProperSeries_ofSizes
  intro n hn x hx q hq
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  obtain rfl := List.mem_singleton.mp hq
  exact ⟨(wordList_isIrreducible hn hw).2, hj⟩

/-- A place from `wordPlaces` is strictly between the ends of its generated word. -/
private theorem isProperSeries_vertex (mag : Bool) {j k : ℕ} (hj : j ≤ 4) (hk : k ≤ 4) :
    IsProperSeries (TermSeries.vertex mag j k) := by
  unfold TermSeries.vertex
  apply isProperSeries_ofSizes
  intro n hn x hx q hq
  obtain ⟨⟨w, p⟩, hplace, rfl⟩ := List.mem_map.mp hx
  obtain rfl := List.mem_singleton.mp hq
  obtain ⟨v, hv, hh⟩ := List.mem_flatMap.mp hplace
  obtain ⟨r, hr, heq⟩ := List.mem_map.mp hh
  obtain ⟨hlen, hproper⟩ := wordList_isIrreducible hn hv
  have hr' := List.mem_range.mp hr
  have hlt : r + 1 < v.length := by omega
  cases heq
  exact ⟨hproper, Nat.succ_pos _, hlt, hj, hk⟩

/-- The reading assembles bare vertex factors and the two series of mass insertions. -/
private theorem isProperSeries_vertexSeries (mag : Bool) :
    IsProperSeries (TermSeries.vertexSeries mag) := by
  have massPowers (a : Side) (j : ℕ) :
      IsProperSeries ((TermSeries.powers (TermSeries.massSolution (TermSeries.selfEnergy a) 4)).getD
          j []) :=
    getD_preserves (isProperSeries_powers (isProperSeries_massSolution (fun _ h =>
        isProperSeries_selfEnergy a h) 4)) (by simp [IsProperSeries]) j
  unfold TermSeries.vertexSeries
  apply isProperSeries_sum
  intro a ha
  obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
  have hj' := List.mem_range.mp hj
  have hk' := List.mem_range.mp hk
  exact isProperSeries_mul (isProperSeries_vertex mag (by omega) (by omega))
    (isProperSeries_mul (massPowers Side.before j) (massPowers Side.after k))

/-- The factors of the terms are proper. -/
theorem isProper_of_mem_termsOfSet (s : SetIndex) : ∀ κ ∈ termsOfSet s, ∀ q ∈ κ.2, q.IsProper := by
  intro κ hκ q hq
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hκ
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hanswer : AreProper fourthOrderTerms :=
    areProper_getD (isProperSeries_mul (isProperSeries_vertexSeries true) (isProperSeries_invOneAdd
        (isProperSeries_vertexSeries false))) 4
  exact hanswer x (List.mem_filter.mp hx).1 q hq

end

end QED.FourLoop.GroupV.Word

end
