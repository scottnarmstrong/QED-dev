/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TermList
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Embedding
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Operations on lists of terms

Products, sums, powers and the solution for the mass shift on lists of terms represent the same
operations on series: the names of the photons in a product are names of its two parts.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

variable (W : WordValues) (d : ℝ) (t : Times) (c : Sides)

/-- The colour count and the bounds on all letters of a term. -/
private def Sized (n : ℕ) (x : SidedTerm) : Prop :=
  x.2.1.length = n ∧ ∀ q ∈ x.2.2, ∀ k ∈ q.word, k.val < n

/-- The table agrees with its generating function at the five stored indices. -/
theorem getD_ofSizes (f : ℕ → List SidedTerm) {n : ℕ} (hn : n ≤ 4) :
    (TermSeries.ofSizes f).getD n [] = f n := by
  interval_cases n <;> rfl

/-- Indices above four have no entries in a table. -/
theorem getD_ofSizes_of_lt (f : ℕ → List SidedTerm) {n : ℕ} (hn : 4 < n) :
    (TermSeries.ofSizes f).getD n [] = [] :=
  List.getD_eq_default _ _ (by simp [TermSeries.ofSizes]; omega)

/-- A set of photons has at most four elements. -/
theorem card_le_four (T : Finset Photon) : T.card ≤ 4 := by
  simpa using Finset.card_le_univ T

/-- At each stored size, the left size runs from zero to the total size. -/
private theorem sizePairs_eq_range {n : ℕ} (hn : n ≤ 4) :
    sizePairs n = (List.range (n + 1)).map (fun i => (i, n - i)) := by
  interval_cases n <;> rfl

/-- The sizes of a split add to the size of its row. -/
private theorem split_size {i j n : ℕ} (hn : n ≤ 4) (h : (i, j) ∈ sizePairs n) :
    i + j = n := by
  rw [sizePairs_eq_range hn] at h
  obtain ⟨k, hk, he⟩ := List.mem_map.mp h
  have hki := congrArg Prod.fst he
  have hkj := congrArg Prod.snd he
  have hlt := List.mem_range.mp hk
  change k = i at hki
  change n - k = j at hkj
  omega

/-- Summing a mapped list range is the finite-set sum over that range. -/
theorem sum_list_range {gram : Type*} [AddCommMonoid gram] (n : ℕ) (f : ℕ → gram) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  have h : (List.range n).toFinset = Finset.range n := by
    ext k
    simp
  rw [← h, List.sum_toFinset f List.nodup_range]

/-- Renaming depends only on the names of the letters in the piece. -/
private theorem rename_congr (q : ReadingFactor) {f g : Photon → Photon}
    (h : ∀ k ∈ q.word, f k = g k) : q.rename f = q.rename g := by
  cases q <;> simp only [ReadingFactor.word] at h <;> simp only [ReadingFactor.rename] <;>
    rw [List.map_congr_left h]

/-- The word of a renamed piece is the renamed word. -/
private theorem word_rename (q : ReadingFactor) (f : Photon → Photon) :
    (q.rename f).word = q.word.map f := by
  cases q <;> rfl

/-- Two renamings compose on the letters of a piece. -/
private theorem rename_rename (q : ReadingFactor) (f g : Photon → Photon) :
    (q.rename f).rename g = q.rename (g ∘ f) := by
  cases q <;> simp only [ReadingFactor.rename, List.map_map]

/-- Restrict a naming to the first block. -/
private def leftNames {i j : ℕ} (β : Fin (i + j) ↪ Photon) : Fin i ↪ Photon :=
  (Fin.castAddEmb j).trans β

/-- Restrict a naming to the second block. -/
private def rightNames {i j : ℕ} (β : Fin (i + j) ↪ Photon) : Fin j ↪ Photon :=
  (Fin.natAddEmb i).trans β

/-- Shift the letters of a second factor after the first factor. -/
def shift (i : ℕ) (k : Photon) : Photon := Fin.ofNat 4 (k.val + i)

/-- The shift is ordinary addition when the new letter is within bounds. -/
private theorem shift_val {i : ℕ} {k : Photon} (h : k.val + i < 4) :
    (shift i k).val = k.val + i := by
  exact Nat.mod_eq_of_lt h

/-- Extending a full naming agrees with the first naming on first-block letters. -/
private theorem ext_left {i j : ℕ} (β : Fin (i + j) ↪ Photon) {k : Photon} (hk : k.val < i) :
    extendNames β k = extendNames (leftNames β) k := by
  simp only [extendNames, dite_eq_left hk, dite_eq_left (show k.val < i + j by omega)]
  rfl

/-- Extending a full naming after shifting agrees with the second naming. -/
private theorem ext_shift {i j : ℕ} (β : Fin (i + j) ↪ Photon) (hij : i + j ≤ 4)
    {k : Photon} (hk : k.val < j) :
    extendNames β (shift i k) = extendNames (rightNames β) k := by
  have hs := shift_val (i := i) (k := k) (by omega)
  have hb : (shift i k).val < i + j := by omega
  simp only [extendNames, dite_eq_left hb, dite_eq_left hk]
  apply congrArg β
  apply Fin.ext
  change (shift i k).val = i + k.val
  omega

/-- One term from the Cartesian product of two rows. -/
private def joinElem (i : ℕ) (x y : SidedTerm) : SidedTerm :=
  (x.1 * y.1, x.2.1 ++ y.2.1, x.2.2 ++ y.2.2.map (ReadingFactor.rename (shift i)))

/-- Concatenating terms adds their sizes and keeps the shifted letters in range. -/
private theorem joinElem_sized {i j : ℕ} {x y : SidedTerm} (hij : i + j ≤ 4)
    (hx : Sized i x) (hy : Sized j y) : Sized (i + j) (joinElem i x y) := by
  refine ⟨by simp only [joinElem, List.length_append, hx.1, hy.1], ?_⟩
  intro q hq k hk
  rcases List.mem_append.mp hq with hq | hq
  · have h := hx.2 q hq k hk
    omega
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    rw [word_rename] at hk
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
    have h := hy.2 r hr l hl
    rw [shift_val (by omega)]
    omega

/-- A product term evaluates to the product under the two restricted namings. -/
private theorem joinElem_val {i j : ℕ} {x y : SidedTerm} (β : Fin (i + j) ↪ Photon)
    (hij : i + j ≤ 4) (hx : Sized i x) (hy : Sized j y) :
    (joinElem i x y).val W d t (extendNames β) =
      x.val W d t (extendNames (leftNames β)) * y.val W d t (extendNames (rightNames β)) := by
  have hl : (x.2.2.map fun q => (q.rename (extendNames β)).val W d t) =
      (x.2.2.map fun q => (q.rename (extendNames (leftNames β))).val W d t) := by
    apply List.map_congr_left
    intro q hq
    rw [rename_congr q (fun k hk => ext_left β (hx.2 q hq k hk))]
  have hr : ((y.2.2.map (ReadingFactor.rename (shift i))).map fun q =>
      (q.rename (extendNames β)).val W d t) =
      (y.2.2.map fun q => (q.rename (extendNames (rightNames β))).val W d t) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro q hq
    change ((q.rename (shift i)).rename (extendNames β)).val W d t = _
    rw [rename_rename]
    exact congrArg (ReadingFactor.val W d t)
      (rename_congr q (fun k hk => ext_shift β hij (hy.2 q hq k hk)))
  simp only [SidedTerm.val, joinElem, Int.cast_mul, List.map_append, List.prod_append, hl, hr]
  exact mul_mul_mul_comm _ _ _ _

/-- Read the colours in the order of the naming. -/
private def sideList {n : ℕ} (β : Fin n ↪ Photon) : List Side :=
  List.ofFn (fun k => c (β k))

/-- Evaluate a single term if its colour list agrees with the naming. -/
private def sidedVal {n : ℕ} (β : Fin n ↪ Photon) (x : SidedTerm) : ℂ :=
  if sideList c β = x.2.1 then x.val W d t (extendNames β) else 0

/-- Evaluate all terms for a fixed naming. -/
private def evalAt {n : ℕ} (β : Fin n ↪ Photon) (l : List SidedTerm) : ℂ :=
  (l.map (sidedVal W d t c β)).sum

/-- The contribution of a product term factors, including its colour test. -/
private theorem sidedVal_join {i j : ℕ} {x y : SidedTerm} (β : Fin (i + j) ↪ Photon)
    (hij : i + j ≤ 4) (hx : Sized i x) (hy : Sized j y) :
    sidedVal W d t c β (joinElem i x y) =
      sidedVal W d t c (leftNames β) x * sidedVal W d t c (rightNames β) y := by
  have hpaint : sideList c β = sideList c (leftNames β) ++ sideList c (rightNames β) :=
    List.ofFn_add
  have htest : sideList c β = x.2.1 ++ y.2.1 ↔
      sideList c (leftNames β) = x.2.1 ∧ sideList c (rightNames β) = y.2.1 := by
    rw [hpaint]
    constructor
    · intro h
      exact List.append_inj h (by simp [sideList, hx.1])
    · rintro ⟨h, h'⟩
      rw [h, h']
  unfold sidedVal
  change (if sideList c β = x.2.1 ++ y.2.1 then (joinElem i x y).val W d t (extendNames β) else 0) =
      _
  rw [joinElem_val W d t β hij hx hy]
  by_cases hleft : sideList c (leftNames β) = x.2.1 <;>
    by_cases hright : sideList c (rightNames β) = y.2.1 <;> simp [htest, hleft, hright]

/-- Evaluating a flat map sums the evaluations of its rows. -/
private theorem evalAt_flatMap {gram : Type*} {n : ℕ} (β : Fin n ↪ Photon)
    (l : List gram) (f : gram → List SidedTerm) :
    evalAt W d t c β (l.flatMap f) = (l.map fun x => evalAt W d t c β (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simpa only [List.flatMap_cons, evalAt, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] using congrArg (evalAt W d t c β (f x) + ·) ih

/-- For a fixed naming the product rows evaluate independently under its restrictions. -/
private theorem evalAt_joinTerms {i j : ℕ} (β : Fin (i + j) ↪ Photon) (hij : i + j ≤ 4)
    (a b : List SidedTerm) (ha : ∀ x ∈ a, Sized i x) (hb : ∀ y ∈ b, Sized j y) :
    evalAt W d t c β (joinTerms i a b) =
      evalAt W d t c (leftNames β) a * evalAt W d t c (rightNames β) b := by
  change evalAt W d t c β (a.flatMap fun x => b.map (joinElem i x)) = _
  rw [evalAt_flatMap]
  have hrow (x : SidedTerm) (hx : x ∈ a) :
      evalAt W d t c β (b.map (joinElem i x)) =
        sidedVal W d t c (leftNames β) x * evalAt W d t c (rightNames β) b := by
    unfold evalAt
    rw [List.map_map, ← List.sum_map_mul_left]
    apply congrArg List.sum
    exact List.map_congr_left (fun y hy => sidedVal_join W d t c β hij (ha x hx) (hb y hy))
  simp only [evalAt] at hrow ⊢
  rw [← List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left hrow)

/-- The image of a naming as a finite set of tags. -/
private def nameImage {n : ℕ} (β : Fin n ↪ Photon) : Finset Photon := Finset.univ.map β

/-- Every member of the image is the name of some letter. -/
private theorem mem_nameImage {n : ℕ} {β : Fin n ↪ Photon} {k : Photon} :
    k ∈ nameImage β ↔ ∃ l, β l = k := by
  simp [nameImage, Finset.mem_map]

/-- The namings with exactly the given image. -/
private def namesOnto (n : ℕ) (T : Finset Photon) : Finset (Fin n ↪ Photon) :=
  Finset.univ.filter (fun β => nameImage β = T)

/-- Membership in the set of namings is the image test. -/
private theorem mem_namesOnto {n : ℕ} {T : Finset Photon} {β : Fin n ↪ Photon} :
    β ∈ namesOnto n T ↔ nameImage β = T := by
  simp [namesOnto]

/-- The image of a naming is the union of the images of its restrictions. -/
private theorem nameImage_split {i j : ℕ} (β : Fin (i + j) ↪ Photon) :
    nameImage β = nameImage (leftNames β) ∪ nameImage (rightNames β) := by
  ext x
  simp only [Finset.mem_union, mem_nameImage]
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.addCases with
    | left k => exact Or.inl ⟨k, rfl⟩
    | right k => exact Or.inr ⟨k, rfl⟩
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Fin.castAdd j k, rfl⟩
    · exact ⟨Fin.natAdd i k, rfl⟩

/-- The two restrictions of an embedding have disjoint images. -/
private theorem names_disjoint {i j : ℕ} (β : Fin (i + j) ↪ Photon) :
    Disjoint (nameImage (leftNames β)) (nameImage (rightNames β)) := by
  rw [Finset.disjoint_left]
  intro x hl hr
  obtain ⟨l, he⟩ := mem_nameImage.mp hl
  obtain ⟨r, he'⟩ := mem_nameImage.mp hr
  have h : β (Fin.castAdd j l) = β (Fin.natAdd i r) := he.trans he'.symm
  have hv := congrArg Fin.val (β.injective h)
  change l.val = i + r.val at hv
  omega

/-- The second image is the complement of the first image within the full image. -/
private theorem right_image {i j : ℕ} {T U : Finset Photon} {β : Fin (i + j) ↪ Photon}
    (hT : nameImage β = T) (hU : nameImage (leftNames β) = U) :
    nameImage (rightNames β) = T \ U := by
  have h := Finset.union_sdiff_cancel_left (names_disjoint β)
  rw [← nameImage_split, hT, hU] at h
  exact h.symm

/-- The pair of restrictions determines a naming. -/
private theorem restrict_injective {i j : ℕ} :
    Function.Injective (fun β : Fin (i + j) ↪ Photon => (leftNames β, rightNames β)) := by
  intro β γ h
  apply Function.Embedding.ext
  intro k
  induction k using Fin.addCases with
  | left k => exact DFunLike.congr_fun (congrArg Prod.fst h) k
  | right k => exact DFunLike.congr_fun (congrArg Prod.snd h) k

/-- Join two namings whose images are disjoint along the split of the domain. -/
private def joinNames {i j : ℕ} (γ : Fin i ↪ Photon) (δ : Fin j ↪ Photon)
    (h : Disjoint (nameImage γ) (nameImage δ)) : Fin (i + j) ↪ Photon :=
  finSumFinEquiv.symm.toEmbedding.trans
    (Equiv.sumEmbeddingEquivProdEmbeddingDisjoint.symm
      ⟨(γ, δ), by
        rw [Set.disjoint_left]
        rintro x ⟨k, hk⟩ ⟨l, hl⟩
        exact Finset.disjoint_left.mp h (mem_nameImage.mpr ⟨k, hk⟩)
          (mem_nameImage.mpr ⟨l, hl⟩)⟩)

/-- Joining names recovers the first naming on the first block. -/
private theorem leftNames_join {i j : ℕ} (γ : Fin i ↪ Photon) (δ : Fin j ↪ Photon)
    (h : Disjoint (nameImage γ) (nameImage δ)) : leftNames (joinNames γ δ h) = γ := by
  apply Function.Embedding.ext
  intro k
  simp only [leftNames, joinNames, Function.Embedding.coe_trans, Function.comp_apply,
    Fin.castAddEmb_apply, Equiv.toEmbedding_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- Joining names recovers the second naming on the second block. -/
private theorem rightNames_join {i j : ℕ} (γ : Fin i ↪ Photon) (δ : Fin j ↪ Photon)
    (h : Disjoint (nameImage γ) (nameImage δ)) : rightNames (joinNames γ δ h) = δ := by
  apply Function.Embedding.ext
  intro k
  simp only [rightNames, joinNames, Function.Embedding.coe_trans, Function.comp_apply,
    Fin.natAddEmb_apply, Equiv.toEmbedding_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- With the first image fixed, the sum over full namings is a product of two sums. -/
private theorem sum_split_names {i j : ℕ} {T U : Finset Photon} (hU : U ⊆ T)
    (f : (Fin i ↪ Photon) → ℂ) (g : (Fin j ↪ Photon) → ℂ) :
    (∑ β ∈ (namesOnto (i + j) T).filter (fun β => nameImage (leftNames β) = U),
      f (leftNames β) * g (rightNames β)) =
    (∑ γ ∈ namesOnto i U, f γ) * ∑ δ ∈ namesOnto j (T \ U), g δ := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij (fun β => (leftNames β, rightNames β)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro β hβ
    obtain ⟨hT, hleft⟩ := Finset.mem_filter.mp hβ
    refine Finset.mem_product.mpr ⟨mem_namesOnto.mpr hleft, mem_namesOnto.mpr ?_⟩
    exact right_image (mem_namesOnto.mp hT) hleft
  · intro β _ γ _ h
    exact restrict_injective h
  · rintro ⟨γ, δ⟩ h
    obtain ⟨hγ, hδ⟩ := Finset.mem_product.mp h
    have hleft := mem_namesOnto.mp hγ
    have hright := mem_namesOnto.mp hδ
    have hd : Disjoint (nameImage γ) (nameImage δ) := by
      rw [hleft, hright, Finset.disjoint_left]
      exact fun x hx hx' => (Finset.mem_sdiff.mp hx').2 hx
    let β := joinNames γ δ hd
    have hl : leftNames β = γ := leftNames_join γ δ hd
    have hr : rightNames β = δ := rightNames_join γ δ hd
    have ht : nameImage β = T := by
      rw [nameImage_split, hl, hr, hleft, hright, Finset.union_sdiff_of_subset hU]
    refine ⟨β, Finset.mem_filter.mpr ⟨mem_namesOnto.mpr ht, hl ▸ hleft⟩, ?_⟩
    exact Prod.ext hl hr

/-- Evaluate all namings with the given image, allowing the domain size as an explicit index. -/
private def evalOver (n : ℕ) (T : Finset Photon) (l : List SidedTerm) : ℂ :=
  ∑ β ∈ namesOnto n T, evalAt W d t c β l

/-- At the image cardinality, the filtered sum is the naming sum. -/
private theorem sumOverNames_eq_evalOver (T : Finset Photon) (l : List SidedTerm) :
    sumOverNames W d t c T l = evalOver W d t c T.card T l := by
  unfold sumOverNames evalOver namesOnto
  rw [Finset.sum_filter]
  simp only [List.finRange, List.map_ofFn]
  rfl

/-- An empty row makes no contribution under any naming. -/
private theorem evalOver_nil (n : ℕ) (T : Finset Photon) : evalOver W d t c n T [] = 0 := by
  simp [evalOver, evalAt]

/-- Appending rows adds their contributions. -/
private theorem evalOver_append (n : ℕ) (T : Finset Photon) (l r : List SidedTerm) :
    evalOver W d t c n T (l ++ r) = evalOver W d t c n T l + evalOver W d t c n T r := by
  simp only [evalOver, evalAt, List.map_append, List.sum_append, Finset.sum_add_distrib]

/-- The contribution of a flat map is the sum of the contributions of its rows. -/
private theorem evalOver_flatMap {gram : Type*} (n : ℕ) (T : Finset Photon) (l : List gram)
    (f : gram → List SidedTerm) :
    evalOver W d t c n T (l.flatMap f) = (l.map fun x => evalOver W d t c n T (f x)).sum := by
  induction l with
  | nil => exact evalOver_nil W d t c n T
  | cons x l ih =>
    rw [List.flatMap_cons, evalOver_append, List.map_cons, List.sum_cons, ih]

/-- Group product contributions by the subset of tags assigned to the first block. -/
private theorem evalOver_joinTerms {i j : ℕ} (T : Finset Photon) (hij : i + j ≤ 4) (a b :
    List SidedTerm)
    (ha : ∀ x ∈ a, Sized i x) (hb : ∀ x ∈ b, Sized j x) :
    evalOver W d t c (i + j) T (joinTerms i a b) =
      ∑ U ∈ T.powersetCard i, evalOver W d t c i U a * evalOver W d t c j (T \ U) b := by
  have hmaps (β : Fin (i + j) ↪ Photon) (hβ : β ∈ namesOnto (i + j) T) :
      nameImage (leftNames β) ∈ T.powersetCard i := by
    rw [Finset.mem_powersetCard, ← mem_namesOnto.mp hβ, nameImage_split]
    exact ⟨Finset.subset_union_left, by simp [nameImage]⟩
  unfold evalOver
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro U hU
  rw [← sum_split_names (Finset.mem_powersetCard.mp hU).1
    (fun γ => evalAt W d t c γ a) (fun δ => evalAt W d t c δ b)]
  exact Finset.sum_congr rfl (fun β _ => evalAt_joinTerms W d t c β hij a b ha hb)

/-- The empty-row tests in multiplication agree with the empty products. -/
private theorem getD_mul (a b : TermSeries) {n : ℕ} (hn : n ≤ 4) :
    (TermSeries.mul a b).getD n [] =
      (sizePairs n).flatMap fun (i, j) => joinTerms i (a.getD i []) (b.getD j []) := by
  rw [TermSeries.mul, getD_ofSizes _ hn]
  apply List.flatMap_congr
  rintro ⟨i, j⟩ _
  dsimp only
  cases a.getD i [] <;> cases b.getD j [] <;> simp [joinTerms]

/-- Every product term has the requested total size and bounded letters. -/
private theorem mul_sized {a b : TermSeries}
    (ha : ∀ i, ∀ x ∈ a.getD i [], Sized i x)
    (hb : ∀ j, ∀ y ∈ b.getD j [], Sized j y) :
    ∀ n, ∀ x ∈ (TermSeries.mul a b).getD n [], Sized n x := by
  intro n z hz
  by_cases hn : n ≤ 4
  · rw [getD_mul a b hn] at hz
    obtain ⟨⟨i, j⟩, hij, hz⟩ := List.mem_flatMap.mp hz
    have hs := split_size hn hij
    change z ∈ (a.getD i []).flatMap (fun x => (b.getD j []).map (joinElem i x)) at hz
    obtain ⟨x, hx, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    rw [← hs]
    exact joinElem_sized (hs ▸ hn) (ha i x hx) (hb j y hy)
  · rw [TermSeries.mul, getD_ofSizes_of_lt _ (show 4 < n by omega)] at hz
    exact (List.not_mem_nil hz).elim

/-- For a fixed left size, each subset contributes the product of the represented coefficients. -/
private theorem represents_mul_at_size {a b : TermSeries} {a' b' : Series}
    (ha : Represents W d t c a a') (hb : Represents W d t c b b') (T : Finset Photon) {i : ℕ} (hi :
        i ≤ T.card) :
    evalOver W d t c T.card T (joinTerms i (a.getD i []) (b.getD (T.card - i) [])) =
      ∑ U ∈ T.powersetCard i, a' U * b' (T \ U) := by
  let j := T.card - i
  have hs : i + j = T.card := Nat.add_sub_of_le hi
  change evalOver W d t c T.card T (joinTerms i (a.getD i []) (b.getD j [])) = _
  calc
    _ = evalOver W d t c (i + j) T (joinTerms i (a.getD i []) (b.getD j [])) :=
      congrArg (fun n => evalOver W d t c n T (joinTerms i (a.getD i []) (b.getD j []))) hs.symm
    _ = ∑ U ∈ T.powersetCard i,
          evalOver W d t c i U (a.getD i []) * evalOver W d t c j (T \ U) (b.getD j []) :=
      evalOver_joinTerms W d t c T (hs ▸ card_le_four T) _ _ (ha.size i) (hb.size j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro U hU
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hU
      have hj : (T \ U).card = j := by rw [Finset.card_sdiff_of_subset hsub, hc]
      have hl : evalOver W d t c i U (a.getD i []) = a' U := by
        rw [← hc, ← sumOverNames_eq_evalOver, ha.sum]
      have hr : evalOver W d t c j (T \ U) (b.getD j []) = b' (T \ U) := by
        rw [← hj, ← sumOverNames_eq_evalOver, hb.sum]
      rw [hl, hr]

/-- Multiplication of term tables represents the subset convolution. -/
theorem represents_mul {a b : TermSeries} {a' b' : Series}
    (ha : Represents W d t c a a') (hb : Represents W d t c b b') :
    Represents W d t c (TermSeries.mul a b) (Series.mul a' b') := by
  refine ⟨mul_sized ha.size hb.size, ?_⟩
  intro T
  have hc := card_le_four T
  rw [sumOverNames_eq_evalOver, getD_mul a b hc, evalOver_flatMap, sizePairs_eq_range hc,
    List.map_map, sum_list_range, Series.mul, Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro i hi
  exact represents_mul_at_size W d t c ha hb T (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- There is a single naming of the empty word into the empty set. -/
private theorem evalOver_one_empty :
    evalOver W d t c 0 ∅ [(1, [], [])] = 1 := by
  have hnames : namesOnto 0 ∅ = Finset.univ := by
    ext β
    simp [namesOnto, nameImage]
  have hterm (β : Fin 0 ↪ Photon) : evalAt W d t c β [(1, [], [])] = 1 := by
    simp [evalAt, sidedVal, sideList, SidedTerm.val]
  rw [evalOver, hnames]
  simp [hterm]

/-- The unit table represents the series supported with value one on the empty set. -/
theorem represents_one : Represents W d t c TermSeries.one Series.one := by
  constructor
  · intro n x hx
    by_cases hn : n ≤ 4
    · rw [TermSeries.one, getD_ofSizes _ hn] at hx
      by_cases hzero : n = 0
      · subst n
        change x ∈ ([(1, [], [])] : List SidedTerm) at hx
        obtain rfl := List.mem_singleton.mp hx
        simp
      · simp [hzero] at hx
    · rw [TermSeries.one, getD_ofSizes_of_lt _ (show 4 < n by omega)] at hx
      exact (List.not_mem_nil hx).elim
  · intro T
    rw [TermSeries.one, getD_ofSizes _ (card_le_four T), sumOverNames_eq_evalOver]
    by_cases hzero : T.card = 0
    · have ht : T = ∅ := Finset.card_eq_zero.mp hzero
      subst T
      exact evalOver_one_empty W d t c
    · have ht : T ≠ ∅ := fun h => hzero (by simp [h])
      rw [ite_eq_right hzero, evalOver_nil, Series.one, ite_eq_right ht]

/-- Negating every integer coefficient negates a row's evaluation. -/
private theorem evalAt_neg {n : ℕ} (β : Fin n ↪ Photon) (l : List SidedTerm) :
    evalAt W d t c β (l.map fun x => (-x.1, x.2)) = -evalAt W d t c β l := by
  have hterm (x : SidedTerm) : sidedVal W d t c β (-x.1, x.2) = -sidedVal W d t c β x := by
    by_cases h : sideList c β = x.2.1 <;> simp [sidedVal, h, SidedTerm.val]
  induction l with
  | nil => simp [evalAt]
  | cons x l ih =>
    simp only [evalAt, List.map_cons, List.sum_cons] at ih ⊢
    rw [hterm, ih, neg_add]

/-- Negating a term table represents pointwise negation of the series. -/
theorem represents_neg {a : TermSeries} {a' : Series} (h : Represents W d t c a a') :
    Represents W d t c (TermSeries.neg a) (-a') := by
  constructor
  · intro n x hx
    by_cases hn : n ≤ 4
    · rw [TermSeries.neg, getD_ofSizes _ hn] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact h.size n y hy
    · rw [TermSeries.neg, getD_ofSizes_of_lt _ (show 4 < n by omega)] at hx
      exact (List.not_mem_nil hx).elim
  · intro T
    change _ = -a' T
    rw [← h.sum T, TermSeries.neg, getD_ofSizes _ (card_le_four T)]
    simp only [sumOverNames_eq_evalOver, evalOver, evalAt_neg, Finset.sum_neg_distrib]

/-- Concatenating corresponding rows represents the sum of an indexed list of series. -/
theorem represents_sum {gram : Type*} (l : List gram) (a : gram → TermSeries) (a' : gram → Series)
    (h : ∀ x ∈ l, Represents W d t c (a x) (a' x)) :
    Represents W d t c (TermSeries.sum (l.map a)) (l.map a').sum := by
  constructor
  · intro n y hy
    by_cases hn : n ≤ 4
    · rw [TermSeries.sum, getD_ofSizes _ hn] at hy
      obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      exact (h x hx).size n y hy
    · rw [TermSeries.sum, getD_ofSizes_of_lt _ (show 4 < n by omega)] at hy
      exact (List.not_mem_nil hy).elim
  · intro T
    simp only [TermSeries.sum, getD_ofSizes _ (card_le_four T), sumOverNames_eq_evalOver,
        evalOver_flatMap,
      List.map_map]
    calc
      _ = (l.map (fun x => a' x T)).sum := by
        apply congrArg List.sum
        exact List.map_congr_left (fun x hx =>
          (sumOverNames_eq_evalOver W d t c T ((a x).getD T.card [])).symm.trans ((h x hx).sum T))
      _ = _ := List.sum_map_hom l a' (Pi.evalAddMonoidHom (fun _ : Finset Photon => ℂ) T)

/-- A power has no table entries below its exponent. -/
private theorem getD_pow_lt (a : TermSeries) {m n : ℕ} (h : n < m) :
    (TermSeries.pow a m).getD n [] = [] := by
  cases m with
  | zero => omega
  | succ m =>
    rw [TermSeries.pow]
    by_cases hn : n ≤ 4
    · rw [getD_ofSizes _ hn, ite_eq_left h]
    · exact getD_ofSizes_of_lt _ (by omega)

/-- If the base has an empty constant row, a successor power has the same rows as its product. -/
private theorem getD_pow_succ (a : TermSeries) (ha : a.getD 0 [] = []) (m n : ℕ) :
    (TermSeries.pow a (m + 1)).getD n [] = (TermSeries.mul a (TermSeries.pow a m)).getD n [] := by
  rw [TermSeries.pow]
  by_cases hn : n ≤ 4
  · rw [getD_ofSizes _ hn]
    by_cases hm : n < m + 1
    · rw [ite_eq_left hm, getD_mul _ _ hn]
      symm
      apply List.flatMap_eq_nil_iff.mpr
      rintro ⟨i, j⟩ hij
      have hs := split_size hn hij
      by_cases hi : i = 0
      · subst i
        change joinTerms 0 (a.getD 0 []) ((TermSeries.pow a m).getD j []) = []
        rw [ha]
        rfl
      · change joinTerms i (a.getD i []) ((TermSeries.pow a m).getD j []) = []
        rw [getD_pow_lt a (show j < m by omega)]
        simp [joinTerms]
    · rw [ite_eq_right hm]
  · have ho : 4 < n := by omega
    rw [getD_ofSizes_of_lt _ ho, TermSeries.mul, getD_ofSizes_of_lt _ ho]

/-- Powers of a table with empty constant row represent the corresponding series powers. -/
theorem represents_pow {a : TermSeries} {a' : Series} (ha0 : a.getD 0 [] = [])
    (ha : Represents W d t c a a') (m : ℕ) :
        Represents W d t c (TermSeries.pow a m) (Series.pow a' m) := by
  induction m with
  | zero => exact represents_one W d t c
  | succ m ih =>
    have h := represents_mul W d t c ha ih
    constructor
    · intro n
      rw [getD_pow_succ a ha0]
      exact h.size n
    · intro T
      rw [getD_pow_succ a ha0]
      exact h.sum T

/-- Inversion at a unit plus a series uses the five powers of the negated series. -/
theorem represents_invOneAdd {a : TermSeries} {a' : Series} (ha0 : a.getD 0 [] = [])
    (ha : Represents W d t c a a') :
    Represents W d t c (TermSeries.invOneAdd a) (Series.inv (Series.one + a')) := by
  have hzero : (TermSeries.neg a).getD 0 [] = [] := by
    change (a.getD 0 []).map (fun x => (-x.1, x.2)) = []
    rw [ha0]
    rfl
  have hdiff : Series.one - (Series.one + a') = -a' := by
    simp
  rw [TermSeries.invOneAdd, TermSeries.powers, Series.inv, hdiff, ← sum_list_range]
  exact represents_sum W d t c _ _ _ (fun k _ =>
      represents_pow W d t c hzero (represents_neg W d t c ha) k)

/-- Substituting a table with an empty constant row represents series substitution. -/
theorem represents_subst {p : ℕ → TermSeries} {p' : ℕ → Series} {m : TermSeries} {m' : Series}
    (hp : ∀ k, Represents W d t c (p k) (p' k)) (hm0 : m.getD 0 [] = [])
    (hm : Represents W d t c m m') :
        Represents W d t c (TermSeries.subst p m) (Series.subst p' m') := by
  rw [TermSeries.subst, Series.subst, ← sum_list_range]
  exact represents_sum W d t c _ _ _ (fun k _ =>
    represents_mul W d t c (hp k) (represents_pow W d t c hm0 hm k))

/-- A product has an empty constant row whenever its first factor does. -/
private theorem getD_mul_zero {a b : TermSeries} (ha : a.getD 0 [] = []) :
    (TermSeries.mul a b).getD 0 [] = [] := by
  rw [getD_mul a b (by decide : 0 ≤ (4 : ℕ))]
  change joinTerms 0 (a.getD 0 []) (b.getD 0 []) ++ [] = []
  rw [ha]
  rfl

/-- Every pole iterate has an empty constant row if all substitution coefficients do. -/
private theorem getD_massSolution_zero {p : ℕ → TermSeries} (hp : ∀ k, (p k).getD 0 [] = []) (n :
    ℕ) :
    (TermSeries.massSolution p n).getD 0 [] = [] := by
  cases n with
  | zero => rfl
  | succ n =>
    have hs : (TermSeries.subst p (TermSeries.massSolution p n)).getD 0 [] = [] := by
      rw [TermSeries.subst, TermSeries.sum, getD_ofSizes _ (by decide : 0 ≤ (4 : ℕ))]
      apply List.flatMap_eq_nil_iff.mpr
      intro a ha
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
      exact getD_mul_zero (hp k)
    change ((TermSeries.subst p (TermSeries.massSolution p n)).getD 0 []).map (fun x => (-x.1,
        x.2)) = []
    rw [hs]
    rfl

/-- Each pole iteration preserves the correspondence between tables and series. -/
theorem represents_massSolution {p : ℕ → TermSeries} {p' : ℕ → Series}
    (hp0 : ∀ k, (p k).getD 0 [] = []) (hp : ∀ k, Represents W d t c (p k) (p' k)) (n : ℕ) :
    Represents W d t c (TermSeries.massSolution p n) ((fun m => -Series.subst p' m)^[n] 0) := by
  induction n with
  | zero =>
    constructor
    · intro n x hx
      by_cases hn : n ≤ 4
      · rw [TermSeries.massSolution, getD_ofSizes _ hn] at hx
        exact (List.not_mem_nil hx).elim
      · rw [TermSeries.massSolution, getD_ofSizes_of_lt _ (show 4 < n by omega)] at hx
        exact (List.not_mem_nil hx).elim
    · intro T
      rw [TermSeries.massSolution, getD_ofSizes _ (card_le_four T), sumOverNames_eq_evalOver,
          evalOver_nil]
      rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact represents_neg W d t c (represents_subst W d t c hp (getD_massSolution_zero hp0 n) ih)

end

end QED.FourLoop.GroupV.Word

end
