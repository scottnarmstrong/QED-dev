/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.FaceDefinitions
import QED.FourLoop.GroupV.HardLimit.RestSumsSupport
import QED.FourLoop.GroupV.HardLimit.SeriesLaws

/-!
# The recursion in the first block

`restSum_first_block`: the sum over the words behind a cut is a sum over the first block. The block
is closed, or a unit point, or it has one loose point: a slow photon, the transfer point or the
external vertex. By the Ward identity a loose photon and the transfer point have the factor `1 - A`,
where `A` is the sum of the vector parts of the hard words.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

open FirstBlock

attribute [local simp] Series.one_mul Series.zero_mul Series.mul_zero mem_allPoints mem_wordsUpTo
    hardSideSeries_empty hardVertexSeries_empty

-- Keep the bounded enumeration abstract when comparing the finite sums.
attribute [local irreducible] wordsUpTo

/-- The possible loose points of a block, with `none` for a block without one. -/
private def marks : Finset (Option (Point 4)) :=
  {none, some .unit, some .transfer, some .external} ∪ Finset.univ.image
      (fun i : Photon => some (.photon i))

/-- This set has all elements. -/
@[simp] private theorem mem_marks (x : Option (Point 4)) : x ∈ marks := by
  cases x with
  | none => simp [marks]
  | some y => cases y <;> simp [marks]

/-- The possible hard photons of a block with the set `W`. -/
private def cores (W : Finset Photon) : Finset (List Photon) :=
  if W = ∅ then {[]} else (irreducibleWords W).image List.ofFn

/-- The members of this set. -/
private theorem mem_cores {W : Finset Photon} {w : List Photon} : w ∈ cores W ↔ IsCore W w := by
  by_cases hW : W = ∅
  · simp [cores, IsCore, IsIrreducibleWord, hW]
  · simp only [cores, IsCore, hW, ite_false, false_and, false_or, Finset.mem_image,
      irreducibleWords, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro hw
      have hlen := IsCore.length (Or.inr hw)
      have sel {n : ℕ} (h : n = w.length) : ∃ f : Fin n → Photon, List.ofFn f = w := by
        subst n
        exact ⟨w.get, List.ofFn_get w⟩
      obtain ⟨f, rfl⟩ := sel hlen.symm
      exact ⟨f, hw, rfl⟩

/-- The places for the loose point. -/
private def slots (W : Finset Photon) (x : Option (Point 4)) : Finset ℕ :=
  match x with
  | none => if W = ∅ then ∅ else {0}
  | some _ => if W = ∅ then {0} else Finset.Ico 1 (2 * W.card)

/-- The members of this set. -/
private theorem mem_slots {W : Finset Photon} {x : Option (Point 4)} {p : ℕ} :
    p ∈ slots W x ↔ IsSlot W x p := by
  cases x <;> by_cases h : W = ∅ <;>
    simp [slots, IsSlot, h, Finset.nonempty_iff_ne_empty, Nat.one_le_iff_ne_zero,
        Nat.pos_iff_ne_zero]

/-- The conditions on the loose point `x` and the hard photons `W` of the first block. -/
private def Allowed (S : Finset Photon) (b : Bool) (O : Finset Photon) (q κ : Bool)
    (T : Finset Photon) (x : Option (Point 4)) (W : Finset Photon) : Prop :=
  W ⊆ S ∧ IsSlowPoint S x ∧ newPhotons O x ⊆ T \ W ∧
    (b = true → W.Nonempty ∨ (newPhotons O x).Nonempty) ∧
    (x = some .external → q = true) ∧ (x = some .transfer → κ = true)

/-- The words behind the first block with the photons `R`. -/
private def suffixes (c : Sides) (a : Side) (O : Finset Photon) (q κ : Bool) (x : Option (Point 4))
    (R : Finset Photon) : Finset PhotonWord :=
  (wordsUpTo 14).filter (IsRestWord c a false (openBehind O x) (isStillOpen q .external x)
    (isStillOpen κ .transfer x) R)

/-- The data of a word with its first block: the loose point, the hard photons, their word, the
place, the photons behind the block, and the rest of the word. -/
private abbrev Cut :=
  Σ _ : Option (Point 4), Σ _ : Finset Photon, Σ _ : List Photon, Σ _ : ℕ, Σ _ : Finset Photon,
      PhotonWord

/-- The photons that lie completely in a word, and the word. -/
private abbrev Tail := Σ _ : Finset Photon, PhotonWord

/-- The members of `suffixes` are words behind a cut. -/
private theorem isRestWord_of_mem_suffixes {c : Sides} {a : Side} {O : Finset Photon} {q κ : Bool}
    {R : Finset Photon} {x : Option (Point 4)} {v : PhotonWord} (hv : v ∈ suffixes c a O q κ x R) :
    IsRestWord c a false (openBehind O x) (isStillOpen q .external x) (isStillOpen κ .transfer x) R
        v := by
  exact (Finset.mem_filter.mp (show v ∈ (wordsUpTo 14).filter _ from hv)).2

/-- All data of words with their first block. -/
private def cuts (S : Finset Photon) (c : Sides) (a : Side) (b : Bool) (O : Finset Photon)
    (q κ : Bool) (T : Finset Photon) : Finset Cut :=
  marks.sigma fun x =>
    (T.powerset.filter (Allowed S b O q κ T x)).sigma fun W =>
      (cores W).sigma fun w =>
        ((slots W x).filter (HasBlockSides c a q O W w x)).sigma fun _ =>
          (((T \ W) \ newPhotons O x).powerset).sigma (suffixes c a O q κ x)

/-- The members of this set. -/
private theorem mem_cuts {S : Finset Photon} {c : Sides} {a : Side} {b : Bool} {O : Finset Photon}
    {q κ : Bool} {T W R : Finset Photon} {x : Option (Point 4)} {w : List Photon} {p : ℕ}
    {v : PhotonWord} :
    (⟨x, W, w, p, R, v⟩ : Cut) ∈ cuts S c a b O q κ T ↔
      W ⊆ T ∧ Allowed S b O q κ T x W ∧ IsCore W w ∧ IsSlot W x p ∧ HasBlockSides c a q O W w x p ∧
      R ⊆ (T \ W) \ newPhotons O x ∧ v.length ≤ 14 ∧
      IsRestWord c a false (openBehind O x) (isStillOpen q .external x) (isStillOpen κ .transfer x)
      R v := by
  simp only [cuts, Finset.mem_sigma, Finset.mem_filter, mem_marks, true_and, Finset.mem_powerset,
    mem_cores, mem_slots, suffixes, mem_wordsUpTo, and_assoc]

/-- All words behind a cut with photons in `T`. -/
private def tails (c : Sides) (a : Side) (b : Bool) (O : Finset Photon) (q κ : Bool)
    (T : Finset Photon) :
    Finset Tail :=
  T.powerset.sigma fun U => (wordsUpTo 14).filter (IsRestWord c a b O q κ U)

/-- The word from the data of its first block and the rest. -/
private def joinWord (O : Finset Photon) : Cut → Tail
  | ⟨x, W, w, p, R, v⟩ => ⟨W ∪ newPhotons O x ∪ R, blockWord w x p ++ v⟩

/-- The photons behind the block are not in the block. -/
private theorem cut_separate {T W F R : Finset Photon} (hR : R ⊆ (T \ W) \ F) :
    Disjoint (W ∪ F) R :=
  Finset.disjoint_left.mpr fun _ hp hr => by
    have hn := Finset.mem_sdiff.mp (hR hr)
    exact (Finset.mem_union.mp hp).elim (Finset.mem_sdiff.mp hn.1).2 hn.2

/-- The word from such data is a word behind the cut. -/
private theorem isRestWord_joinWord {S : Finset Photon} {c : Sides} {a : Side} {b : Bool}
    {O : Finset Photon} {q κ : Bool} {T : Finset Photon} {z : Cut} (hz : z ∈ cuts S c a b O q κ T)
    (hOS : Disjoint O S) (hOT : Disjoint O T) (hb : b = true → O = ∅)
    (hstart : b = true ∨ O.Nonempty) (ha : q = true → a = Side.after) :
    (joinWord O z).1 ⊆ T ∧ IsRestWord c a b O q κ (joinWord O z).1 (joinWord O z).2 := by
  rcases z with ⟨x, W, w, p, R, v⟩
  obtain ⟨hWT, ⟨hs, hx, hf, hbegin, hq, hk⟩, hw, hp, hsides, hR, _, hv⟩ := mem_cuts.mp hz
  have hU : W ∪ newPhotons O x ∪ R ⊆ T := Finset.union_subset
    (Finset.union_subset hWT (hf.trans Finset.sdiff_subset)) (hR.trans
      (Finset.sdiff_subset.trans Finset.sdiff_subset))
  exact ⟨hU, (isRestWord_append c a b q κ v hw hs hx hp hOS (hOT.mono_right hU)
    (cut_separate hR) hb hstart ha).mpr ⟨hbegin, hq, hk, hsides, hv⟩⟩

/-- The word determines the data. -/
private theorem joinWord_injective {S : Finset Photon} {c : Sides} {a : Side} {b : Bool}
    {O : Finset Photon} {q κ : Bool} {T : Finset Photon} {z z' : Cut}
    (hz : z ∈ cuts S c a b O q κ T) (hz' : z' ∈ cuts S c a b O q κ T) (hOS : Disjoint O S)
    (hOT : Disjoint O T) (hb : b = true → O = ∅) (hstart : b = true ∨ O.Nonempty)
    (ha : q = true → a = Side.after) (he : joinWord O z = joinWord O z') : z = z' := by
  have ht := (isRestWord_joinWord hz hOS hOT hb hstart ha).2
  have ht' := (isRestWord_joinWord hz' hOS hOT hb hstart ha).2
  rcases z with ⟨x, W, w, p, R, v⟩
  rcases z' with ⟨x', W', w', p', R', v'⟩
  obtain ⟨_, ⟨hs, hx, _, _, _, _⟩, hw, hp, _, hR, _, _⟩ := mem_cuts.mp hz
  obtain ⟨_, ⟨hs', hx', _, _, _, _⟩, hw', hp', _, hR', _, _⟩ := mem_cuts.mp hz'
  have heV := congrArg (fun u : Tail => u.2) he
  have heU := congrArg (fun u : Tail => u.1) he
  change blockWord w x p ++ v = blockWord w' x' p' ++ v' at heV
  change W ∪ newPhotons O x ∪ R = W' ∪ newPhotons O x' ∪ R' at heU
  have eScan := congrArg (blocksFrom S [] []) heV
  rw [blocksFrom_append (isFirstBlock_blockWord hw hs hx hp) (fun i _ => count_photon_le_two ht i),
    blocksFrom_append (isFirstBlock_blockWord hw' hs' hx' hp')
    (fun i _ => count_photon_le_two ht' i)] at eScan
  have hB := (List.cons.inj eScan).1
  have ⟨hc, hl, hi⟩ := hardNames_blockWord hw hs hx (IsSlot.le_length hw hp)
  have ⟨hc', hl', hi'⟩ := hardNames_blockWord hw' hs' hx' (IsSlot.le_length hw' hp')
  have ew : w = w' := hc.symm.trans ((congrArg (hardNames S) hB).trans hc')
  have ex : x = x' := by
    have h := hl.symm.trans ((congrArg (loosePoints S) hB).trans hl')
    have e := congrArg List.head? h
    cases x <;> cases x' <;> exact e
  subst w'
  subst x'
  have eW : W = W' := (IsCore.count hw).1.symm.trans (IsCore.count hw').1
  subst W'
  have ep : p = p' := by
    cases x with
    | none => exact hp.2.trans hp'.2.symm
    | some y => rw [← hi rfl, ← hi' rfl, hB]
  subst p'
  have hRR' := congrArg (fun s : Finset Photon => s \ (W ∪ newPhotons O x)) heU
  rw [Finset.union_sdiff_cancel_left (cut_separate hR),
    Finset.union_sdiff_cancel_left (cut_separate hR')] at hRR'
  subst R'
  have hv := List.append_cancel_left heV
  subst v'
  rfl

/-- Every word with a contribution different from zero comes from such data. -/
private theorem exists_joinWord {D : BlockNumbers} {S : Finset Photon} {c : Sides} {a : Side}
    {m : Side → Series} {b : Bool} {O : Finset Photon} {q κ : Bool} {V : PhotonWord → ℂ}
    {T : Finset Photon} {u : Tail} (hu : u ∈ tails c a b O q κ T) (hOS : Disjoint O S)
    (hb : b = true → O = ∅)
    (hstart : b = true ∨ O.Nonempty) (ha : q = true → a = Side.after)
    (hnz : wordWeight D S a m q V u.2 (T \ u.1) ≠ 0) :
    ∃ z ∈ cuts S c a b O q κ T, joinWord O z = u := by
  rcases u with ⟨U, u⟩
  have hu' : U ⊆ T ∧ u.length ≤ 14 ∧ IsRestWord c a b O q κ U u := by
    simpa [tails] using hu
  obtain ⟨hU, hlen, ht⟩ := hu'
  have hClosed : AllClosed S u := by
    intro i hi
    have h := ht.2.2.1 i
    rw [ite_eq_right (fun h => Finset.disjoint_left.mp hOS h hi)] at h
    split at h <;> omega
  obtain ⟨B, v, rfl, hB⟩ := exists_firstBlock (ne_nil_of_isRestWord ht hstart) hClosed
  have hscan := blocksFrom_append hB (fun i _ => count_photon_le_two ht i)
  have hL : (loosePoints S B).length ≤ 1 := by
    by_contra! h
    exact hnz (by simp [wordWeight, hscan, contractBlocks_eq_zero_of_loosePoints h])
  obtain ⟨W, w, x, p, hw, hs, hx, hp, rfl⟩ := exists_blockWord hB hL (fun i _ =>
    (List.Sublist.count_le (.photon i) (List.sublist_append_left B v)).trans
      (count_photon_le_two ht i))
  have hWF : W ∪ newPhotons O x ⊆ U := photons_subset hw ht.2.2.1
  let R := U \ (W ∪ newPhotons O x)
  have hUr : W ∪ newPhotons O x ∪ R = U := Finset.union_sdiff_of_subset hWF
  have hRf : R ⊆ (T \ W) \ newPhotons O x := by
    intro i hi
    obtain ⟨hiU, hiWF⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hU hiU,
      fun h => hiWF (Finset.mem_union_left _ h)⟩, fun h => hiWF (Finset.mem_union_right _ h)⟩
  have hOf : Disjoint O (W ∪ newPhotons O x ∪ R) := hUr ▸ ht.1
  rw [← hUr] at ht
  obtain ⟨hbegin, hq, hk, hsides, ht'⟩ :=
    (isRestWord_append c a b q κ v hw hs hx hp hOS hOf (cut_separate hRf) hb hstart ha).mp ht
  have hf : newPhotons O x ⊆ T \ W :=
    fun i hi => Finset.mem_sdiff.mpr ⟨hU (hWF (Finset.mem_union_right _ hi)),
      fun h => Finset.disjoint_left.mp (disjoint_newPhotons hs hx) h hi⟩
  have hvl : v.length ≤ 14 := by simp only [List.length_append] at hlen; omega
  refine ⟨⟨x, W, w, p, R, v⟩, mem_cuts.mpr ⟨Finset.subset_union_left.trans (hWF.trans hU),
    ⟨hs, hx, hf, hbegin, hq, hk⟩, hw, hp, hsides, hRf, hvl, ht'⟩, ?_⟩
  simp [joinWord, hUr]

/-- The sum over the words is a sum over the data. -/
private theorem restSum_eq_sum_cuts (D : BlockNumbers) (S : Finset Photon) (c : Sides) (a : Side)
    (m : Side → Series) (b : Bool) (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ)
    (T : Finset Photon) (hm : ∀ k, m k ∅ = 0) (hOS : Disjoint O S) (hOT : Disjoint O T)
    (hb : b = true → O = ∅) (hstart : b = true ∨ O.Nonempty) (ha : q = true → a = Side.after) :
    restSum D S c a m b O q κ V T =
    ∑ z ∈ cuts S c a b O q κ T, wordWeight D S a m q V (joinWord O z).2 (T \ (joinWord O z).1) := by
  change (∑ U ∈ T.powerset, ∑ v ∈ (wordsUpTo 14).filter (IsRestWord c a b O q κ U),
    wordWeight D S a m q V v (T \ U)) = _
  generalize hs : wordsUpTo 14 = shortWords
  have mem_short (v : PhotonWord) : v ∈ shortWords ↔ v.length ≤ 14 := by
    rw [← hs]
    exact mem_wordsUpTo
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero (fun z _ _ => joinWord O z) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro z hz hn
    obtain ⟨hU, ht⟩ := isRestWord_joinWord hz hOS hOT hb hstart ha
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr hU,
      Finset.mem_filter.mpr ⟨(mem_short _).mpr (length_le_of_wordWeight_ne_zero hm ht hn), ht⟩⟩
  · intro z hz _ z' hz' _ he
    exact joinWord_injective hz hz' hOS hOT hb hstart ha he
  · intro u hu hn
    have hu' : u ∈ tails c a b O q κ T := by
      unfold tails
      rw [hs]
      exact hu
    obtain ⟨z, hz, he⟩ := exists_joinWord hu' hOS hb hstart ha hn
    exact ⟨z, hz, he ▸ hn, he⟩

/-- The factor of a loose unit point is the mass shift of its side. -/
private def withUnit (m : Side → Series) (k : Side) (x : Option (Point 4)) (f : Series) : Series :=
  if x = some .unit then Series.mul (m k) f else f

/-- The sum over the rest of the word, with the factor of a loose unit point. -/
private def tailSum (D : BlockNumbers) (S : Finset Photon) (c : Sides) (a : Side)
    (m : Side → Series) (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ) (x : Option (Point 4))
    (z : PhotonWord) : Series :=
  withUnit m (currentSide a q) x
      (restSum D S c a m false (openBehind O x) (isStillOpen q .external x)
    (isStillOpen κ .transfer x) (fun y => V (z ++ y)))

/-- A product with a multiple of a series. -/
private theorem mul_scale (f g : Series) (r : ℂ) :
    Series.mul f (Series.scale r g) = Series.scale r (Series.mul f g) := by
  funext T
  simp only [Series.mul, Series.scale, Finset.mul_sum, mul_left_comm]

/-- The contribution of a word, by its first block and its rest. -/
private theorem wordWeight_joinWord {D : BlockNumbers} {S W : Finset Photon} {w : List Photon}
    {x : Option (Point 4)} {p : ℕ} {a : Side} {m : Side → Series} {q κ : Bool} {V : PhotonWord → ℂ}
    {v : PhotonWord} {L : Finset Photon} (hw : IsCore W w) (hs : W ⊆ S) (hx : IsSlowPoint S x)
    (hp : IsSlot W x p) (hc : ∀ i ∈ S, (blockWord w x p ++ v).count (.photon i) ≤ 2)
    (hk : v.count .transfer = (if isStillOpen κ .transfer x then 1 else 0)) :
    wordWeight D S a m q V (blockWord w x p ++ v) L =
    ((blockCoefficients D W w x p).map fun z => (z.1 * blockSign q x) *
      withUnit m (currentSide a q) x
        (wordWeight D S a m (isStillOpen q .external x) (fun y => V (z.2 ++ y)) v) L).sum := by
  rw [wordWeight, blocksFrom_append (isFirstBlock_blockWord hw hs hx hp) hc, contractBlocks.eq_2,
      blockReplacements_blockWord hw hs hx hp,
    transferSign_blockWord w x p v q κ hk, unitMasses_blockWord]
  generalize blockCoefficients D W w x p = R
  have hr (Y : PhotonWord → ℂ) :
      wordWeight D S a m (isStillOpen q .external x) Y v =
        Series.scale (transferSign (isStillOpen q .external x) v *
            contractBlocks D S Y (blocksFrom S [] [] v))
          (unitMasses m a (isStillOpen q .external x) v) := rfl
  induction R with
  | nil => simp
  | cons z R ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [left_distrib, right_distrib, ih]
    rw [withUnit, hr]
    by_cases h : x = some .unit
    · rw [ite_eq_left h, ite_eq_left h, mul_scale, Series.scale]
      ac_rfl
    · rw [ite_eq_right h, ite_eq_right h, Series.scale]
      ac_rfl

/-- The sum of the contributions of the rests is `tailSum`. -/
private theorem tailSum_eq (D : BlockNumbers) (S : Finset Photon) (c : Sides) (a : Side)
    (m : Side → Series) (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ) (x : Option (Point 4))
    (z : PhotonWord) (T : Finset Photon) :
    (∑ R ∈ T.powerset, ∑ v ∈ suffixes c a O q κ x R, withUnit m (currentSide a q) x
        (wordWeight D S a m (isStillOpen q .external x) (fun y => V (z ++ y)) v) (T \ R)) =
      tailSum D S c a m O q κ V x z T := by
  let f (R : Finset Photon) : Series := ∑ v ∈ suffixes c a O q κ x R,
    wordWeight D S a m (isStillOpen q .external x) (fun y => V (z ++ y)) v
  have hX : restSum D S c a m false (openBehind O x) (isStillOpen q .external x)
      (isStillOpen κ .transfer x)
        (fun y => V (z ++ y)) = sumOverParts f := by
    funext U
    simp only [restSum, sumOverParts, f, suffixes, Finset.sum_apply, wordWeight]
  by_cases h : x = some .unit
  · rw [tailSum, withUnit, ite_eq_left h, hX, ← sumOverParts_mul]
    simp only [withUnit, ite_eq_left h, sumOverParts, f, Series.mul_sum, Finset.sum_apply]
  · rw [tailSum, withUnit, ite_eq_right h, hX]
    simp only [withUnit, ite_eq_right h, sumOverParts, f, Finset.sum_apply]

/-- A finite sum and the sum of a list can be exchanged. -/
private theorem sum_swap_list {α β : Type} (s : Finset α) (l : List β) (f : α → β → ℂ) :
    (∑ a ∈ s, (l.map (f a)).sum) = (l.map fun b => ∑ a ∈ s, f a b).sum := by
  induction l <;> simp_all [Finset.sum_add_distrib]

/-- The value of the first block, if the rest has the values `F`. -/
private def blockEval (D : BlockNumbers) (W : Finset Photon) (w : List Photon)
    (x : Option (Point 4)) (p : ℕ) (F : PhotonWord → ℂ) : ℂ :=
  ((blockCoefficients D W w x p).map fun z => z.1 * F z.2).sum

/-- The contribution of the first blocks with the loose point `x` and the hard photons `W`. -/
private def firstAt (D : BlockNumbers) (S : Finset Photon) (c : Sides) (a : Side)
    (m : Side → Series) (b : Bool) (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ)
    (T : Finset Photon) (x : Option (Point 4)) (W : Finset Photon) : ℂ :=
  if Allowed S b O q κ T x W then
    ∑ w ∈ cores W, ∑ p ∈ (slots W x).filter (HasBlockSides c a q O W w x),
      blockEval D W w x p (fun z => blockSign q x *
        tailSum D S c a m O q κ V x z ((T \ W) \ newPhotons O x))
  else 0

/-- **The sum over the words is the sum over the first blocks.** -/
private theorem restSum_eq_firstAt (D : BlockNumbers) (S : Finset Photon) (c : Sides) (a : Side)
    (m : Side → Series) (b : Bool) (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ)
    (T : Finset Photon) (hm : ∀ k, m k ∅ = 0) (hOS : Disjoint O S) (hOT : Disjoint O T)
    (hb : b = true → O = ∅) (hstart : b = true ∨ O.Nonempty) (ha : q = true → a = Side.after) :
    restSum D S c a m b O q κ V T =
      ∑ x ∈ marks, ∑ W ∈ T.powerset, firstAt D S c a m b O q κ V T x W := by
  rw [restSum_eq_sum_cuts D S c a m b O q κ V T hm hOS hOT hb hstart ha]
  simp only [cuts, Finset.sum_sigma, firstAt, ← Finset.sum_filter, joinWord]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun W hW =>
    Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hWT, hs, hx, hf, hbegin, hq, hk⟩ := Finset.mem_filter.mp hW
  obtain ⟨hp, hsides⟩ := Finset.mem_filter.mp hp
  let L := (T \ W) \ newPhotons O x
  have hsplit (R : Finset Photon) : T \ (W ∪ newPhotons O x ∪ R) = L \ R := by
    ext i
    simp only [L, Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨fun ⟨hi, ⟨⟨hW, hF⟩, hR⟩⟩ => ⟨⟨⟨hi, hW⟩, hF⟩, hR⟩,
      fun ⟨⟨⟨hi, hW⟩, hF⟩, hR⟩ => ⟨hi, ⟨⟨hW, hF⟩, hR⟩⟩⟩
  calc
    _ = ∑ R ∈ L.powerset, ∑ v ∈ suffixes c a O q κ x R,
      ((blockCoefficients D W w x p).map fun z => (z.1 * blockSign q x) *
        withUnit m (currentSide a q) x
            (wordWeight D S a m (isStillOpen q .external x) (fun y => V (z.2 ++ y)) v)
          (L \ R)).sum := by
      refine Finset.sum_congr rfl fun R hR => Finset.sum_congr rfl fun v hv => ?_
      have hr := Finset.mem_powerset.mp hR
      have hu : W ∪ newPhotons O x ∪ R ⊆ T := Finset.union_subset
        (Finset.union_subset (Finset.mem_powerset.mp hWT) (hf.trans Finset.sdiff_subset))
        (hr.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
      have ht' := isRestWord_of_mem_suffixes hv
      have ht := (isRestWord_append c a b q κ v (mem_cores.mp hw) hs hx (mem_slots.mp hp) hOS
        (hOT.mono_right hu) (cut_separate hr) hb hstart ha).mpr ⟨hbegin, hq, hk, hsides, ht'⟩
      rw [hsplit R]
      exact wordWeight_joinWord (mem_cores.mp hw) hs hx (mem_slots.mp hp)
        (fun i _ => count_photon_le_two ht i) ht'.2.2.2.2.1
    _ = _ := by
      simp only [blockEval, sum_swap_list, ← Finset.mul_sum, tailSum_eq, mul_assoc, L]

/-- The sum of the numbers `g` over the hard photons `W` and the places of the loose point; it is
`1` for a loose point alone. -/
private def looseSum (f : LineFunction) (W : Finset Photon) (P : List Photon → ℕ → Prop) : ℂ :=
  if W = ∅ then (if P [] 0 then 1 else 0)
  else ∑ w ∈ irreducibleWords W, ∑ p ∈ Finset.Ico 1 (2 * W.card),
    if P (List.ofFn w) p then f (List.ofFn w) (p - 1) else 0

/-- The number of a loose point: `g` for a unit point, `v` for the others. -/
private def looseNumber (D : BlockNumbers) (y : Point 4) : LineFunction :=
  if y = .unit then D.g else D.v

/-- The contribution of the blocks with a loose point. -/
private theorem firstAt_some (D : BlockNumbers) (S : Finset Photon) (c : Sides) (a : Side)
    (m : Side → Series) (b : Bool) (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ)
    (T W : Finset Photon) (y : Point 4) :
    firstAt D S c a m b O q κ V T (some y) W =
    (if Allowed S b O q κ T (some y) W then
      looseSum (looseNumber D y) W (fun w p => HasBlockSides c a q O W w (some y) p) else 0) *
      (blockSign q (some y) * tailSum D S c a m O q κ V (some y) [y]
        ((T \ W) \ newPhotons O (some y))) := by
  by_cases H : Allowed S b O q κ T (some y) W
  · rw [firstAt, ite_eq_left H, ite_eq_left H]
    by_cases h : W = ∅
    · subst W
      by_cases hP : HasBlockSides c a q O ∅ [] (some y) 0
      · have hslot : ({0} : Finset ℕ).filter (HasBlockSides c a q O ∅ [] (some y)) = {0} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl
          exact hP
        simp [cores, slots, blockEval, blockCoefficients, looseSum, hP, hslot]
      · simp [cores, slots, blockEval, blockCoefficients, looseSum, hP]
    · simp only [h, cores, slots, blockEval, blockCoefficients, looseSum, ite_false]
      rw [Finset.sum_image (fun _ _ _ _ he => List.ofFn_injective he)]
      cases y <;> simp [looseNumber, Finset.sum_filter, Finset.sum_mul, ite_mul]
  · simp [firstAt, H]

/-- The term of a loose point without hard photons. At the beginning of a word it does not occur. -/
private def startSeries (b : Bool) : Series := if b then 0 else Series.one

/-- All photons of `W` are on the side that is read now. -/
private def IsSideOf (c : Sides) (a : Side) (q : Bool) (W : Finset Photon) : Prop :=
  ∀ i ∈ W, c i = currentSide a q

/-- All photons of `O` are crossing photons. -/
private def AllCrossing (c : Sides) (O : Finset Photon) : Prop := ∀ i ∈ O, c i = Side.crossing

/-- The condition on the side of the photon of the loose point. -/
private def IsPhotonSide (c : Sides) (a : Side) (q : Bool) (O : Finset Photon) (i : Photon) :
    Prop :=
  if i ∈ O then (q = true → c i = Side.before)
  else c i = currentSide a q ∨ (q = true ∧ c i = Side.crossing)

/-- The conditions on the sides for a block without loose point. -/
@[simp] private theorem hasBlockSides_none (c : Sides) (a : Side) (q : Bool) (O W : Finset Photon)
    (w : List Photon) (p : ℕ) :
    HasBlockSides c a q O W w none p ↔ IsSideOf c a q W := by simp [HasBlockSides, IsSideOf]

/-- The conditions on the sides for a loose unit point. -/
@[simp] private theorem hasBlockSides_unit (c : Sides) (a : Side) (q : Bool) (O W : Finset Photon)
    (w : List Photon) (p : ℕ) :
    HasBlockSides c a q O W w (some .unit) p ↔ IsSideOf c a q W := by simp [HasBlockSides, IsSideOf]

/-- The conditions on the sides for the transfer point. -/
@[simp] private theorem hasBlockSides_transfer (c : Sides) (a : Side) (q : Bool)
    (O W : Finset Photon)
    (w : List Photon) (p : ℕ) :
    HasBlockSides c a q O W w (some .transfer) p ↔ IsSideOf c a q W := by
      simp [HasBlockSides, IsSideOf]

/-- The conditions on the sides for the end of a photon. -/
@[simp] private theorem hasBlockSides_photon (c : Sides) (a : Side) (q : Bool) (O W : Finset Photon)
    (w : List Photon) (p : ℕ) (i : Photon) :
    HasBlockSides c a q O W w (some (.photon i)) p ↔ IsSideOf c a q W ∧ IsPhotonSide c a q O i := by
  simp [HasBlockSides, IsSideOf, IsPhotonSide, forall_and]

/-- The conditions on the sides for the external vertex. -/
@[simp] private theorem hasBlockSides_external (c : Sides) (a : Side) (q : Bool)
    (O W : Finset Photon)
    (w : List Photon) (p : ℕ) :
    HasBlockSides c a q O W w (some .external) p ↔
        (∀ i ∈ W, c i = sidesAt w p i) ∧ AllCrossing c O := by
  simp [HasBlockSides, AllCrossing, forall_and]

/-- The places inside of the hard photons are the lines of their word. -/
private theorem line_sum (f : LineFunction) (w : List Photon) :
    (∑ p ∈ Finset.Ico 1 w.length, f w (p - 1)) = sumOverLines f w := by
  unfold sumOverLines
  refine Finset.sum_nbij' (fun p => p - 1) (fun e => e + 1) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_Ico, Finset.mem_range] at hp ⊢
    omega
  · intro e he
    simp only [Finset.mem_Ico, Finset.mem_range] at he ⊢
    omega
  · intro p hp
    simp only [Finset.mem_Ico] at hp
    omega
  · intro e _
    omega
  · intro p _
    rfl

/-- If the conditions on the sides do not depend on the place, the sum over the places is a
coefficient of `hardSideSeries`. -/
private theorem loosePoints_side {S W : Finset Photon} {c : Sides} {a : Side} {q : Bool}
    (f g : LineFunction) (ρ : ℂ) (P : List Photon → ℕ → Prop) (G : Prop) [Decidable G] (hs : W ⊆ S)
    (hP : ∀ w p, P w p ↔ IsSideOf c a q W ∧ G)
    (hf : ∀ w, IsIrreducibleWord W w → ∀ p ∈ Finset.Ico 1 (2 * W.card),
      f w (p - 1) = ρ * g w (p - 1)) :
    looseSum f W P = if G then Series.one W +
        ρ * hardSideSeries g S c (currentSide a q) W else 0 := by
  by_cases hW : W = ∅
  · subst W
    simp [looseSum, hP, IsSideOf, Series.one]
  · by_cases hG : G
    · by_cases hc : IsSideOf c a q W
      · have eqP (w p) : P w p := (hP w p).mpr ⟨hc, hG⟩
        rw [looseSum, ite_eq_right hW, ite_eq_left hG, hardSideSeries,
          ite_eq_left (show W ⊆ S ∧ (∀ i ∈ W, c i = currentSide a q) from ⟨hs, hc⟩),
          show Series.one W = 0 by simp [Series.one, hW], zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hpw := (Finset.mem_filter.mp hw).2
        rw [← line_sum g (List.ofFn w), List.length_ofFn, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by rw [ite_eq_left (eqP _ _), hf _ hpw p hp]
      · have hcol : ¬ (W ⊆ S ∧ ∀ i ∈ W, c i = currentSide a q) := fun h => hc h.2
        rw [looseSum, ite_eq_right hW, ite_eq_left hG, hardSideSeries, ite_eq_right hcol]
        simp [hP, hc, Series.one, hW]
    · simp [looseSum, hW, hP, hG]

/-- The Ward identity for the place of the loose point. -/
private theorem wardIdentity_at {D : BlockNumbers} (hD : HasWardIdentity D) {W : Finset Photon}
    (hW : W.card ≤ 3) :
    ∀ w, IsIrreducibleWord W w → ∀ p ∈ Finset.Ico 1 (2 * W.card),
      D.v w (p - 1) = (-1 : ℂ) * D.a w (p - 1) := by
  intro w hw p hp
  rw [neg_one_mul, hD W w hw hW]
  have h := Finset.mem_Ico.mp hp
  rw [IsCore.length (Or.inr hw)]
  omega

/-- If a photon is not in `W`, there are at most three in `W`. -/
private theorem card_le_three {W : Finset Photon} {i : Photon} (hi : i ∉ W) : W.card ≤ 3 := by
  have ne : W ≠ Finset.univ := fun eq => hi (eq ▸ Finset.mem_univ i)
  have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ W, ne⟩)
  have h : W.card < 4 := by simpa using hcard
  omega

/-- The sum over the places of the external vertex is a coefficient of `hardVertexSeries`. -/
private theorem loosePoints_external (D : BlockNumbers) {S W O : Finset Photon} (c : Sides)
    (a : Side) (q : Bool) (hs : W ⊆ S) :
    looseSum D.v W (fun w p => HasBlockSides c a q O W w (some .external) p) =
      if AllCrossing c O then hardVertexSeries D S c W else 0 := by
  by_cases hW : W = ∅
  · subst W
    simp [looseSum]
  · by_cases h : AllCrossing c O <;>
      simp [looseSum, hW, h, hardVertexSeries, Pi.add_apply, Series.one, hs]

/-- At the beginning of a word a loose point alone does not count. -/
private theorem startSeries_add (b : Bool) (W : Finset Photon) (z : ℂ) (hz : W = ∅ → z = 0) :
    (if b = true → W.Nonempty then Series.one W + z else 0) = startSeries b W + z := by
  cases b <;> by_cases h : W = ∅ <;> simp [h, startSeries, Series.one, hz,
      Finset.nonempty_iff_ne_empty]

/-- The same for the external vertex. -/
private theorem startSeries_external (D : BlockNumbers) (S W : Finset Photon) (c : Sides)
    (b : Bool) :
    (if b = true → W.Nonempty then hardVertexSeries D S c W else 0) =
      (hardVertexSeries D S c - if b then Series.one else 0) W := by
  cases b <;> by_cases h : W = ∅ <;>
    simp [h, Series.one, Pi.sub_apply, Finset.nonempty_iff_ne_empty]

/-- The values of the words with the point `y` in front. -/
private theorem consValue_cons (V : PhotonWord → ℂ) (y : Point 4) :
    (fun v : PhotonWord => V (y :: v)) = consValue V y := rfl

section Evaluation
variable (D : BlockNumbers) (S : Finset Photon) (c : Sides) (a : Side) (m : Side → Series)
  (b : Bool) (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ) (T W : Finset Photon)
local notation "Y" => restSum D S c a m false
local notation "K" => currentSide a q
local notation "A" => hardSideSeries D.a S c K

/-- The blocks without loose point. -/
private theorem firstAt_none :
    firstAt D S c a m b O q κ V T none W =
      A W * Y O q κ V (T \ W) +
        (A W + hardSideSeries D.b S c K W) * Y O q κ (consValue V .unit) (T \ W) := by
  by_cases hW : W = ∅
  · subst W
    simp [firstAt, slots]
  · have hne := Finset.nonempty_iff_ne_empty.mpr hW
    by_cases hs : W ⊆ S
    · by_cases hc : IsSideOf c a q W
      · have hh : Allowed S b O q κ T none W := by simp [Allowed, hs, hne, IsSlowPoint, newPhotons]
        have hew (w) : (slots W none).filter (HasBlockSides c a q O W w none) = {0} := by
          ext
          simp only [Finset.mem_filter, hasBlockSides_none, hc, and_true, slots, hW, ite_false]
        rw [firstAt, ite_eq_left hh]
        simp only [hew, Finset.sum_singleton, cores, ite_eq_right hW, hardSideSeries,
          ite_eq_left (show W ⊆ S ∧ (∀ i ∈ W, c i = K) from ⟨hs, hc⟩)]
        rw [Finset.sum_image (fun _ _ _ _ he => List.ofFn_injective he)]
        simp [consValue_cons, blockEval, blockCoefficients, hW, blockSign, tailSum, withUnit,
            newPhotons, openBehind, isStillOpen,
          Finset.sum_add_distrib, add_mul, Finset.sum_mul]
      · have hcol : ¬ (W ⊆ S ∧ ∀ i ∈ W, c i = K) := fun h => hc h.2
        simp only [firstAt, hardSideSeries, ite_eq_right hcol, zero_mul, add_zero]
        split <;> simp [hc]
    · simp [firstAt, Allowed, hs, hardSideSeries]

/-- The blocks with a loose unit point. -/
private theorem firstAt_unit :
    firstAt D S c a m b O q κ V T (some .unit) W =
      (startSeries b W + hardSideSeries D.g S c K W) *
        Series.mul (m K) (Y O q κ (consValue V .unit)) (T \ W) := by
  rw [firstAt_some]
  by_cases hs : W ⊆ S
  · have hf := loosePoints_side (c := c) (a := a) (q := q) D.g D.g 1
      (fun w p => HasBlockSides c a q O W w (some .unit) p) True hs (by simp) (by simp)
    have he : Allowed S b O q κ T (some .unit) W ↔ (b = true → W.Nonempty) := by
      simp [Allowed, hs, IsSlowPoint, newPhotons]
    rw [looseNumber, ite_eq_left rfl, hf, ite_eq_left trivial, one_mul]
    simp only [he]
    rw [startSeries_add b W _ (fun h => by simp [h])]
    simp [consValue_cons, blockSign, tailSum, withUnit, isStillOpen, openBehind, newPhotons]
  · have hn : W ≠ ∅ := fun h => hs (h ▸ Finset.empty_subset _)
    cases b <;> simp [Allowed, hs, hardSideSeries, startSeries, hn, Series.one]

/-- The rest of the word behind the transfer point, with its factor. -/
private def transferTerm (read : Finset Photon → Bool → Bool → (PhotonWord → ℂ) → Series)
    (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ) : Series :=
  if κ then Series.scale (if q then -1 / 2 else 1 /
      2) (read O q false (consValue V .transfer)) else 0

/-- The blocks with the transfer point. The factor is `1 - A` by the Ward identity. -/
private theorem firstAt_transfer (hD : HasWardIdentity D) (hOS : Disjoint O S)
    (hb : b = true → O = ∅ ∧ (κ = true → q = true)) (hstart : b = true ∨ O.Nonempty) :
    firstAt D S c a m b O q κ V T (some .transfer) W =
        (Series.one W - A W) * transferTerm Y O q κ V (T \ W) := by
  rw [firstAt_some]
  cases κ with
  | false => simp [Allowed, transferTerm]
  | true =>
    by_cases hO : O = ∅
    · have hbt : b = true := hstart.resolve_right (by simp [hO])
      have hqt : q = true := (hb hbt).2 rfl
      simp [hO, hqt, tailSum, withUnit, isStillOpen, openBehind, transferTerm, Series.scale,
          restSum_external_eq_zero]
    · have hne := Finset.nonempty_iff_ne_empty.mpr hO
      have hb' : b = false := Bool.eq_false_iff.mpr (fun h => hO (hb h).1)
      by_cases hs : W ⊆ S
      · obtain ⟨i, hi⟩ := hne
        have hcard := card_le_three (fun h => Finset.disjoint_left.mp hOS hi (hs h))
        have hf := loosePoints_side (c := c) (a := a) (q := q) D.v D.a (-1)
          (fun w p => HasBlockSides c a q O W w (some .transfer) p) True hs (by simp)
            (wardIdentity_at hD hcard)
        rw [looseNumber, ite_eq_right (by decide : Point.transfer ≠ .unit), hf]
        cases q <;> simp [consValue_cons, Allowed, hs, hb', blockSign, tailSum, withUnit,
            IsSlowPoint, newPhotons,
          openBehind, isStillOpen, transferTerm, Series.scale, sub_eq_add_neg]
      · have hn : W ≠ ∅ := fun h => hs (h ▸ Finset.empty_subset _)
        simp [Allowed, hs, hardSideSeries, Series.one, hn]

/-- The rest of the word behind the first end of the photon `i`. -/
private def openingTerm (read : Finset Photon → Bool → Bool → (PhotonWord → ℂ) → Series) (c : Sides)
    (a : Side) (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ) (i : Photon) : Series :=
  if c i = currentSide a q ∨ (q = true ∧ c i =
      Side.crossing) then Series.mul (Series.single i)
      (read (insert i O) q κ (consValue V (.photon i)))
  else 0

/-- The rest of the word behind the second end of the photon `i`. -/
private def closingTerm (read : Finset Photon → Bool → Bool → (PhotonWord → ℂ) → Series) (c : Sides)
    (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ) (i : Photon) : Series :=
  if q = true → c i = Side.before then read (O.erase i) q κ (consValue V (.photon i)) else 0

/-- The blocks with an end of a photon. The factor is `1 - A` by the Ward identity. -/
private theorem firstAt_photon (hD : HasWardIdentity D) (hOS : Disjoint O S) (hb : b = true → O = ∅)
    (i : Photon) :
    firstAt D S c a m b O q κ V T (some (.photon i)) W =
      (Series.one W - A W) * ((if i ∈ (S ∪ O)ᶜ then openingTerm Y c a O q κ V i else 0) +
        (if i ∈ O then closingTerm Y c O q κ V i else 0)) (T \ W) := by
  rw [firstAt_some]
  by_cases hiS : i ∈ S
  · have hiO : i ∉ O := fun h => Finset.disjoint_left.mp hOS h hiS
    simp [Allowed, IsSlowPoint, hiS, hiO]
  · by_cases hs : W ⊆ S
    · have hcard := card_le_three (fun h => hiS (hs h))
      have hf := loosePoints_side (c := c) (a := a) (q := q) D.v D.a (-1)
        (fun w p => HasBlockSides c a q O W w (some (.photon i)) p) (IsPhotonSide c a q O i)
        hs (by simp) (wardIdentity_at hD hcard)
      rw [looseNumber, ite_eq_right (by simp : Point.photon i ≠ .unit), hf]
      by_cases hiO : i ∈ O
      · have hb' : b = false := Bool.eq_false_iff.mpr (fun h => Finset.notMem_empty i (hb h ▸ hiO))
        simp only [IsPhotonSide, ite_eq_left hiO, closingTerm]
        by_cases hc : q = true → c i = Side.before
        · simp only [ite_eq_left hc]
          simp [consValue_cons, Allowed, hs, IsSlowPoint, hiO, hiS, hb', newPhotons, blockSign,
              tailSum, withUnit,
            openBehind, isStillOpen, sub_eq_add_neg]
        · simp only [ite_eq_right hc]
          simp [hiO]
      · by_cases hc : c i = K ∨ (q = true ∧ c i = Side.crossing) <;>
          by_cases hj : i ∈ T \ W <;>
          simp [consValue_cons, Allowed, hs, IsSlowPoint, hiO, hiS, newPhotons, IsPhotonSide, hc,
              hj,
            blockSign, tailSum, withUnit, openBehind, isStillOpen, openingTerm,
                single_mul_apply_sdiff, sub_eq_add_neg]
    · have hn : W ≠ ∅ := fun h => hs (h ▸ Finset.empty_subset _)
      simp [Allowed, hs, hardSideSeries, Series.one, hn]

/-- The blocks with the external vertex. -/
private theorem firstAt_external :
    firstAt D S c a m b O q κ V T (some .external) W =
      if q = true ∧ AllCrossing c O then
        (hardVertexSeries D S c - if b then Series.one else 0) W *
          Y O false κ (consValue V .external) (T \ W)
      else 0 := by
  rw [firstAt_some]
  by_cases hs : W ⊆ S
  · have hf := loosePoints_external D (W := W) (O := O) c a q hs
    rw [looseNumber, ite_eq_right (by decide : Point.external ≠ .unit), hf]
    by_cases hq : q = true
    · by_cases hp : AllCrossing c O
      · have he : Allowed S b O q κ T (some .external) W ↔ (b = true → W.Nonempty) := by
          simp [Allowed, hs, hq, IsSlowPoint, newPhotons]
        simp only [he]
        rw [ite_eq_left hp, ite_eq_left (And.intro hq hp), startSeries_external]
        simp [consValue_cons, blockSign, tailSum, withUnit, openBehind, isStillOpen, newPhotons]
      · simp [hp]
    · simp [Allowed, hq]
  · have hn : W ≠ ∅ := fun h => hs (h ▸ Finset.empty_subset _)
    cases b <;> simp [Allowed, hs, hardVertexSeries, Pi.add_apply, Pi.sub_apply, Series.one, hn]

end Evaluation

/-- The sum over the loose points, by kinds of points. -/
private theorem sum_marks (f : Option (Point 4) → ℂ) :
    (∑ x ∈ marks, f x) = f none + f (some .unit) + f (some .transfer) + f (some .external) +
      ∑ i : Photon, f (some (.photon i)) := by
  have hd : Disjoint ({none, some .unit, some .transfer,
      some .external} : Finset (Option (Point 4)))
      (Finset.univ.image (fun i : Photon => some (.photon i))) := by
    rw [Finset.disjoint_left]
    simp
  rw [marks, Finset.sum_union hd,
      Finset.sum_image (fun _ _ _ _ h => Point.photon.inj (Option.some.inj h))]
  simp
  abel

/-- The sum over the photons: those that open, and those that are open. -/
private theorem sum_photons (S : Finset Photon)
    (Y : Finset Photon → Bool → Bool → (PhotonWord → ℂ) → Series) (c : Sides) (a : Side)
    (O : Finset Photon) (q κ : Bool) (V : PhotonWord → ℂ) (L : Finset Photon) :
    (∑ i : Photon, ((if i ∈ (S ∪ O)ᶜ then openingTerm Y c a O q κ V i else 0) +
      (if i ∈ O then closingTerm Y c O q κ V i else 0)) L) =
    ((∑ i ∈ (S ∪ O)ᶜ, openingTerm Y c a O q κ V i) +
      ∑ i ∈ O, closingTerm Y c O q κ V i) L := by
  have eopen (i : Photon) : (if i ∈ (S ∪ O)ᶜ then openingTerm Y c a O q κ V i else 0) L =
      (if i ∈ (S ∪ O)ᶜ then openingTerm Y c a O q κ V i L else 0) := by split <;> rfl
  have eclose (i : Photon) : (if i ∈ O then closingTerm Y c O q κ V i else 0) L =
      (if i ∈ O then closingTerm Y c O q κ V i L else 0) := by split <;> rfl
  have hf (U : Finset Photon) : Finset.univ.filter (fun i => i ∈ U) = U := by ext i; simp
  simp only [Pi.add_apply, eopen, eclose, Finset.sum_add_distrib, Finset.sum_apply,
    ← Finset.sum_filter, hf]

/-- **The recursion in the first block.** The first block leaves nothing or a unit point, or it has
a loose point: a unit point, an end of a photon, the transfer point or the external vertex. A loose
photon and the transfer point have the factor `1 - A`, where `A` is the sum of the vector parts of
the hard words. -/
theorem restSum_first_block (D : BlockNumbers) (hD : HasWardIdentity D) (S : Finset Photon)
    (c : Sides) (a : Side) (m : Side → Series) (hm : ∀ k, m k ∅ = 0) (b : Bool) (O : Finset Photon)
    (q κ : Bool) (V : PhotonWord → ℂ) (hOS : Disjoint O S)
    (hb : b = true → O = ∅ ∧ (κ = true → q = true)) (ha : q = true → a = Side.after)
    (hstart : b = true ∨ O.Nonempty) (T : Finset Photon) (hOT : Disjoint O T) :
    let k := currentSide a q
    let A := hardSideSeries D.a S c k
    let R := A + hardSideSeries D.b S c k +
      Series.mul ((if b then 0 else Series.one) + hardSideSeries D.g S c k) (m k)
    let Y := restSum D S c a m false
    restSum D S c a m b O q κ V T =
        (Series.mul A (Y O q κ V) + Series.mul R (Y O q κ (consValue V .unit)) +
      Series.mul (Series.one - A) (∑ i ∈ (S ∪ O)ᶜ,
          (if c i = k ∨ (q = true ∧ c i = Side.crossing) then
          Series.mul (Series.single i) (Y (insert i O) q κ (consValue V (.photon i))) else 0) +
        ∑ i ∈ O, (if q = true → c i =
            Side.before then Y (O.erase i) q κ (consValue V (.photon i)) else 0) +
        if κ then Series.scale (if q then -1 / 2 else 1 /
            2) (Y O q false (consValue V .transfer)) else 0) +
      if q = true ∧ ∀ i ∈ O, c i = Side.crossing then
        Series.mul (hardVertexSeries D S c -
            if b then Series.one else 0) (Y O false κ (consValue V .external)) else 0) T := by
  let Y := restSum D S c a m false
  let k := currentSide a q
  let A := hardSideSeries D.a S c k
  let B := hardSideSeries D.b S c k
  let G := hardSideSeries D.g S c k
  let P := (∑ i ∈ (S ∪ O)ᶜ, openingTerm Y c a O q κ V i) + ∑ i ∈ O, closingTerm Y c O q κ V i
  change restSum D S c a m b O q κ V T =
    (Series.mul A (Y O q κ V) + Series.mul (A + B +
      Series.mul (startSeries b + G) (m k)) (Y O q κ (consValue V .unit)) +
      Series.mul (Series.one - A) (P + transferTerm Y O q κ V) +
      if q = true ∧ (∀ i ∈ O, c i = Side.crossing) then
        Series.mul (hardVertexSeries D S c -
            if b then Series.one else 0) (Y O false κ (consValue V .external)) else 0) T
  rw [restSum_eq_firstAt D S c a m b O q κ V T hm hOS hOT (fun h => (hb h).1) hstart ha,
      Finset.sum_comm]
  have hrow (W : Finset Photon) : (∑ x ∈ marks, firstAt D S c a m b O q κ V T x W) =
      A W * Y O q κ V (T \ W) + (A W + B W) * Y O q κ (consValue V .unit) (T \ W) +
      (startSeries b W + G W) * Series.mul (m k) (Y O q κ (consValue V .unit)) (T \ W) +
      (Series.one W - A W) * (P + transferTerm Y O q κ V) (T \ W) +
      (if q = true ∧ AllCrossing c O then
        (hardVertexSeries D S c - if b then Series.one else 0) W *
          Y O false κ (consValue V .external) (T \ W) else 0) := by
    rw [sum_marks, firstAt_none, firstAt_unit,
        firstAt_transfer D S c a m b O q κ V T W hD hOS hb hstart,
      firstAt_external]
    simp_rw [firstAt_photon D S c a m b O q κ V T W hD hOS (fun h => (hb h).1), ← Finset.mul_sum,
      sum_photons]
    simp only [A, B, G, k, Y, P, Pi.add_apply, mul_add]
    abel
  simp only [hrow, Series.add_mul, Series.mul_assoc]
  by_cases hp : q = true ∧ AllCrossing c O
  · have hcol : q = true ∧ ∀ i ∈ O, c i = Side.crossing := hp
    simp only [ite_eq_left hp, ite_eq_left hcol, Pi.add_apply, Pi.sub_apply, Series.mul, add_mul,
        Finset.sum_add_distrib]
    abel
  · have hcol : ¬ (q = true ∧ ∀ i ∈ O, c i = Side.crossing) := hp
    simp only [ite_eq_right hp, ite_eq_right hcol, Pi.add_apply, Pi.sub_apply, Series.mul, add_mul,
        Finset.sum_add_distrib,
      Pi.zero_apply, add_zero]
    abel

end

end QED.FourLoop.GroupV.Word

end
