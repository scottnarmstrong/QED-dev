/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Chart
public import QED.FourLoop.ProperTime.LeadingPairs

/-!
# The powers of the ratios in a cell are not negative

`Layout.degree_nonneg_and_even`: in each chart, the monomial of a cell contains no negative power of
a ratio, and only even powers of the hard ratios. For a hard ratio this is the count of leading
pairs; for the others it is a count of slots inside a group of photons.
-/

@[expose] public section

open QED.DimReg.DilVal MeasureTheory Set
open scoped Classical

namespace QED.FourLoop.ProperTime

noncomputable section

variable {L : Layout}

/-- The sum of `g` over a list. -/
def listSum {α R : Type*} [AddMonoid R] (g : α → R) (xs : List α) : R :=
  (xs.map g).sum

/-- The list sum over `List.ofFn b` is the sum over the index. -/
theorem listSum_ofFn {α R : Type*} [AddCommMonoid R] {n : ℕ}
    (g : α → R) (b : Fin n → α) :
    listSum g (List.ofFn b) = ∑ i, g (b i) := by
  rw [listSum, List.map_ofFn, List.sum_ofFn]
  rfl

/-- List sums add under concatenation. -/
theorem listSum_append {α R : Type*} [AddMonoid R]
    (g : α → R) (xs ys : List α) :
    listSum g (xs ++ ys) = listSum g xs + listSum g ys := by
  simp [listSum, List.sum_append]

/-- The sum over a flattened list is the sum of the sums over its parts. -/
theorem listSum_flatten {α R : Type*} [AddMonoid R]
    (g : α → R) (xs : List (List α)) :
    listSum g xs.flatten = listSum (listSum g) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change listSum g (x ++ xs.flatten) = listSum g x + listSum (listSum g) xs
    rw [listSum_append, ih]

/-- The vectors supported on the photons of `s`. -/
private def coordinateSpace (s : PhotonSet) : Submodule ℝ Times :=
  Submodule.span ℝ (Set.range fun i : s => Layout.axis i)

/-- The unit vector of a photon of `s` is supported on `s`. -/
private theorem axis_mem_coordinateSpace {s : PhotonSet} {i : Photon} (hi : i ∈ s) :
    Layout.axis i ∈ coordinateSpace s :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- The coordinate subspace has one independent axis per selected photon. -/
private theorem coordinateSpace_finrank (s : PhotonSet) :
    Module.finrank ℝ (coordinateSpace s) = s.card := by
  have hi : LinearIndependent ℝ Layout.axis := Pi.linearIndependent_single_one Photon ℝ
  have hj : LinearIndependent ℝ (fun i : s => Layout.axis i) :=
    hi.comp ((↑) : s → Photon) Subtype.val_injective
  rw [coordinateSpace, finrank_span_eq_card hj, Fintype.card_coe]

/-- A gap whose photons all lie in `s` has its vector supported on `s`. -/
private theorem gapVec_mem_coordinateSpace {s : PhotonSet} {j : Fin L.gapCount}
    (h : L.active j ⊆ s) : L.gapVec j ∈ coordinateSpace s := by
  have he : L.gapVec j = ∑ i ∈ L.active j, Layout.axis i := by
    ext i
    by_cases hi : i ∈ L.active j
    · rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [Layout.gapVec, Layout.axis, hi]
      · intro k _ hki
        simp [Layout.axis, hki.symm]
      · exact fun hh => (hh hi).elim
    · rw [Finset.sum_apply, Finset.sum_eq_zero]
      · simp [Layout.gapVec, hi]
      · intro k hk
        have hki : i ≠ k := fun he => hi (he ▸ hk)
        simp [Layout.axis, hki]
  rw [he]
  exact Submodule.sum_mem _ fun i hi => axis_mem_coordinateSpace (h hi)

/-- An independent set of selected rows cannot exceed the dimension of their subspace. -/
private theorem basis_count_le (b : Photon → L.Slot)
    (hb : (Matrix.of (L.slotVec ∘ b) : Matrix Photon Photon ℝ).det ≠ 0)
    (S : Submodule ℝ Times) (p : L.Slot → Prop)
    (hp : ∀ x, p x → L.slotVec x ∈ S) :
    (Finset.univ.filter fun i => p (b i)).card ≤ Module.finrank ℝ S := by
  let s : Finset Photon := Finset.univ.filter fun i => p (b i)
  let row : s → S := fun i => ⟨L.slotVec (b i), hp _ (Finset.mem_filter.mp i.property).2⟩
  have hi : LinearIndependent ℝ (L.slotVec ∘ b) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hb
  have hs : LinearIndependent ℝ (S.subtype ∘ row) :=
    hi.comp ((↑) : s → Photon) Subtype.val_injective
  simpa only [Fintype.card_coe] using (hs.of_comp S.subtype).fintype_card_le_finrank

/-- `1` if `p x` holds, else `0`. -/
def countBit {α : Type*} (p : α → Prop) (x : α) : ℕ := if p x then 1 else 0

/-- A list sum of marks counts the marked indices. -/
private theorem listSum_mark_ofFn {α : Type*} {n : ℕ} (p : α → Prop)
    (b : Fin n → α) :
    listSum (countBit p) (List.ofFn b) = (Finset.univ.filter fun i => p (b i)).card := by
  rw [listSum_ofFn]
  simp [countBit]

/-- A property that never holds marks nothing. -/
theorem listSum_mark_false {α : Type*} (p : α → Prop) (v : List α)
    (hp : ∀ x, ¬ p x) : listSum (countBit p) v = 0 := by
  have he : countBit p = fun _ => 0 := by
    funext x
    simp [countBit, hp x]
  simp [he, listSum]

/-- Three slots with a nonzero minor with the gap `j` form a basis with it. -/
theorem minor_completion (J : Fin 3 → L.Slot) (j : Fin L.gapCount)
    (h : L.minor J j ≠ 0) :
    (Matrix.of (L.slotVec ∘ Fin.cons (Sum.inr j) J) : Matrix Photon Photon ℝ).det ≠ 0 := by
  simpa only [Fin.comp_cons, Layout.slotVec, Sum.elim_inr, Layout.minor] using h

/-- The list of the four slots of `minor_completion`. -/
theorem completion_slots (J : Fin 3 → L.Slot) (j : Fin L.gapCount) :
    List.ofFn (Fin.cons (Sum.inr j) J) = Sum.inr j :: List.ofFn J := by
  simp [List.ofFn_succ]

/-- The axes outside a hard cut are always slow. -/
private theorem coordinateSpace_le_slow (h : PhotonSet) (f : Finset (Fin L.gapCount)) :
    coordinateSpace hᶜ ≤ L.slowSpan h f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply Submodule.subset_span
  exact ⟨Sum.inl i, Finset.mem_compl.mp i.property, rfl⟩

/-- There are at most as many fast directions as short photons. -/
theorem fastDim_le_card (h : PhotonSet) (f : Finset (Fin L.gapCount)) :
    L.fastDim h f ≤ h.card := by
  have he := Submodule.finrank_mono (coordinateSpace_le_slow (L := L) h f)
  rw [coordinateSpace_finrank, Finset.card_compl] at he
  simp only [Fintype.card_fin] at he
  unfold Layout.fastDim
  omega

/-- The photons over a gap that `h` does not cover lie outside `h`. -/
private theorem active_subset_compl {h : PhotonSet} {j : Fin L.gapCount}
    (hj : j ∉ L.coveredGaps h) : L.active j ⊆ hᶜ := by
  intro i hi
  rw [Finset.mem_compl]
  intro hh
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Finset.mem_inter.mpr ⟨hi, hh⟩⟩⟩)

/-- At a matching cut the slow subspace is exactly the complementary axis space. -/
private theorem fastDim_coveredGaps (h : PhotonSet) : L.fastDim h (L.coveredGaps h) = h.card := by
  have he : L.slowSpan h (L.coveredGaps h) = coordinateSpace hᶜ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (coordinateSpace_le_slow h _)
    rintro _ ⟨i | j, hi, rfl⟩
    · exact axis_mem_coordinateSpace (Finset.mem_compl.mpr hi)
    · exact gapVec_mem_coordinateSpace (active_subset_compl hi)
  have hh : h.card ≤ 4 := by simpa using Finset.card_le_univ h
  rw [Layout.fastDim, he, coordinateSpace_finrank, Finset.card_compl, Fintype.card_fin]
  omega

/-- The number of fast slots in a list. -/
def quickCount (h : PhotonSet) (f : Finset (Fin L.gapCount)) (v : List L.Slot) : ℕ :=
  listSum (countBit (L.IsFast h f)) v

private theorem dim_le_basis_quickCount (h : PhotonSet) (f : Finset (Fin L.gapCount))
    (b : Photon → L.Slot)
    (hb : (Matrix.of (L.slotVec ∘ b) : Matrix Photon Photon ℝ).det ≠ 0) :
    L.fastDim h f ≤ quickCount h f (List.ofFn b) := by
  have hs := basis_count_le b hb (L.slowSpan h f) (fun x => ¬ L.IsFast h f x)
    (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩)
  have he := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => L.IsFast h f (b i))
  rw [quickCount, listSum_mark_ofFn, Layout.fastDim]
  have hcomp : (Finset.univ.filter fun i => L.IsFast h f (b i)).card +
      (Finset.univ.filter fun i => ¬ L.IsFast h f (b i)).card = 4 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using he
  apply Nat.sub_le_of_le_add
  refine hcomp.symm.le.trans (Nat.add_le_add_left ?_ _)
  convert hs using 2
  ext i
  simp

private theorem dim_le_triple_quickCount (h : PhotonSet) (f : Finset (Fin L.gapCount))
    (J : Fin 3 → L.Slot) (j : Fin L.gapCount) (hj : L.minor J j ≠ 0) :
    L.fastDim h f ≤ quickCount h f (List.ofFn J) + 1 := by
  have he := dim_le_basis_quickCount h f _ (minor_completion J j hj)
  rw [completion_slots] at he
  change L.fastDim h f ≤ countBit (L.IsFast h f) (Sum.inr j) + quickCount h f (List.ofFn J) at he
  have ht : countBit (L.IsFast h f) (Sum.inr j) ≤ 1 := by
    unfold countBit
    split <;> omega
  omega

private theorem dim_le_extra_quickCount (h : PhotonSet) (f : Finset (Fin L.gapCount))
    {v : List L.Slot} (hv : L.IsBasisPart v ∨ L.IsSourcePart v) :
    L.fastDim h f ≤ quickCount h f v := by
  rcases hv with ⟨b, rfl, hb⟩ | ⟨j, k, J, hn, rfl⟩
  · exact dim_le_basis_quickCount h f b hb
  · have hb := dim_le_basis_quickCount h f _ (minor_completion J k (right_ne_zero_of_mul hn))
    rw [completion_slots] at hb
    apply hb.trans
    change _ ≤ countBit (L.IsFast h f) (Sum.inr j) + quickCount h f (Sum.inr k :: List.ofFn J)
    exact Nat.le_add_left _ _

/-- Twice the number of short photons, short gaps and fast slots of a cell, minus the fast
directions of its determinants. -/
def hardExponent (a : L.Cell) (h : PhotonSet) (f : Finset (Fin L.gapCount)) : ℤ :=
  2 * ((h.card : ℤ) + (f.card : ℤ) + quickCount h f (L.parts a).flatten -
    ((L.parts a).length + 2) * (L.fastDim h f : ℤ))

/-- Restrict the cell's ends to the pairs that attain the one-slot loss. -/
private theorem hard_cut_count (a : L.Cell) (h : PhotonSet)
    (f : Finset (Fin L.gapCount)) :
    ∃ p : ℕ, (L.parts a).length * L.fastDim h f ≤ quickCount h f (L.parts a).flatten + p ∧
      2 * L.fastDim h f + p ≤ h.card + f.card ∧
      (2 * L.fastDim h f + p = h.card + f.card → f = L.coveredGaps h) := by
  let q : Fin a.pairCount → ℕ := fun i => quickCount h f (List.ofFn (a.triple i))
  let D := L.fastDim h f
  let s : Finset (Fin a.pairCount) := Finset.univ.filter fun i => q i + 1 = D
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp)).symm
  let ends : (Fin s.card × Bool) ↪ Fin L.gapCount :=
    ⟨fun x => a.ends ((e x.1).val, x.2), fun x y he => by
      have he := a.ends.injective he
      apply Prod.ext
      · exact e.injective (Subtype.ext (congrArg Prod.fst he))
      · exact congrArg (fun z : Fin a.pairCount × Bool => z.2) he⟩
  have he := L.leadingPairs_card h f s.card ends (fun i => by
    refine ⟨a.triple (e i), a.minor_ne_zero (e i), ?_⟩
    have hi := (Finset.mem_filter.mp (e i).property).2
    simpa only [q, quickCount, listSum_mark_ofFn] using hi)
  have hpair : a.pairCount * D ≤ (∑ i, q i) + s.card := by
    calc
      a.pairCount * D = ∑ _i : Fin a.pairCount, D := by simp
      _ ≤ ∑ i, (q i + if q i + 1 = D then 1 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : D ≤ q i + 1 :=
          dim_le_triple_quickCount h f _ _ (left_ne_zero_of_mul (a.minor_ne_zero i))
        split <;> omega
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_boole]; rfl
  have hextra : a.extra.length * D ≤ listSum (quickCount h f) a.extra := by
    have aux : ∀ xs : List (List L.Slot), (∀ v ∈ xs, L.IsBasisPart v ∨ L.IsSourcePart v) →
        xs.length * D ≤ listSum (quickCount h f) xs := by
      intro xs
      induction xs with
      | nil => simp [listSum]
      | cons v xs ih =>
        intro hg
        have hv := dim_le_extra_quickCount h f (hg v (by simp))
        have ht := ih fun w hw => hg w (List.mem_cons_of_mem _ hw)
        simpa only [List.length_cons, Nat.add_mul, one_mul, listSum,
          List.map_cons, List.sum_cons, Nat.add_comm] using Nat.add_le_add ht hv
    exact aux _ a.extra_spec
  refine ⟨s.card, ?_, he.2.1, fun hEq => (he.2.2 hEq).2⟩
  change ((L.parts a).length * D ≤ listSum (countBit (L.IsFast h f)) (L.parts a).flatten + s.card)
  rw [listSum_flatten]
  change (L.parts a).length * D ≤ listSum (quickCount h f) (L.parts a) + s.card
  rw [Layout.parts, List.length_append, List.length_ofFn, Nat.add_mul, listSum_append, listSum_ofFn]
  change a.pairCount * D + a.extra.length * D ≤ (∑ i, q i) + _ + s.card
  omega

/-- The count of leading pairs leaves two powers at every mismatching hard cut. -/
theorem hardExponent_lower (a : L.Cell) (h : PhotonSet)
    (f : Finset (Fin L.gapCount)) :
    2 * (if f = L.coveredGaps h then 0 else 1) ≤ hardExponent a h f := by
  obtain ⟨p, hp, hr, he⟩ := hard_cut_count a h f
  have hp' : ((L.parts a).length : ℤ) * (L.fastDim h f : ℤ) ≤
      (quickCount h f (L.parts a).flatten : ℤ) + (p : ℤ) := by exact_mod_cast hp
  have hr' : 2 * (L.fastDim h f : ℤ) + (p : ℤ) ≤ (h.card : ℤ) + (f.card : ℤ) := by
    exact_mod_cast hr
  simp only [hardExponent, add_mul]
  split
  · omega
  · rename_i hf
    have hs : 2 * L.fastDim h f + p < h.card + f.card := lt_of_le_of_ne hr (hf ∘ he)
    have hs' : 2 * (L.fastDim h f : ℤ) + (p : ℤ) < (h.card : ℤ) + (f.card : ℤ) := by
      exact_mod_cast hs
    omega

/-- The gaps over which only photons of `s` are open. -/
def internal (s : PhotonSet) : Finset (Fin L.gapCount) :=
  Finset.univ.filter fun j => L.active j ⊆ s

/-- The photons of `s` and the gaps with photons in `s` only. -/
private def softSlot (s : PhotonSet) : L.Slot → Prop
  | .inl i => i ∈ s
  | .inr j => j ∈ internal s

/-- The power of a large ratio in a slot, up to sign: `2` for a photon of `s`, `1` for a gap inside
`s`. -/
def softWeight (s : PhotonSet) : L.Slot → ℕ
  | .inl i => if i ∈ s then 2 else 0
  | .inr j => countBit (fun j => j ∈ internal (L := L) s) j

private theorem softSlot_mem_coordinateSpace (s : PhotonSet) (x : L.Slot)
    (hx : softSlot s x) : L.slotVec x ∈ coordinateSpace s := by
  cases x with
  | inl i => exact axis_mem_coordinateSpace hx
  | inr j => exact gapVec_mem_coordinateSpace (Finset.mem_filter.mp hx).2

private theorem softWeight_le_marks (s : PhotonSet) (v : List L.Slot) :
    listSum (softWeight s) v ≤ 2 * listSum (countBit (softSlot s)) v := by
  have h (x : L.Slot) : softWeight s x ≤ 2 * countBit (softSlot s) x := by
    cases x with
    | inl i => by_cases hi : i ∈ s <;> simp [softWeight, softSlot, countBit, hi]
    | inr j => by_cases hj : j ∈ internal (L := L) s <;> simp [softWeight, softSlot, countBit, hj]
  induction v with
  | nil => simp [listSum]
  | cons x v ih =>
    change softWeight s x + listSum (softWeight s) v ≤
      2 * (countBit (softSlot s) x + listSum (countBit (softSlot s)) v)
    have := h x
    omega

private theorem soft_marks_basis (s : PhotonSet) (b : Photon → L.Slot)
    (hb : (Matrix.of (L.slotVec ∘ b) : Matrix Photon Photon ℝ).det ≠ 0) :
    listSum (countBit (softSlot s)) (List.ofFn b) ≤ s.card := by
  rw [listSum_mark_ofFn, ← coordinateSpace_finrank s]
  exact basis_count_le b hb _ _ (softSlot_mem_coordinateSpace s)

private theorem soft_marks_completion (s : PhotonSet) (J : Fin 3 → L.Slot) (j : Fin L.gapCount)
    (hj : L.minor J j ≠ 0) :
    softWeight s (Sum.inr j) + listSum (countBit (softSlot s)) (List.ofFn J) ≤ s.card := by
  have hb := soft_marks_basis s _ (minor_completion J j hj)
  rw [completion_slots] at hb
  exact hb

private theorem softWeight_part (s : PhotonSet) (a : L.Cell) {v : List L.Slot}
    (hv : v ∈ L.parts a) : listSum (softWeight s) v ≤ 2 * s.card := by
  rw [Layout.parts, List.mem_append, List.mem_ofFn] at hv
  rcases hv with ⟨i, rfl⟩ | hv
  · have h := soft_marks_completion s _ _ (left_ne_zero_of_mul (a.minor_ne_zero i))
    have hw := softWeight_le_marks s (List.ofFn (a.triple i))
    omega
  · rcases a.extra_spec v hv with ⟨b, rfl, hb⟩ | ⟨j, k, J, hn, rfl⟩
    · exact (softWeight_le_marks s _).trans (Nat.mul_le_mul_left 2 (soft_marks_basis s b hb))
    · have hj := soft_marks_completion s J j (left_ne_zero_of_mul hn)
      have hk := soft_marks_completion s J k (right_ne_zero_of_mul hn)
      have hw := softWeight_le_marks s (List.ofFn J)
      change softWeight s (Sum.inr j) + (softWeight s (Sum.inr k) +
        listSum (softWeight s) (List.ofFn J)) ≤ _
      omega

/-- Each photon starts at a different gap, which is external if the photon is external. -/
private theorem internal_card_le (s : PhotonSet) : (internal (L := L) s).card ≤ 5 + s.card := by
  have he (i : Photon) : ∃ j : Fin L.gapCount, L.gapPos j = L.endPos (Sum.inl i) :=
    (L.mem_range_gapPos (L.endPos (Sum.inl i))).mpr ⟨i, le_rfl, L.endPos_lt i⟩
  choose start hstart using he
  have hinj : Function.Injective start := by
    intro i j hij
    have h := congrArg L.gapPos hij
    rw [hstart, hstart] at h
    exact Sum.inl.inj (L.endPos.injective h)
  have hcount : sᶜ.card ≤ (internal (L := L) s)ᶜ.card := by
    refine Finset.card_le_card_of_injOn start ?_ hinj.injOn
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_compl] at hi ⊢
    intro hh
    have ha : i ∈ L.active (start i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hstart]; exact ⟨le_rfl, L.endPos_lt i⟩⟩
    exact hi ((Finset.mem_filter.mp hh).2 ha)
  rw [Finset.card_compl, Finset.card_compl] at hcount
  simp only [Fintype.card_fin] at hcount
  have hm := L.gapCount_le
  have hi : (internal (L := L) s).card ≤ L.gapCount := by
    simpa using Finset.card_le_univ (internal (L := L) s)
  have hs : s.card ≤ 4 := by simpa using Finset.card_le_univ s
  omega

private theorem listSum_le_length_mul {α : Type*} (g : α → ℕ) (v : List α) (n : ℕ)
    (h : ∀ x ∈ v, g x ≤ n) : listSum g v ≤ v.length * n := by
  induction v with
  | nil => simp [listSum]
  | cons x v ih =>
    simp only [listSum, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    exact (Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))).trans_eq
      (Nat.add_comm _ _)

/-- The power of a ratio that makes the photons of `s` long, in the monomial of a cell. -/
def softExponent (a : L.Cell) (s : PhotonSet) : ℤ :=
  4 - ((internal (L := L) s).card : ℤ) -
    ((listSum (softWeight s) (L.parts a).flatten : ℕ) : ℤ) +
    ((L.parts a).length + 1) * (2 * (s.card : ℤ))

/-- The clearing fourth powers and the independent row counts pay for all soft weights. -/
private theorem softExponent_nonneg (a : L.Cell) {s : PhotonSet} (hs : s.Nonempty) :
    0 ≤ softExponent a s := by
  have hg := internal_card_le (L := L) s
  have hb := listSum_le_length_mul (fun b => listSum (softWeight s) b) (L.parts a)
    (2 * s.card) (fun _ => softWeight_part s a)
  have hb' : ((listSum (softWeight s) (L.parts a).flatten : ℕ) : ℤ) ≤
      ((L.parts a).length : ℤ) * (2 * (s.card : ℤ)) := by
    rw [listSum_flatten]
    exact_mod_cast hb
  have hg' : ((internal (L := L) s).card : ℤ) ≤ 5 + (s.card : ℤ) := by exact_mod_cast hg
  have hs' : (1 : ℤ) ≤ s.card := by exact_mod_cast Finset.Nonempty.card_pos hs
  unfold softExponent
  rw [add_mul, one_mul]
  omega

private theorem listSum_cast_mul {α : Type*} (g : α → ℕ) (v : List α) (k : ℤ) :
    listSum (fun x => k * (g x : ℤ)) v = k * ((listSum g v : ℕ) : ℤ) := by
  induction v with
  | nil => simp [listSum]
  | cons x v ih =>
    change k * (g x : ℤ) + listSum (fun x => k * (g x : ℤ)) v =
      k * ((g x + listSum g v : ℕ) : ℤ)
    rw [ih, Nat.cast_add, mul_add]

/-- The marks of a set count its elements. -/
theorem sum_countBit_mem {α : Type*} [Fintype α] (s : Finset α) :
    (∑ j, countBit (· ∈ s) j) = s.card := by
  calc
    _ = ∑ j, if j ∈ s then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ s <;> simp [countBit, hj]
    _ = _ := by simp

/-- The soft weights of all photons. -/
theorem sum_softWeight_axis (s : PhotonSet) :
    (∑ j : Photon, softWeight (L := L) s (Sum.inl j)) = 2 * s.card := by
  calc
    _ = ∑ j : Photon, 2 * countBit (· ∈ s) j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ s <;> simp [softWeight, countBit, hj]
    _ = _ := by rw [← Finset.mul_sum, sum_countBit_mem]

/-- The soft weights of all gaps. -/
theorem sum_softWeight_gap (s : PhotonSet) :
    (∑ j : Fin L.gapCount, softWeight s (Sum.inr j)) = (internal (L := L) s).card :=
  sum_countBit_mem _

/-- In a hard group the cleared degree is the matching-cut exponent. -/
theorem degree_hard (a : L.Cell) (C : Chart) (i : Photon) (hi : i ∈ C.hard) :
    L.degree a C i = hardExponent a (C.group i) (L.coveredGaps (C.group i)) := by
  let s := C.group i
  have he (x : L.Slot) : L.slotOrder C i x = 2 * (countBit (L.IsFast s (L.coveredGaps s)) x : ℤ) :=
      by
    cases x with
    | inl j => by_cases hj : j ∈ C.group i <;> simp [s, Layout.slotOrder, Layout.IsFast, hi,
        countBit, hj]
    | inr j => by_cases hj : j ∈ L.coveredGaps (C.group i) <;> simp [s, Layout.slotOrder,
        Layout.IsFast, hi, countBit, hj]
  simp only [Layout.degree, hi, ite_true]
  rw [funext he]
  have ht : (∑ j : Photon, (countBit (L.IsFast s (L.coveredGaps s)) (Sum.inl j) : ℤ)) = s.card := by
    exact_mod_cast sum_countBit_mem s
  have hu : (∑ j : Fin L.gapCount, (countBit (L.IsFast s (L.coveredGaps s)) (Sum.inr j) : ℤ)) =
      (L.coveredGaps s).card := by
    exact_mod_cast sum_countBit_mem (L.coveredGaps s)
  simp only [← Finset.mul_sum, ht, hu]
  change _ + listSum (fun x => 2 * (countBit (L.IsFast s (L.coveredGaps s)) x :
      ℤ)) (L.parts a).flatten - _ = _
  rw [listSum_cast_mul, hardExponent, fastDim_coveredGaps]
  unfold quickCount
  ring

/-- A soft degree counts the weighted slots supported on its photon group. -/
theorem degree_soft (a : L.Cell) (C : Chart) (i : Photon) (hi : i ∉ C.hard) :
    L.degree a C i = softExponent a (C.group i) := by
  let s := C.group i
  have he (x : L.Slot) : L.slotOrder C i x = (-1) * (softWeight s x : ℤ) := by
    cases x with
    | inl j => by_cases hj : j ∈ C.group i <;> simp [s, Layout.slotOrder, softWeight, hi, hj]
    | inr j => by_cases hj : L.active j ⊆ C.group i <;>
        simp [s, Layout.slotOrder, softWeight, internal, countBit, hi, hj]
  simp only [Layout.degree, hi, ite_false]
  rw [funext he]
  have ht : (∑ j : Photon, (softWeight (L := L) s (Sum.inl j) : ℤ)) = 2 * (s.card : ℤ) := by
    exact_mod_cast sum_softWeight_axis (L := L) s
  have hu : (∑ j : Fin L.gapCount, (softWeight s (Sum.inr j) : ℤ)) = (internal (L := L) s).card :=
      by
    exact_mod_cast sum_softWeight_gap (L := L) s
  simp only [← Finset.mul_sum, ht, hu]
  change _ + listSum (fun x => (-1) * (softWeight s x : ℤ)) (L.parts a).flatten - _ = _
  rw [listSum_cast_mul, softExponent]
  ring

/-- **The monomial of a cell has no negative power of a ratio**, and even powers of hard ratios. -/
theorem Layout.degree_nonneg_and_even (L : Layout) (a : L.Cell) (C : Chart) (i : Photon) :
    0 ≤ L.degree a C i ∧ (i ∈ C.hard → Even (L.degree a C i)) := by
  by_cases hi : i ∈ C.hard
  · rw [degree_hard a C i hi]
    refine ⟨?_, fun _ => ?_⟩
    · simpa using hardExponent_lower a (C.group i) (L.coveredGaps (C.group i))
    · unfold hardExponent
      exact ⟨_, two_mul _⟩
  · rw [degree_soft a C i hi]
    exact ⟨softExponent_nonneg a (C.nonempty i), fun hx => (hi hx).elim⟩

end

end QED.FourLoop.ProperTime

end
