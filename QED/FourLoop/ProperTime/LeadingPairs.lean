/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Layout
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# How many pairs of gaps can be contracted at full size

Fix a set `h` of photons and a set `f` of gaps. `Layout.leadingPairs_card`: if `p` disjoint pairs of
gaps are all leading pairs, then `p` plus the number of fast directions is at most the number of
fast gaps, and `2 * fastDim + p ≤ h.card + f.card`. Equality holds only if `f` is the set of gaps
covered by `h`.

The proof looks at the runs of neighbouring fast gaps along the electron line. The photon ends in
fast directions lie at the ends of fast gaps, and a run that has a photon end at each vertex
contains a gap without a partner.
-/

@[expose] public section

open QED.DimReg.DilVal Finset
open scoped Classical

namespace QED.FourLoop.ProperTime

noncomputable section

namespace Layout

variable (L : Layout)

/-- The space of rows has one coordinate per photon. -/
private theorem finrank_times : Module.finrank ℝ Times = 4 := by
  simp [Times, Photon]

/-- Expand a vector in the coordinate axes on which it is supported. -/
private theorem axis_sum (B : PhotonSet) (v : Times) (hv : ∀ i ∉ B, v i = 0) :
    (∑ i : B, v i • axis (i : Photon)) = v := by
  calc
    (∑ i : B, v i • axis (i : Photon)) = ∑ i ∈ B, v i • axis i :=
      Finset.sum_coe_sort B (fun i : Photon => v i • axis i)
    (∑ i ∈ B, v i • axis i) = ∑ i : Photon, v i • axis i :=
      Finset.sum_subset (subset_univ B) (fun i _ hi => by simp [hv i hi])
    _ = v := by
      simp_rw [axis, ← Pi.single_smul', smul_eq_mul, mul_one]
      exact LinearMap.sum_single_apply (fun _ : Photon => ℝ) v

/-- The axis of a photon outside `h` is one of the slow generators. -/
private theorem axis_mem_slowSpan (h : PhotonSet) (f : Finset (Fin L.gapCount)) {i : Photon} (hi :
    i ∉ h) :
    axis i ∈ L.slowSpan h f :=
  Submodule.subset_span ⟨Sum.inl i, hi, rfl⟩

/-- A gap outside `f` is one of the slow generators. -/
private theorem gapVec_mem_slowSpan (h : PhotonSet) (f : Finset (Fin L.gapCount)) {j :
    Fin L.gapCount} (hj : j ∉ f) :
    L.gapVec j ∈ L.slowSpan h f :=
  Submodule.subset_span ⟨Sum.inr j, hj, rfl⟩

/-- Select actual axes giving a basis of the quotient by the slow span. -/
private theorem choose_axes (h : PhotonSet) (f : Finset (Fin L.gapCount)) :
    ∃ B : PhotonSet, B ⊆ h ∧ B.card = L.fastDim h f ∧
      ∀ v : Times, v ∈ L.slowSpan h f → (∀ i ∉ B, v i = 0) → v = 0 := by
  let S := L.slowSpan h f
  let v : Photon → Times ⧸ S := S.mkQ ∘ axis
  have haxis : Submodule.span ℝ (Set.range axis) = ⊤ := by
    have hbasis : (Pi.basisFun ℝ Photon : Photon → Times) = axis :=
      funext fun i => Pi.basisFun_apply ℝ Photon i
    rw [← hbasis]
    exact (Pi.basisFun ℝ Photon).span_eq
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    change Submodule.span ℝ (Set.range (S.mkQ ∘ axis)) = ⊤
    rw [Set.range_comp, Submodule.span_image, haxis, Submodule.map_top, Submodule.range_mkQ]
  have hempty : LinearIndepOn ℝ v (∅ : Set Photon) := by simp
  obtain ⟨b, -, -, hbspan, hbind⟩ :=
    exists_linearIndepOn_extension hempty (Set.empty_subset (Set.univ : Set Photon))
  let B : PhotonSet := b.toFinset
  have hb : (B : Set Photon) = b := Set.coe_toFinset b
  have hind : LinearIndependent ℝ (fun i : B => v i) := by
    change LinearIndepOn ℝ v (B : Set Photon)
    rwa [hb]
  have hBspan : Submodule.span ℝ (Set.range (fun i : B => v i)) = ⊤ := by
    have hrange : Set.range (fun i : B => v i) = v '' (B : Set Photon) := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
    apply le_antisymm le_top
    rw [hrange, hb, ← hspan, Submodule.span_le]
    rwa [Set.image_univ] at hbspan
  have hdim : Module.finrank ℝ (Times ⧸ S) = L.fastDim h f := by
    have hr := S.finrank_quotient_add_finrank
    rw [finrank_times] at hr
    change _ = 4 - Module.finrank ℝ S
    omega
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i hi
    by_contra hih
    have hz : v i = 0 := by
      change S.mkQ (axis i) = 0
      simpa using L.axis_mem_slowSpan h f hih
    exact hind.ne_zero ⟨i, hi⟩ hz
  · have hr := finrank_span_eq_card hind
    rw [hBspan, finrank_top, hdim, Fintype.card_coe] at hr
    exact hr.symm
  · intro x hx hsupp
    have hqx : S.mkQ x = 0 := by simpa using hx
    have hsum : (∑ i : B, x i • v i) = 0 := by
      simpa only [v, Function.comp_apply, map_sum, map_smul, hqx] using
        congrArg S.mkQ (axis_sum B x hsupp)
    have hcoef := linearIndependent_iff'.mp hind univ (fun i : B => x i) hsum
    ext i
    change x i = 0
    by_cases hi : i ∈ B
    · exact hcoef ⟨i, hi⟩ (mem_univ _)
    · exact hsupp i hi

/-- The subspace spanned by the common triple of a leading minor. -/
private def tripleSpan (J : Fin 3 → L.Slot) : Submodule ℝ Times :=
  Submodule.span ℝ (Set.range (L.slotVec ∘ J))

/-- A nonzero minor makes its four rows independent. -/
private theorem minor_independent (J : Fin 3 → L.Slot) (j : Fin L.gapCount)
    (hj : L.minor J j ≠ 0) : LinearIndependent ℝ (Fin.cons (L.gapVec j) (L.slotVec ∘ J)) :=
  Matrix.linearIndependent_rows_of_det_ne_zero (A :=
      Matrix.of (Fin.cons (L.gapVec j) (L.slotVec ∘ J))) hj

/-- A leading triple contains a basis of the slow subspace. -/
private theorem leading_triple {h : PhotonSet} {f : Finset (Fin L.gapCount)} {j k : Fin L.gapCount}
    (hjk : L.IsLeadingPair h f j k) :
    ∃ J : Fin 3 → L.Slot, L.slowSpan h f ≤ L.tripleSpan J ∧
      L.minor J j ≠ 0 ∧ L.minor J k ≠ 0 := by
  obtain ⟨J, hmul, hcard⟩ := hjk
  obtain ⟨hj, hk⟩ := mul_ne_zero_iff.mp hmul
  let G := univ.filter (fun i : Fin 3 => L.IsFast h f (J i))
  let U := (univ : Finset (Fin 3)) \ G
  let W := Submodule.span ℝ (Set.range (fun i : U => L.slotVec (J i)))
  have hUcard : U.card = Module.finrank ℝ (L.slowSpan h f) := by
    have hsplit : U.card + G.card = 3 := by
      simpa only [card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ G)
    change G.card + 1 = 4 - Module.finrank ℝ (L.slowSpan h f) at hcard
    omega
  have hslow : W ≤ L.slowSpan h f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hu : (i : Fin 3) ∈ univ \ G := i.property
    have hi : ¬ L.IsFast h f (J i) := fun hh => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,
        hh⟩)
    exact Submodule.subset_span ⟨J i, hi, rfl⟩
  have hind : LinearIndependent ℝ (fun i : U => L.slotVec (J i)) :=
    (linearIndependent_finCons.mp (L.minor_independent J j hj)).1.comp
      Subtype.val Subtype.val_injective
  have hW : W = L.slowSpan h f := by
    apply Submodule.eq_of_le_of_finrank_le hslow
    have hr := finrank_span_eq_card hind
    simpa only [Fintype.card_coe, hUcard] using hr.ge
  refine ⟨J, ?_, hj, hk⟩
  rw [← hW]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i, rfl⟩

/-- The row completing a triple lies outside the triple's span. -/
private theorem row_not_mem_triple {J : Fin 3 → L.Slot} {j : Fin L.gapCount}
    (hj : L.minor J j ≠ 0) : L.gapVec j ∉ L.tripleSpan J :=
  (linearIndependent_finCons.mp (L.minor_independent J j hj)).2

/-- A leading pair uses two fast gaps. -/
private theorem leading_fast {h : PhotonSet} {f : Finset (Fin L.gapCount)} {j k : Fin L.gapCount}
    (hjk : L.IsLeadingPair h f j k) : j ∈ L.fastGaps h f ∧ k ∈ L.fastGaps h f := by
  obtain ⟨J, hs, hj, hk⟩ := L.leading_triple hjk
  exact ⟨by simpa [fastGaps] using fun hx => L.row_not_mem_triple hj (hs hx),
    by simpa [fastGaps] using fun hx => L.row_not_mem_triple hk (hs hx)⟩

/-- The active row at a natural position, including positions outside `pos`. -/
def after (x : ℕ) : Times := fun i =>
  if L.endPos (.inl i) ≤ x ∧ x < L.endPos (.inr i) then 1 else 0

/-- The active row immediately before the endpoint at a natural position. -/
def before (x : ℕ) : Times := fun i =>
  if L.endPos (.inl i) < x ∧ x ≤ L.endPos (.inr i) then 1 else 0

/-- A stored row is the active row at its actual position. -/
private theorem gapVec_eq_after (j : Fin L.gapCount) : L.gapVec j = L.after (L.gapPos j) := by
  ext i
  simp [gapVec, active, after]

/-- The fast gap set in natural positions. -/
private def fastPos (h : PhotonSet) (f : Finset (Fin L.gapCount)) : Finset ℕ :=
  (L.fastGaps h f).map L.gapPos

/-- Positions outside the fast set have slow rows, including the zero rows between words. -/
private theorem after_mem_slow {h : PhotonSet} {f : Finset (Fin L.gapCount)} {x : ℕ}
    (hx : x ∉ L.fastPos h f) : L.after x ∈ L.slowSpan h f := by
  by_cases hpos : x ∈ Set.range L.gapPos
  · obtain ⟨j, rfl⟩ := hpos
    rw [← L.gapVec_eq_after]
    simpa only [fastPos, mem_map', fastGaps, mem_filter, mem_univ, true_and, not_not] using hx
  · have hz : L.after x = 0 := by
      ext i
      exact ite_eq_right (fun hi => hpos ((L.mem_range_gapPos x).2 ⟨i, hi⟩))
    rw [hz]
    exact (L.slowSpan h f).zero_mem

/-- A left boundary has a slow row when its predecessor is absent from the fast set. -/
private theorem before_mem_slow {h : PhotonSet} {f : Finset (Fin L.gapCount)} {x : ℕ}
    (hx : x = 0 ∨ x - 1 ∉ L.fastPos h f) : L.before x ∈ L.slowSpan h f := by
  cases x with
  | zero =>
    have hz : L.before 0 = 0 := by ext i; simp [before]
    rw [hz]
    exact (L.slowSpan h f).zero_mem
  | succ x =>
    have heq : L.before (x + 1) = L.after x := by
      ext i
      have hc : (L.endPos (.inl i) < x + 1 ∧ x + 1 ≤ L.endPos (.inr i)) ↔
          (L.endPos (.inl i) ≤ x ∧ x < L.endPos (.inr i)) := by omega
      simp only [before, after, hc]
    rw [heq]
    apply L.after_mem_slow
    simpa using hx

/-- The two endpoints of each axis in a selected set. -/
private def endpoints (B : PhotonSet) : Finset ℕ := (B.disjSum B).map L.endPos

/-- A coordinate stays constant on an interval containing neither of its endpoints. -/
private theorem constant_coord {l r x : ℕ} {i : Photon} (hlx : l ≤ x) (hxr : x ≤ r)
    (hleft : L.endPos (.inl i) ∉ Icc l r) (hright : L.endPos (.inr i) ∉ Icc l r) :
    L.after x i = L.before l i := by
  simp only [mem_Icc] at hleft hright
  have hc : (L.endPos (.inl i) ≤ x ∧ x < L.endPos (.inr i)) ↔
      (L.endPos (.inl i) < l ∧ l ≤ L.endPos (.inr i)) := by omega
  simp only [after, before, hc]

/-- If all vertices are selected, the difference of the boundary rows is supported on `B`. -/
private theorem equal_boundaries {h : PhotonSet} {f : Finset (Fin L.gapCount)} {B :
    PhotonSet} {l r : ℕ}
    (hzero : ∀ v : Times, v ∈ L.slowSpan h f → (∀ i ∉ B, v i = 0) → v = 0)
    (hlr : l ≤ r) (hfull : Icc l r ⊆ L.endpoints B)
    (hleft : L.before l ∈ L.slowSpan h f) (hright : L.after r ∈ L.slowSpan h f) :
    L.after r = L.before l := by
  apply sub_eq_zero.mp
  apply hzero _ ((L.slowSpan h f).sub_mem hright hleft)
  intro i hi
  have houtL : L.endPos (.inl i) ∉ Icc l r := by
    intro he
    exact hi (by simpa only [endpoints, mem_map', inl_mem_disjSum] using hfull he)
  have houtR : L.endPos (.inr i) ∉ Icc l r := by
    intro he
    exact hi (by simpa only [endpoints, mem_map', inr_mem_disjSum] using hfull he)
  exact sub_eq_zero.mpr (L.constant_coord hlr le_rfl houtL houtR)

/-- Equal boundary rows force every photon to have both endpoints inside or both outside. -/
private theorem ends_agree {l r : ℕ} (hlr : l ≤ r) (heq : L.after r = L.before l) (i : Photon) :
    L.endPos (.inl i) ∈ Icc l r ↔ L.endPos (.inr i) ∈ Icc l r := by
  have he := congrFun heq i
  have horder := L.endPos_lt i
  simp only [mem_Icc]
  by_cases ha : L.endPos (.inl i) ≤ r ∧ r < L.endPos (.inr i) <;>
    by_cases hb : L.endPos (.inl i) < l ∧ l ≤ L.endPos (.inr i) <;>
    simp [after, before, ha, hb] at he <;> omega

/-- All vertices incident to a finite set of gaps. -/
private def gapVertices (A : Finset ℕ) : Finset ℕ := A ∪ A.image Nat.succ

/-- A selected endpoint must touch a fast gap. -/
private theorem endpoints_touch_fast {h : PhotonSet} {f : Finset (Fin L.gapCount)} {B : PhotonSet}
    (hzero : ∀ v : Times, v ∈ L.slowSpan h f → (∀ i ∉ B, v i = 0) → v = 0) :
    L.endpoints B ⊆ gapVertices (L.fastPos h f) := by
  intro x hx
  by_contra hn
  have hnleft : x = 0 ∨ x - 1 ∉ L.fastPos h f := by
    cases x with
    | zero => exact Or.inl rfl
    | succ x =>
      refine Or.inr (fun hm => hn ?_)
      exact mem_union_right _ (mem_image_of_mem Nat.succ (show x ∈ L.fastPos h f from hm))
  have hnright : x ∉ L.fastPos h f := fun hm => hn (mem_union_left _ hm)
  have hfull : Icc x x ⊆ L.endpoints B := by simpa using singleton_subset_iff.mpr hx
  have heq := L.equal_boundaries hzero le_rfl hfull (L.before_mem_slow hnleft) (L.after_mem_slow
      hnright)
  obtain ⟨a, _, rfl⟩ := mem_map.mp hx
  cases a with
  | inl i =>
    have he := (L.ends_agree le_rfl heq i).mp (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    exact (not_le_of_gt (L.endPos_lt i)) (mem_Icc.mp he).2
  | inr i =>
    have he := (L.ends_agree le_rfl heq i).mpr (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    exact (not_le_of_gt (L.endPos_lt i)) (mem_Icc.mp he).1

/-- A run can have more selected vertices than gaps only if all its vertices are selected. -/
private theorem count_one_run {E U : Finset ℕ} {l r : ℕ} (hlr : l < r)
    (hrun : Icc l r ⊆ E → (Ico l r ∩ U).Nonempty) :
    (Icc l r ∩ E).card ≤ (Ico l r).card + (Ico l r ∩ U).card := by
  have hc : (Icc l r).card = (Ico l r).card + 1 := by
    simp only [Nat.card_Icc, Nat.card_Ico]
    omega
  by_cases hf : Icc l r ⊆ E
  · have hu := card_pos.mpr (hrun hf)
    have hv := card_le_card (inter_subset_left : Icc l r ∩ E ⊆ Icc l r)
    omega
  · have hv : (Icc l r ∩ E).card < (Icc l r).card := by
      apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩)
      intro he
      apply hf
      rw [← he]
      exact inter_subset_right
    omega

/-- The vertices of consecutive gaps lie in the corresponding closed interval. -/
private theorem gapVertices_Ico_subset (l r : ℕ) : gapVertices (Ico l r) ⊆ Icc l r := by
  intro x hx
  rw [gapVertices, mem_union] at hx
  rw [mem_Icc]
  rcases hx with hx | hx
  · exact ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.le⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have hy' := mem_Ico.mp hy
    omega

/-- Sum the run bounds by removing the run starting at the first gap. -/
private theorem count_gap_vertices (E U A : Finset ℕ)
    (hrun : ∀ l r : ℕ, l < r → Ico l r ⊆ A → (l = 0 ∨ l - 1 ∉ A) → r ∉ A →
      Icc l r ⊆ E → (Ico l r ∩ U).Nonempty) :
    (gapVertices A ∩ E).card ≤ A.card + (A ∩ U).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hn : A.Nonempty
    · let l := A.min' hn
      have hl : l ∈ A := min'_mem A hn
      have hmin (x : ℕ) (hx : x ∈ A) : l ≤ x := min'_le A x hx
      have hex : ∃ r, l ≤ r ∧ r ∉ A := by
        have hm := le_max' A l hl
        refine ⟨A.max' hn + 1, by omega, fun ht => ?_⟩
        have ht' := le_max' A _ ht
        omega
      let r := Nat.find hex
      have hr : l ≤ r ∧ r ∉ A := Nat.find_spec hex
      have hlt : l < r := lt_of_le_of_ne hr.1 (fun he => hr.2 (he ▸ hl))
      let R := Ico l r
      let Q := A \ R
      have hR : R ⊆ A := by
        intro x hx
        by_contra hxA
        exact Nat.find_min hex (mem_Ico.mp hx).2 ⟨(mem_Ico.mp hx).1, hxA⟩
      have hQge (x : ℕ) (hx : x ∈ Q) : r < x := by
        have h := mem_sdiff.mp hx
        have hxl := hmin x h.1
        have hne : x ≠ r := fun he => hr.2 (he ▸ h.1)
        have hout : ¬ (l ≤ x ∧ x < r) := by simpa only [R, mem_Ico] using h.2
        omega
      have hQ : Q ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun he => ?_⟩
        have hlQ : l ∈ Q := he.symm ▸ hl
        exact (mem_sdiff.mp hlQ).2 (mem_Ico.mpr ⟨le_rfl, hlt⟩)
      have hleft : l = 0 ∨ l - 1 ∉ A := by
        by_cases h0 : l = 0
        · exact Or.inl h0
        · refine Or.inr (fun hm => ?_)
          have hm' := hmin _ hm
          omega
      have hfirst := count_one_run hlt (hrun l r hlt hR hleft hr.2)
      have hrest := ih Q hQ (by
        intro l' r' hlt' hsub' hleft' hright' hfull'
        have hnear := hQge l' (hsub' (mem_Ico.mpr ⟨le_rfl, hlt'⟩))
        refine hrun l' r' hlt' (hsub'.trans sdiff_subset) (Or.inr ?_) ?_ hfull'
        · intro hm
          have hout : l' - 1 ∉ R := by simp only [R, mem_Ico]; omega
          have hin : l' - 1 ∈ Q := mem_sdiff.mpr ⟨hm, hout⟩
          rcases hleft' with hz | hn'
          · omega
          · exact hn' hin
        · intro hm
          have hout : r' ∉ R := by simp only [R, mem_Ico]; omega
          exact hright' (mem_sdiff.mpr ⟨hm, hout⟩))
      have hv : gapVertices A = gapVertices R ∪ gapVertices Q := by
        rw [← union_sdiff_of_subset hR]
        simp only [gapVertices, image_union]
        ac_rfl
      have hvcard : (gapVertices A ∩ E).card ≤
          (Icc l r ∩ E).card + (gapVertices Q ∩ E).card := by
        rw [hv, union_inter_distrib_right]
        exact (card_le_card (union_subset_union
          (inter_subset_inter (gapVertices_Ico_subset l r) (fun _ h => h)) (fun _ h => h))).trans
          (card_union_le _ _)
      have hs : Q.card + R.card = A.card := card_sdiff_add_card_eq_card hR
      have hu : (Q ∩ U).card + (R ∩ U).card = (A ∩ U).card := by
        have hsplit : (A ∩ U) \ (R ∩ U) = Q ∩ U := by
          ext x
          simp only [Q, mem_inter, mem_sdiff]
          tauto
        rw [← hsplit]
        exact card_sdiff_add_card_eq_card (inter_subset_inter hR (fun _ h => h))
      change (Icc l r ∩ E).card ≤ R.card + (R ∩ U).card at hfirst
      omega
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [gapVertices]

/-- The axes whose left endpoints are in a run's vertex interval. -/
private def runAxes (l r : ℕ) : PhotonSet := univ.filter (fun i => L.endPos (.inl i) ∈ Icc l r)

/-- A run with all vertices selected and equal boundary rows consists of whole photons. -/
private theorem endpoints_runAxes {B : PhotonSet} {l r : ℕ} (hfull : Icc l r ⊆ L.endpoints B)
    (hends : ∀ i : Photon, L.endPos (.inl i) ∈ Icc l r ↔ L.endPos (.inr i) ∈ Icc l r) :
    L.endpoints (L.runAxes l r) = Icc l r := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    cases a with
    | inl i => simpa [runAxes] using inl_mem_disjSum.mp ha
    | inr i => exact (hends i).mp (by simpa [runAxes] using inr_mem_disjSum.mp ha)
  · intro hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp (hfull hx)
    cases a with
    | inl i =>
      exact mem_map.mpr ⟨Sum.inl i, inl_mem_disjSum.mpr (by simpa [runAxes] using hx), rfl⟩
    | inr i =>
      exact mem_map.mpr ⟨Sum.inr i,
        inr_mem_disjSum.mpr (by simpa [runAxes] using (hends i).mpr hx), rfl⟩

/-- The linear map retaining only coordinates outside a set of axes. -/
private def eraseCoords (K : PhotonSet) : Times →ₗ[ℝ] Times where
  toFun v i := if i ∈ K then 0 else v i
  map_add' v w := by ext i; by_cases hi : i ∈ K <;> simp [hi]
  map_smul' c v := by ext i; by_cases hi : i ∈ K <;> simp [hi]

/-- Erasing coordinates sends a coordinate axis to zero or to itself. -/
private theorem erase_axis (K : PhotonSet) (i : Photon) :
    eraseCoords K (axis i) = if i ∈ K then 0 else axis i := by
  ext j
  by_cases hji : j = i
  · subst j
    by_cases hi : i ∈ K <;> simp [eraseCoords, axis, hi]
  · by_cases hi : i ∈ K <;> simp [eraseCoords, axis, hi, hji]

/-- A row in the run reduces to the entering row after erasing internal axes. -/
private theorem erase_inside {l r x : ℕ}
    (hends : ∀ i : Photon, L.endPos (.inl i) ∈ Icc l r ↔ L.endPos (.inr i) ∈ Icc l r)
    (hx : x ∈ Ico l r) : eraseCoords (L.runAxes l r) (L.after x) = L.before l := by
  ext i
  change (if i ∈ L.runAxes l r then 0 else L.after x i) = L.before l i
  by_cases hi : i ∈ L.runAxes l r
  · have hin : L.endPos (.inl i) ∈ Icc l r := by simpa [runAxes] using hi
    have hn := not_lt_of_ge (mem_Icc.mp hin).1
    simp [hi, before, hn]
  · have houtL : L.endPos (.inl i) ∉ Icc l r := by simpa [runAxes] using hi
    have houtR : L.endPos (.inr i) ∉ Icc l r := fun hm => houtL ((hends i).mpr hm)
    simpa only [hi, ite_false] using
      L.constant_coord (mem_Ico.mp hx).1 (mem_Ico.mp hx).2.le houtL houtR

/-- A row outside the run has no component on the internal axes. -/
private theorem erase_outside {l r x : ℕ}
    (hends : ∀ i : Photon, L.endPos (.inl i) ∈ Icc l r ↔ L.endPos (.inr i) ∈ Icc l r)
    (hx : x ∉ Ico l r) : eraseCoords (L.runAxes l r) (L.after x) = L.after x := by
  ext i
  change (if i ∈ L.runAxes l r then 0 else L.after x i) = L.after x i
  by_cases hi : i ∈ L.runAxes l r
  · have hleft : L.endPos (.inl i) ∈ Icc l r := by simpa [runAxes] using hi
    have hright := (hends i).mp hleft
    have hn : ¬ (L.endPos (.inl i) ≤ x ∧ x < L.endPos (.inr i)) := by
      simp only [mem_Icc, mem_Ico] at hleft hright hx
      omega
    simp [hi, after, hn]
  · simp [hi]

/-- Once a completing row is inside the run, a second completing row cannot be outside. -/
private theorem minor_no_cross {h : PhotonSet} {f : Finset (Fin L.gapCount)} {l r : ℕ} {J : Fin 3 →
    L.Slot}
    {j k : Fin L.gapCount} (hS : L.slowSpan h f ≤ L.tripleSpan J) (hb : L.before l ∈ L.slowSpan h f)
    (hends : ∀ i : Photon, L.endPos (.inl i) ∈ Icc l r ↔ L.endPos (.inr i) ∈ Icc l r)
    (hj : L.minor J j ≠ 0) (hk : L.minor J k ≠ 0)
    (hjin : L.gapPos j ∈ Ico l r) (hkout : L.gapPos k ∉ Ico l r) : False := by
  let T := L.tripleSpan J
  let F := eraseCoords (L.runAxes l r)
  have hvec (i : Fin 3) : F (L.slotVec (J i)) ∈ T := by
    have hgen : L.slotVec (J i) ∈ T := Submodule.subset_span ⟨i, rfl⟩
    cases he : J i with
    | inl a =>
      have hv : L.slotVec (J i) = axis a := congrArg L.slotVec he
      rw [hv] at hgen
      change eraseCoords (L.runAxes l r) (axis a) ∈ T
      rw [erase_axis]
      split
      · exact T.zero_mem
      · exact hgen
    | inr g =>
      have hv : L.slotVec (J i) = L.after (L.gapPos g) :=
          (congrArg L.slotVec he).trans (L.gapVec_eq_after g)
      rw [hv] at hgen
      change eraseCoords (L.runAxes l r) (L.gapVec g) ∈ T
      rw [L.gapVec_eq_after]
      by_cases hgin : L.gapPos g ∈ Ico l r
      · rw [L.erase_inside hends hgin]
        exact hS hb
      · rw [L.erase_outside hends hgin]
        exact hgen
  have htop : Submodule.span ℝ (Set.range (Fin.cons (L.gapVec j) (L.slotVec ∘ J))) = ⊤ :=
    (L.minor_independent J j hj).span_eq_top_of_card_eq_finrank' (by simp)
  have hle : Submodule.span ℝ (Set.range (Fin.cons (L.gapVec j) (L.slotVec ∘ J))) ≤ T.comap F := by
    apply Submodule.span_le.mpr
    rw [Fin.range_cons]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
    · change eraseCoords (L.runAxes l r) (L.gapVec j) ∈ T
      rw [L.gapVec_eq_after, L.erase_inside hends hjin]
      exact hS hb
    · exact hvec i
  rw [htop] at hle
  have hkmem : eraseCoords (L.runAxes l r) (L.gapVec k) ∈ T := hle Submodule.mem_top
  rw [L.gapVec_eq_after, L.erase_outside hends hkout] at hkmem
  apply L.row_not_mem_triple hk
  simpa only [L.gapVec_eq_after] using hkmem

/-- A leading pair meets a closed run either twice or zero times. -/
private theorem leading_in_run {h : PhotonSet} {f : Finset (Fin L.gapCount)} {l r : ℕ} {j k :
    Fin L.gapCount}
    (hjk : L.IsLeadingPair h f j k) (hb : L.before l ∈ L.slowSpan h f)
    (hends : ∀ i : Photon, L.endPos (.inl i) ∈ Icc l r ↔ L.endPos (.inr i) ∈ Icc l r) :
    L.gapPos j ∈ Ico l r ↔ L.gapPos k ∈ Ico l r := by
  obtain ⟨J, hs, hj, hk⟩ := L.leading_triple hjk
  exact ⟨fun hji => by_contra (L.minor_no_cross hs hb hends hj hk hji),
    fun hki => by_contra (L.minor_no_cross hs hb hends hk hj hki)⟩

/-- A set covered by disjoint pairs, with both members of each used pair, has even size. -/
private theorem pair_card {p : ℕ} (b : (Fin p × Bool) ↪ ℕ) {R : Finset ℕ}
    (hsub : R ⊆ univ.map b) (hpair : ∀ i, b (i, false) ∈ R ↔ b (i, true) ∈ R) :
    ∃ n : ℕ, R.card = 2 * n := by
  let s := univ.filter (fun i : Fin p => b (i, false) ∈ R)
  have heq : R = (s ×ˢ (univ : Finset Bool)).map b := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨i, bit⟩, _, rfl⟩ := mem_map.mp (hsub hx)
      refine mem_map.mpr ⟨(i, bit), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩,
          rfl⟩
      cases bit with
      | false => exact hx
      | true => exact (hpair i).mpr hx
    · intro hx
      obtain ⟨⟨i, bit⟩, hprod, rfl⟩ := mem_map.mp hx
      have hi : b (i, false) ∈ R := (mem_filter.mp (mem_product.mp hprod).1).2
      cases bit with
      | false => exact hi
      | true => exact (hpair i).mp hi
  exact ⟨s.card, by rw [heq, card_map, card_product, card_univ, Fintype.card_bool, Nat.mul_comm]⟩

/-- A full run has an odd number of gaps, so it cannot be tiled by its internal pairs. -/
private theorem full_run_has_unpaired {h : PhotonSet} {f : Finset (Fin L.gapCount)} {B :
    PhotonSet} {p : ℕ}
    (a : (Fin p × Bool) ↪ Fin L.gapCount) (ha : ∀ i, L.IsLeadingPair h f (a (i, false)) (a (i,
        true)))
    (hzero : ∀ v : Times, v ∈ L.slowSpan h f → (∀ i ∉ B, v i = 0) → v = 0)
    {l r : ℕ} (hlr : l < r) (hR : Ico l r ⊆ L.fastPos h f)
    (hl : l = 0 ∨ l - 1 ∉ L.fastPos h f) (hr : r ∉ L.fastPos h f)
    (hfull : Icc l r ⊆ L.endpoints B) :
    (Ico l r ∩ (L.fastPos h f \ univ.map (a.trans L.gapPos))).Nonempty := by
  have hb := L.before_mem_slow hl
  have he := L.equal_boundaries hzero hlr.le hfull hb (L.after_mem_slow hr)
  have hends := L.ends_agree hlr.le he
  have hcard : r + 1 - l = (L.runAxes l r).card + (L.runAxes l r).card := by
    have heq := congrArg card (L.endpoints_runAxes hfull hends).symm
    simpa only [Nat.card_Icc, endpoints, card_map, card_disjSum] using heq
  by_contra hn
  have hsub : Ico l r ⊆ univ.map (a.trans L.gapPos) := by
    intro x hx
    by_contra hp
    exact hn ⟨x, mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨hR hx, hp⟩⟩⟩
  obtain ⟨n, hn'⟩ := pair_card (a.trans L.gapPos) hsub (fun i => L.leading_in_run (ha i) hb hends)
  rw [Nat.card_Ico] at hn'
  omega

/-- The coordinates outside `h` always give a vector in the slow span. -/
private theorem erase_mem_slowSpan (h : PhotonSet) (f : Finset (Fin L.gapCount)) (v : Times) :
    eraseCoords h v ∈ L.slowSpan h f := by
  let B := univ \ h
  have hsupp (i : Photon) (hi : i ∉ B) : eraseCoords h v i = 0 := by
    have hih : i ∈ h := by simpa [B] using hi
    change (if i ∈ h then 0 else v i) = 0
    simp [hih]
  rw [← axis_sum B _ hsupp]
  apply Submodule.sum_mem
  intro i _
  have hi : (i : Photon) ∈ univ \ h := i.property
  exact (L.slowSpan h f).smul_mem _ (L.axis_mem_slowSpan h f (mem_sdiff.mp hi).2)

/-- When all axes in `h` are selected, a slow vector vanishes on `h`. -/
private theorem mem_slowSpan_iff {h : PhotonSet} {f : Finset (Fin L.gapCount)}
    (hzero : ∀ v : Times, v ∈ L.slowSpan h f → (∀ i ∉ h, v i = 0) → v = 0) (v : Times) :
    v ∈ L.slowSpan h f ↔ ∀ i ∈ h, v i = 0 := by
  have her := L.erase_mem_slowSpan h f v
  constructor
  · intro hv
    have heq : v = eraseCoords h v := by
      apply sub_eq_zero.mp
      apply hzero _ ((L.slowSpan h f).sub_mem hv her)
      intro i hi
      change v i - (if i ∈ h then 0 else v i) = 0
      simp [hi]
    intro i hi
    have hei := congrFun heq i
    change v i = (if i ∈ h then 0 else v i) at hei
    simpa [hi] using hei
  · intro hvan
    have heq : eraseCoords h v = v := by
      ext i
      change (if i ∈ h then 0 else v i) = v i
      by_cases hi : i ∈ h
      · simp [hi, hvan i hi]
      · simp [hi]
    rwa [heq] at her

/-- With all hard axes selected, the fast gaps are the gaps meeting a hard photon. -/
private theorem fastGaps_eq_coveredGaps {h : PhotonSet} {f : Finset (Fin L.gapCount)}
    (hzero : ∀ v : Times, v ∈ L.slowSpan h f → (∀ i ∉ h, v i = 0) → v = 0) :
    L.fastGaps h f = L.coveredGaps h := by
  have hrow (j : Fin L.gapCount) : L.gapVec j ∈ L.slowSpan h f ↔ ∀ i ∈ h, i ∉ L.active j := by
    rw [L.mem_slowSpan_iff hzero]
    simp [gapVec]
  ext j
  simp only [fastGaps, coveredGaps, mem_filter, mem_univ, true_and, hrow]
  constructor
  · intro hn
    by_contra hc
    apply hn
    intro i hi ha
    exact hc ⟨i, mem_inter.mpr ⟨ha, hi⟩⟩
  · rintro ⟨i, hi⟩ hn
    exact hn i (mem_inter.mp hi).2 (mem_inter.mp hi).1

/-- Count the leading pairs via the selected endpoints in the runs of fast gaps. -/
theorem leadingPairs_card (h : PhotonSet) (f : Finset (Fin L.gapCount)) (p : ℕ)
    (a : (Fin p × Bool) ↪ Fin L.gapCount)
    (ha : ∀ i, L.IsLeadingPair h f (a (i, false)) (a (i, true))) :
    p + L.fastDim h f ≤ (L.fastGaps h f).card ∧
    2 * L.fastDim h f + p ≤ h.card + f.card ∧
    (2 * L.fastDim h f + p = h.card + f.card → L.fastDim h f = h.card ∧ f = L.coveredGaps h) := by
  obtain ⟨B, hBh, hBD, hzero⟩ := L.choose_axes h f
  let A := L.fastPos h f
  let P := (univ : Finset (Fin p × Bool)).map (a.trans L.gapPos)
  let U := A \ P
  have hP : P ⊆ A := by
    intro x hx
    obtain ⟨⟨i, bit⟩, _, rfl⟩ := mem_map.mp hx
    have hp := L.leading_fast (ha i)
    have hb : a (i, bit) ∈ L.fastGaps h f := by
      cases bit with
      | false => exact hp.1
      | true => exact hp.2
    exact mem_map.mpr ⟨_, hb, rfl⟩
  have hE : L.endpoints B ⊆ gapVertices A := L.endpoints_touch_fast hzero
  have hcount := count_gap_vertices (L.endpoints B) U A
    (fun l r hlt hR hl hr hfull => L.full_run_has_unpaired a ha hzero hlt hR hl hr hfull)
  have hU : U ⊆ A := sdiff_subset
  rw [Finset.inter_eq_right.mpr hE, Finset.inter_eq_right.mpr hU] at hcount
  have hEcard : (L.endpoints B).card = 2 * L.fastDim h f := by simp [endpoints, hBD, two_mul]
  have hPcard : P.card = p * 2 := by simp [P, Fintype.card_prod, Fintype.card_bool]
  have hAcard : A.card = (L.fastGaps h f).card := card_map L.gapPos
  have hsplit : U.card + P.card = A.card := card_sdiff_add_card_eq_card hP
  rw [hEcard, hAcard] at hcount
  rw [hPcard, hAcard] at hsplit
  have hfirst : p + L.fastDim h f ≤ (L.fastGaps h f).card := by omega
  have hD : L.fastDim h f ≤ h.card := hBD ▸ card_le_card hBh
  have hFs : L.fastGaps h f ⊆ f := by
    intro j hj
    by_contra hn
    exact (mem_filter.mp hj).2 (L.gapVec_mem_slowSpan h f hn)
  have hJ := card_le_card hFs
  refine ⟨hfirst, by omega, fun he => ?_⟩
  have hDh : L.fastDim h f = h.card := by omega
  have hf : L.fastGaps h f = f := eq_of_subset_of_card_le hFs (by omega)
  have hB : B = h := eq_of_subset_of_card_le hBh (by omega)
  rw [hB] at hzero
  exact ⟨hDh, hf.symm.trans (L.fastGaps_eq_coveredGaps hzero)⟩

end Layout

end

end QED.FourLoop.ProperTime

end
