/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Reduces

/-!
# A reduction, checked label by label

A combination of relations and the blocks of a reduction add up to one polynomial for each label. If
each of these polynomials vanishes modulo `y^E`, the blocks are reduced. The order of the relations
does not matter, and no residues are kept.

* `Terms.list`, `relF`, `blockF`: the terms of a relation, and the polynomials of the labels in a
  relation and in the blocks;
* `reduces_of_labels`: **the reduction from the sum over all relations**, label by label;
* `reduces_of_places`: the same if the sum for a label runs over given places. That no term is
  missing follows from the sum of weights, which are zero only for coefficients that are zero;
* `IsNum.sum`, `dvd_of_isZ_sum`: the sum of the numbers of polynomials is the number of the sum, as
  long as the tags add up to less than `2^64`, and the zero test for such a sum.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

variable {P : Box} {S : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ}

/-! ### Polynomials for labels -/

/-- The value of a combination of labels with polynomials. -/
noncomputable def evL {K : Type*} [CommRing K] (I : ℕ → K) (x y : K) : (ℕ →₀ Pol2) →+ K :=
  Finsupp.liftAddHom fun L => (AddMonoidHom.mulRight (I L)).comp (ev x y).toAddMonoidHom

section Value

variable {K : Type*} [CommRing K] (I : ℕ → K) (x y : K)

theorem evL_apply (f : ℕ →₀ Pol2) : evL I x y f = f.sum fun L p => ev x y p * I L := rfl

theorem evL_single (L : ℕ) (p : Pol2) : evL I x y (Finsupp.single L p) = ev x y p * I L :=
  Finsupp.liftAddHom_apply_single _ L p

theorem evL_smul (p : Pol2) (f : ℕ →₀ Pol2) : evL I x y (p • f) = ev x y p * evL I x y f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [smul_add, map_add, map_add, hf, hg, mul_add]
  | single L q => rw [Finsupp.smul_single, evL_single, evL_single, smul_eq_mul, map_mul, mul_assoc]

theorem evL_list_sum {α : Type*} (L : List α) (f : α → ℕ →₀ Pol2) :
    evL I x y (L.map f).sum = (L.map fun a => evL I x y (f a)).sum := by
  rw [map_list_sum, List.map_map]
  rfl

end Value

/-- The terms of a relation: shifts with polynomials. -/
noncomputable def Terms.list : Terms → List (ℕ × Pol2)
  | nil => []
  | lin s a r => (s, wordPol a) :: r.list
  | pw s a k r => (s, powPol a k) :: r.list

/-- The polynomials of the labels in the relation `o` at the seed `κ`. -/
noncomputable def relF (S : Sys) (o κ : ℕ) : ℕ →₀ Pol2 :=
  ((S.T o κ).list.map fun t => Finsupp.single (κ + t.1 - S.U) t.2).sum

/-- The polynomials of the labels in a list of blocks. -/
noncomputable def blockF (P : Box) (l : List (ℕ × Side)) : ℕ →₀ Pol2 :=
  (l.map fun b => P.pol b.1 •
    (b.2.map fun u => Finsupp.single u.1 (polP posI u.2 - polP negI u.2)).sum).sum

theorem evL_relF {K : Type*} [CommRing K] (I : ℕ → K) (x y : K) (o κ : ℕ) :
    evL I x y (relF S o κ) = (S.T o κ).sum I x y S.U κ := by
  rw [relF, evL_list_sum]
  simp only [evL_single]
  induction S.T o κ with
  | nil => rfl
  | lin s a r ih => simp only [Terms.list, List.map_cons, List.sum_cons, Terms.sum, ih]
  | pw s a k r ih => simp only [Terms.list, List.map_cons, List.sum_cons, Terms.sum, ih]

theorem evL_blockF {K : Type*} [CommRing K] (I : ℕ → K) (x y : K) (l : List (ℕ × Side)) :
    evL I x y (blockF P l) = sidesVal P I x y l := by
  rw [blockF, evL_list_sum, sidesVal]
  simp only [evL_smul, evL_list_sum, evL_single, map_sub, ev_polP]

theorem list_sum_apply {α : Type*} (l : List α) (f : α → ℕ →₀ Pol2) (L : ℕ) :
    (l.map f).sum L = (l.map fun a => f a L).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.map_cons,
      List.sum_cons]

theorem relF_apply (o κ L : ℕ) : relF S o κ L =
    ((S.T o κ).list.map fun t => if κ + t.1 - S.U = L then t.2 else 0).sum := by
  rw [relF, list_sum_apply]
  simp only [Finsupp.single_apply]

/-- Only the labels of the blocks occur. -/
theorem exists_of_blockF {l : List (ℕ × Side)} {L : ℕ} (h : blockF P l L ≠ 0) :
    ∃ b ∈ l, ∃ u ∈ b.2, u.1 = L := by
  by_contra hn
  push Not at hn
  refine h ?_
  rw [blockF, list_sum_apply]
  refine List.sum_eq_zero fun p hp => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
  rw [Finsupp.smul_apply, list_sum_apply]
  have h1 : (b.2.map fun u => (Finsupp.single u.1 (polP posI u.2 - polP negI u.2)) L).sum = 0 :=
    List.sum_eq_zero fun q hq => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      exact Finsupp.single_eq_of_ne fun e => hn b hb u hu e.symm
  rw [h1, smul_zero]

/-! ### Powers of `y` -/

theorem LowY.zero (E : ℕ) : LowY E 0 := fun i j _ => co_zero i j

theorem LowY.add {E : ℕ} {f g : Pol2} (hf : LowY E f) (hg : LowY E g) : LowY E (f + g) :=
  fun i j hj => by rw [co_add, hf i j hj, hg i j hj, add_zero]

theorem LowY.list_sum {E : ℕ} {l : List Pol2} (h : ∀ p ∈ l, LowY E p) : LowY E l.sum := by
  induction l with
  | nil => exact .zero E
  | cons p l ih =>
    rw [List.sum_cons]
    exact (h p (by simp)).add (ih fun q hq => h q (by simp [hq]))

theorem LowY.sum {E : ℕ} {ι : Type*} {s : Finset ι} {f : ι → Pol2} (h : ∀ i ∈ s, LowY E (f i)) :
    LowY E (∑ i ∈ s, f i) := Finset.sum_induction f (LowY E) (fun _ _ => LowY.add) (.zero E) h

/-- A polynomial with small powers of `y` which is a multiple of `y^E` is zero. -/
theorem LowY.eq_zero {E : ℕ} {f : Pol2} (h : LowY E f) (hd : py ^ E ∣ f) : f = 0 := by
  obtain ⟨r, rfl⟩ := hd
  refine pol2_ext fun i j => ?_
  by_cases hj : E ≤ j
  · exact h i j hj
  · rw [co, py, Polynomial.coeff_X_pow_mul', ite_eq_right hj, Polynomial.coeff_zero]

theorem LowY.pow_mul {E : ℕ} {f : Pol2} (h : LowY E f) (a k : ℕ) : LowY E (powPol a k * f) :=
  fun i j hj => by rw [powPol, mul_assoc, co_intCast_mul, h.px_pow_mul k i j hj, mul_zero]

theorem wordPol_zeroW : wordPol zeroW = 0 := by
  rw [wordPol, show dig1 zeroW = 1073741824 by decide, show digX zeroW = 32768 by decide,
    show digY zeroW = 32768 by decide]
  norm_num

/-- What is known of the terms of an accepted relation. -/
theorem Sys.FitsAt.term {G : ℕ → Prop} (h : S.FitsAt P G) {o κ : ℕ} (ho : S.ok o κ = true)
    {t : ℕ × Pol2} (ht : t ∈ (S.T o κ).list) (h0 : t.2 ≠ 0) : G (κ + t.1 - S.U) ∧
      ((∀ (E : ℕ) (f : Pol2), LowY E f → LowY E (f * t.2)) ∨
        κ + t.1 - S.U = κ ∧ (S.T o κ).HasY) := by
  have key : ∀ T : Terms, (T.HasY → (S.T o κ).HasY) → T.All
      (fun s a => G (κ + s - S.U) ∧ (digX a = 32768 ∨ P.D + 1 ≤ P.S) ∧
        (digY a ≠ 32768 → κ + s - S.U = κ)) (fun s _ k => G (κ + s - S.U) ∧ P.D + k ≤ P.S) →
      t ∈ T.list → G (κ + t.1 - S.U) ∧
        ((∀ (E : ℕ) (f : Pol2), LowY E f → LowY E (f * t.2)) ∨
          κ + t.1 - S.U = κ ∧ (S.T o κ).HasY) := by
    intro T
    induction T with
    | nil => intro _ _ ht; simp [Terms.list] at ht
    | lin s a T ih =>
      intro hy hT ht
      rcases List.mem_cons.1 ht with rfl | ht
      · obtain ⟨k1, -, k3⟩ := hT.1 fun e => h0 (by rw [e, wordPol_zeroW])
        refine ⟨k1, ?_⟩
        by_cases hd : digY a = 32768
        · exact .inl fun E f hf => by rw [mul_comm]; exact hf.word_mul hd
        · exact .inr ⟨k3 hd, hy (.inl hd)⟩
      · exact ih (fun h => hy (.inr h)) hT.2 ht
    | pw s a k T ih =>
      intro hy hT ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨hT.1.1, .inl fun E f hf => by rw [mul_comm]; exact hf.pow_mul a k⟩
      · exact ih hy hT.2 ht
  exact key _ id (h.all o κ ho) ht

/-! ### The reduction -/

section Main

variable {ι : Type*} {J : Finset ι} {o κ : ι → ℕ} {g : ι → Pol2}

/-- The polynomials of the labels in the blocks and in all relations. -/
noncomputable def totalF (P : Box) (S : Sys) (l : ℕ → List (ℕ × Side)) (m : ℕ) (J : Finset ι)
    (o κ : ι → ℕ) (g : ι → Pol2) : ℕ →₀ Pol2 :=
  ∑ i ∈ range m, blockF P (l i) + ∑ j ∈ J, g j • relF S (o j) (κ j)

theorem totalF_apply (L : ℕ) : totalF P S l m J o κ g L =
    ∑ i ∈ range m, blockF P (l i) L + ∑ j ∈ J, g j * relF S (o j) (κ j) L := by
  simp only [totalF, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

/-- **The reduction from the sums for the labels.** The blocks and the multiples `g j` of accepted
relations add up, for each label, to a multiple of `y^E`, or the label has the value zero. The
condition `C` holds for every label with a sum that is not zero, also if it is zero modulo `y^E`. -/
theorem reduces_of_labels (hok : ∀ j ∈ J, S.ok (o j) (κ j) = true)
    (hg : ∀ j ∈ J, LowY P.E (g j))
    {C : ℕ → Prop} (h : ∀ L, S.zero L = true ∨ py ^ P.E ∣ totalF P S l m J o κ g L ∧
      (totalF P S l m J o κ g L ≠ 0 → C L)) :
    ReducesIn P S (fun L => RemS S l m L ∧ C L) l m := by
  classical
  intro G hF hG
  set F := totalF P S l m J o κ g with hFd
  -- the labels that occur
  have hmem {L : ℕ} (hL : F L ≠ 0) : G L ∧ (¬ RemS S l m L → LowY P.E (F L)) := by
    have hrel {j : ι} (hj : j ∈ J) (hr : relF S (o j) (κ j) L ≠ 0) : G L := by
      rw [relF_apply] at hr
      by_contra hn
      refine hr (List.sum_eq_zero fun p hp => ?_)
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      split_ifs with e
      · by_contra h0
        exact hn (e ▸ (hF.term (hok j hj) ht h0).1)
      · rfl
    have hblock {i : ℕ} (hi : i ∈ range m) (h0 : blockF P (l i) L ≠ 0) : G L ∧ RemS S l m L := by
      obtain ⟨b, hb, u, hu, e⟩ := exists_of_blockF h0
      exact ⟨e ▸ hG i (mem_range.1 hi) b hb u hu, .inr ⟨i, mem_range.1 hi, b, hb, u, hu, e⟩⟩
    rw [hFd, totalF_apply] at hL ⊢
    constructor
    · by_contra hn
      refine hL ?_
      rw [Finset.sum_eq_zero fun i hi => by_contra fun hb => hn (hblock hi hb).1,
        Finset.sum_eq_zero fun j hj => ?_, add_zero]
      rw [by_contra fun hr => hn (hrel hj hr), mul_zero]
    · intro hn
      rw [Finset.sum_eq_zero fun i hi => by_contra fun hb => hn (hblock hi hb).2, zero_add]
      refine LowY.sum fun j hj => ?_
      rw [relF_apply, ← List.sum_map_mul_left]
      refine LowY.list_sum fun p hp => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      split_ifs with e
      · by_cases h0 : t.2 = 0
        · rw [h0, mul_zero]
          exact .zero _
        · refine ((hF.term (hok j hj) ht h0).2.resolve_right fun hy => hn ?_) _ _ (hg j hj)
          have e2 : κ j = L := hy.1.symm.trans e
          exact .inl ⟨o j, e2 ▸ hok j hj, e2 ▸ hy.2⟩
      · rw [mul_zero]
        exact .zero _
  -- the quotients by `y^E`
  have hq (L : ℕ) : ∃ q : Pol2, (q ≠ 0 → F L ≠ 0 ∧ RemS S l m L ∧ C L) ∧
      (S.zero L = true ∨ F L = py ^ P.E * q) := by
    by_cases h0 : F L = 0
    · exact ⟨0, by simp, .inr (by rw [h0, mul_zero])⟩
    · rcases h L with hz | ⟨⟨q, hq⟩, hC⟩
      · exact ⟨0, by simp, .inl hz⟩
      · refine ⟨q, fun _ => ⟨h0, ?_, hC h0⟩, .inr hq⟩
        by_contra hn
        exact h0 (((hmem h0).2 hn).eq_zero ⟨q, hq⟩)
  choose q hq1 hq2 using hq
  refine ⟨Finsupp.onFinset F.support q fun L hL => Finsupp.mem_support_iff.2 (hq1 L hL).1,
    fun L hL => (hq1 L (by simpa using hL)).2, fun I x y hS => ?_⟩
  have e1 : evL I x y F = ∑ i ∈ range m, sidesVal P I x y (l i) := by
    rw [hFd, totalF, map_add, map_sum, map_sum]
    simp only [evL_blockF, evL_smul, evL_relF]
    rw [Finset.sum_eq_zero (s := J) fun j hj => by rw [hS.rel _ _ (hok j hj), mul_zero], add_zero]
  rw [← e1, evL_apply, Finsupp.sum, Finsupp.onFinset_sum _ fun L => by rw [map_zero, zero_mul],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  rcases hq2 L with hz | e
  · rw [hS.zero L (hmem (Finsupp.mem_support_iff.1 hL)).1 hz, mul_zero, mul_zero, mul_zero]
  · rw [e, map_mul, map_pow, ev_py, mul_assoc]

/-! ### Places -/

/-- The label of the term `s` of the relation `j`. -/
noncomputable def placeLabel (S : Sys) (o κ : ι → ℕ) (p : ι × ℕ) : ℕ :=
  κ p.1 + ((S.T (o p.1) (κ p.1)).list.getD p.2 0).1 - S.U

/-- The polynomial of the term `s` of the relation `j`, zero if there is no such term. -/
noncomputable def placePol (S : Sys) (o κ : ι → ℕ) (p : ι × ℕ) : Pol2 :=
  ((S.T (o p.1) (κ p.1)).list.getD p.2 0).2

/-- All terms of all relations. -/
noncomputable def allPlaces (S : Sys) (J : Finset ι) (o κ : ι → ℕ) : Finset (ι × ℕ) :=
  J.sigma (fun j => range (S.T (o j) (κ j)).list.length) |>.map
    ⟨fun p => (p.1, p.2), fun p q h => by
      cases p; cases q; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩

theorem mem_allPlaces {p : ι × ℕ} : p ∈ allPlaces S J o κ ↔
    p.1 ∈ J ∧ p.2 < (S.T (o p.1) (κ p.1)).list.length := by
  simp only [allPlaces, mem_map, mem_sigma, mem_range]
  exact ⟨fun ⟨q, hq, e⟩ => e ▸ hq, fun h => ⟨⟨p.1, p.2⟩, h, rfl⟩⟩

theorem list_sum_range {α M : Type*} [AddCommMonoid M] (l : List α) (d : α) (f : α → M) :
    (l.map f).sum = ∑ s ∈ range l.length, f (l.getD s d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, add_comm]
    simp

/-- The sum for a label over all terms that have it. -/
theorem sum_relF [DecidableEq ι] (L : ℕ) : ∑ j ∈ J, g j * relF S (o j) (κ j) L =
    ∑ p ∈ (allPlaces S J o κ).filter fun p => placeLabel S o κ p = L,
      g p.1 * placePol S o κ p := by
  rw [Finset.sum_filter, allPlaces, Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [relF_apply, list_sum_range _ 0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change g j * (if placeLabel S o κ (j, s) = L then placePol S o κ (j, s) else 0) =
    if placeLabel S o κ (j, s) = L then g j * placePol S o κ (j, s) else 0
  rw [mul_ite, mul_zero]

/-- **The reduction from given places.** For each label `L` of the finite set `Ls` the places `pl L`
are terms with this label. The weight of a term is zero only if its coefficient is zero, and the
weights of all places add up to the weights of all terms. So no term is missing, and the sums over
the places are the sums for the labels. -/
theorem reduces_of_places [DecidableEq ι] {Ls : Finset ℕ} {pl : ℕ → Finset (ι × ℕ)}
    {w : ι × ℕ → ℕ} (hok : ∀ j ∈ J, S.ok (o j) (κ j) = true) (hg : ∀ j ∈ J, LowY P.E (g j))
    (hpl : ∀ L ∈ Ls, ∀ p ∈ pl L, p ∈ allPlaces S J o κ ∧ placeLabel S o κ p = L)
    (hw : ∀ p ∈ allPlaces S J o κ, w p = 0 → placePol S o κ p = 0)
    (hsum : ∑ p ∈ allPlaces S J o κ, w p ≤ ∑ L ∈ Ls, ∑ p ∈ pl L, w p)
    (hblock : ∀ L ∉ Ls, ∑ i ∈ range m, blockF P (l i) L = 0)
    (h : ∀ L ∈ Ls, S.zero L = true ∨ py ^ P.E ∣
      ∑ i ∈ range m, blockF P (l i) L + ∑ p ∈ pl L, g p.1 * placePol S o κ p) :
    Reduces P S l m := by
  have hdisj : (Ls : Set ℕ).PairwiseDisjoint pl := fun L hL L' hL' hne =>
    Finset.disjoint_left.2 fun p hp hp' => hne ((hpl L hL p hp).2.symm.trans (hpl L' hL' p hp').2)
  have hsub : Ls.biUnion pl ⊆ allPlaces S J o κ := fun p hp => by
    obtain ⟨L, hL, hp⟩ := Finset.mem_biUnion.1 hp
    exact (hpl L hL p hp).1
  -- a term without a place has the coefficient zero
  have hout : ∀ p ∈ allPlaces S J o κ, p ∉ Ls.biUnion pl → placePol S o κ p = 0 := by
    intro p hp hn
    refine hw p hp ?_
    have h1 := Finset.sum_sdiff (f := w) hsub
    rw [Finset.sum_biUnion hdisj] at h1
    have h2 : ∑ q ∈ allPlaces S J o κ \ Ls.biUnion pl, w q = 0 := by omega
    exact Finset.sum_eq_zero_iff.1 h2 p (Finset.mem_sdiff.2 ⟨hp, hn⟩)
  refine (reduces_of_labels (J := J) (o := o) (κ := κ) (g := g) (C := fun _ => True) hok hg
    fun L => ?_).reduces fun _ h => h.1
  simp only [implies_true, and_true]
  rw [totalF_apply, sum_relF]
  by_cases hL : L ∈ Ls
  · refine (h L hL).imp id fun hd => ?_
    rwa [← Finset.sum_subset (fun p hp => Finset.mem_filter.2 (hpl L hL p hp)) fun p hp hn => ?_]
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    rw [hout p hp1 fun hb => ?_, mul_zero]
    obtain ⟨L', hL', hp'⟩ := Finset.mem_biUnion.1 hb
    have e : L' = L := (hpl L' hL' p hp').2.symm.trans hp2
    exact hn (e ▸ hp')
  · right
    rw [hblock L hL, zero_add, Finset.sum_eq_zero fun p hp => ?_]
    · exact dvd_zero _
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    rw [hout p hp1 fun hb => ?_, mul_zero]
    obtain ⟨L', hL', hp'⟩ := Finset.mem_biUnion.1 hb
    exact hL ((hpl L' hL' p hp').2.symm.trans hp2 ▸ hL')

end Main

/-! ### Sums of numbers -/

/-- **A sum of numbers without overflow.** The tag of each number is at most `c`, and all tags
together stay below `2^64`. -/
theorem IsNum.sum {ι : Type*} {s : Finset ι} {v : ι → ℕ} {f : ι → Pol2} {c : ℕ}
    (h : ∀ i ∈ s, IsNum P (v i) (f i) ∧ v i % T64 ≤ c) (hc : #s * c < T64) :
    IsNum P (∑ i ∈ s, v i) (∑ i ∈ s, f i) ∧ (∑ i ∈ s, v i) % T64 ≤ #s * c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using IsNum.zero P, by simp⟩
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha, add_mul, one_mul] at hc ⊢
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (mem_insert_of_mem hi)) (by omega)
    obtain ⟨h3, h4⟩ := h a (mem_insert_self a s)
    have ht : v a % T64 + (∑ i ∈ s, v i) % T64 < T64 := by omega
    rw [sum_insert ha, sum_insert ha]
    exact ⟨h3.add h1 ht, by rw [tag_add ht]; omega⟩

/-- **The zero test for one label.** The number `t` stands for the polynomial `b`, with a tag of at
most `n`, and the numbers `v i` stand for the polynomials `f i`. -/
theorem dvd_of_isZ_sum (hP : P.ok = true) {ι : Type*} {s : Finset ι} {v : ι → ℕ} {f : ι → Pol2}
    {t n c : ℕ} {b : Pol2} (ht : IsNum P t b) (hn : t % T64 ≤ n)
    (h : ∀ i ∈ s, IsNum P (v i) (f i) ∧ v i % T64 ≤ c) (hc : n + #s * c < T64)
    (hz : P.cfg.isZ (t + ∑ i ∈ s, v i) = true) : py ^ P.E ∣ b + ∑ i ∈ s, f i := by
  obtain ⟨h1, h2⟩ := IsNum.sum h (by omega)
  exact (ht.add h1 (by omega)).of_isZ hP hz

end QED.Algebra.RowCert

end
