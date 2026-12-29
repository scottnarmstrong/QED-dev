/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# The coefficients of the bare self-energies and vertices
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.ChainPilot.KS (Physical)
open QED.DimReg.DilVal (orth)
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- A placed word has an irreducible word and an allowed place of the external vertex. -/
private theorem named_spec {v : Bool} {T : Finset Photon} {u : PlacedWord} (hu :
    u ∈ placedWords v T) :
    IsIrreducibleWord T u.w ∧ u.p ∈ places v u.w := by
  obtain ⟨w, hw, hkey⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hkey
  exact ⟨(Finset.mem_filter.mp hw).2, hp⟩

/-- The word of a placed word uses exactly the given photons. -/
private theorem named_tags {v : Bool} {T : Finset Photon} {u : PlacedWord} (hu :
    u ∈ placedWords v T) :
    u.photons = T :=
  (named_spec hu).1.2.1

/-- A placed word satisfies the condition `IsFor` of its projection. -/
private theorem named_fits {q : Projection} {T : Finset Photon} {u : PlacedWord}
    (hu : u ∈ placedWords (isVertex q) T) : u.IsFor q := by
  have ⟨hw, hp⟩ := named_spec hu
  rw [← named_tags hu] at hw
  refine ⟨hw, ?_⟩
  generalize isVertex q = v at hp ⊢
  cases v
  · have hn : u.p = none := by simpa [places] using hp
    simp [hn, IsPosition]
  · obtain ⟨p, hp, hsome⟩ := Finset.mem_image.mp (show
      u.p ∈ (Finset.Ico 1 u.w.length).image some from hp)
    have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hp
    simp [← hsome, IsPosition, show 0 < p by omega, hhi]

/-- An irreducible word has at least one photon. -/
private theorem words_empty : irreducibleWords (∅ : Finset Photon) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hw).2.1
  exact Finset.notMem_empty i hi

/-- There is no representative without photons. -/
private theorem keys_zero (v : Bool) : representatives v 0 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hm, ho, _⟩ := Finset.mem_filter.mp hu
  have hne : u.photons.Nonempty := by
    rw [named_tags hm]
    exact (named_spec hm).1.1
  exact (Nat.ne_of_gt (Finset.card_pos.mpr hne)) ho

/-- The sum over the placed words is a sum over the irreducible words and the places of the external
vertex. -/
private theorem sum_named_words {v : Bool} {T : Finset Photon} (f : PlacedWord → ℂ) :
    (∑ u ∈ placedWords v T, f u) =
      ∑ w ∈ irreducibleWords T, ∑ p ∈ places v (List.ofFn w), f ⟨List.ofFn w, p⟩ := by
  unfold placedWords
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ => Finset.sum_image ?_
    intro p _ p' _ h
    exact congrArg PlacedWord.p h
  · intro w _ w' _ hne
    refine Finset.disjoint_left.mpr (fun u hu hu' => hne ?_)
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hu
    obtain ⟨p', _, hp'⟩ := Finset.mem_image.mp hu'
    exact List.ofFn_injective (congrArg PlacedWord.w (hp.trans hp'.symm))

/-- The rest energy lies in the range of the energy. -/
private theorem near_one_aux {P : Params} (hP : Physical P) (q : Projection) : IsNearShell P q 1 :=
    by
  have hβ : 0 < contourShift P := lt_min (by norm_num) (div_pos hP.hγ (mul_pos (by norm_num) hP.hm))
  exact ⟨by simpa using half_pos hβ, fun _ => rfl⟩

/-- The regulated local integrand of a zero term is zero. -/
private theorem zero_integral (P : Params) (T : Finset Photon) :
    IsRegulatedIntegrable P T (fun _ => 0) ∧ timeIntegral P T (fun _ => 0) = 0 := by
  have hzero : regulated P T (fun _ => 0) = fun _ => 0 :=
    funext fun s => mul_zero (regulatorFactor P T s)
  unfold IsRegulatedIntegrable timeIntegral
  rw [hzero]
  exact ⟨integrableOn_zero, integral_zero _ _⟩

/-- The sum of the momentum integrals of a word over the numbers of mass insertions. -/
private def atoms (P : Params) (q : Projection) (j k : ℕ) (u : PlacedWord) : ℂ :=
  ∑ a ∈ u.massOrders j k, bareValue P q 1 u a

/-- A finite sum over placed words depends only on its own photons and is integrable; the lemma also
gives its integral. -/
private theorem integrate_word_sum (h11 : TimeIntegralTimeValue Reference.values) {P :
    Params} (hP : Physical P)
    (q : Projection) (T : Finset Photon) (s : Finset PlacedWord) (hs :
        s ⊆ placedWords (isVertex q) T)
    (j k : ℕ) (hbudget : T.card + j + k ≤ 4) :
    let f := fun t => ∑ u ∈ s, timeValue Reference.values q 1 u j k t
    DependsOn T f ∧ IsRegulatedIntegrable P T f ∧ timeIntegral P T f = ∑ u ∈ s, atoms P q j k u :=
        by
  intro f
  have hword (u : PlacedWord) (hu : u ∈ s) :
      IsRegulatedIntegrable P T (timeValue Reference.values q 1 u j k) ∧
      timeIntegral P T (timeValue Reference.values q 1 u j k) = atoms P q j k u ∧
      DependsOn T (timeValue Reference.values q 1 u j k) := by
    have ht := named_tags (hs hu)
    have hn : u.photonCount + j + k ≤ 4 := by simpa only [PlacedWord.photonCount, ht] using hbudget
    have h := h11 P hP q u (named_fits (hs hu)) j k hn 1 (near_one_aux hP q)
    dsimp only at h
    rw [ht] at h
    exact h
  have hf (x : PhotonTimes T) : regulated P T f x =
      ∑ u ∈ s, regulated P T (timeValue Reference.values q 1 u j k) x := by
    simp only [f, regulated, Finset.mul_sum]
  have hg (u : PlacedWord) (hu : u ∈ s) := (hword u hu).1
  refine ⟨?_, ?_, ?_⟩
  · intro t ht t' ht' he
    exact Finset.sum_congr rfl fun u hu => (hword u hu).2.2 t ht t' ht' he
  · unfold IsRegulatedIntegrable
    rw [funext hf]
    exact integrable_finsetSum s hg
  · unfold timeIntegral
    simp only [hf]
    rw [integral_finsetSum s hg]
    exact Finset.sum_congr rfl fun u hu => (hword u hu).2.1

/-- A placed word and its representative have the same integrals. -/
private theorem atoms_eq_of_rename (h12 : BareValueRename) {P : Params} (hP : Physical P) {q :
    Projection}
    {T : Finset Photon} {u w : PlacedWord} (hu : u ∈ placedWords (isVertex q) T)
    (hw : w ∈ representatives (isVertex q) T.card) (π : Equiv.Perm Photon)
    (hmap : u.w = w.w.map π) (hp : u.p = w.p)
    {j k : ℕ} (hb : T.card + j + k ≤ 4) :
    atoms P q j k u = atoms P q j k w := by
  have horder := (Finset.mem_filter.mp hw).2.1
  exact (h12 P hP q w u (named_fits (Finset.mem_filter.mp hw).1) (named_fits hu)
    π hmap hp j k (horder.symm ▸ hb) 1 (near_one_aux hP q)).symm

/-- The side orders depend only on the sides of the photons in the set. -/
private theorem colour_agree {c d : Sides} {T : Finset Photon} (h : ∀ i ∈ T, c i = d i) :
    ordersOf c T = ordersOf d T := by
  have hc (a : Side) : sideCount c a T = sideCount d a T := by
    unfold sideCount
    congr 1
    exact Finset.filter_congr fun i hi => by rw [h i hi]
  simp only [ordersOf, hc]

/-- If all photons are on one side, all orders are on this side. -/
private theorem colour_const {side : Side} (hs : side = Side.before ∨ side = Side.after) (T :
    Finset Photon) :
    ordersOf (fun _ => side) T = oneSided side T.card := by
  rcases hs with rfl | rfl <;> simp [ordersOf, sideCount, oneSided, Side.before, Side.after,
      Side.crossing]

/-- There is exactly one member of `sidesOn T` with given sides on `T`. -/
private theorem sum_palette_agree (T : Finset Photon) (p : SideOrders) (d : Sides) (f : Sides → ℂ) :
    (∑ c ∈ sidesOn T with ordersOf c T = p, if ∀ i ∈ T, c i = d i then f c else 0) =
      if ordersOf d T = p then f (restrictSides d T) else 0 := by
  have hd : ∀ i ∈ T, restrictSides d T i = d i := by
    intro i hi
    simp only [restrictSides, ite_eq_left hi]
  have hsingle :
      ((sidesOn T).filter fun c => ∀ i ∈ T, c i = d i) = {restrictSides d T} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, ha⟩
      funext i
      by_cases hi : i ∈ T
      · simpa only [restrictSides, ite_eq_left hi] using ha i hi
      · rw [restrictSides, ite_eq_right hi]
        exact (Finset.mem_filter.mp hc).2 i hi
    · rintro rfl
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hd⟩
      intro i hi
      simp only [restrictSides, ite_eq_right hi]
  rw [← Finset.sum_filter, Finset.filter_comm, hsingle]
  simp only [Finset.sum_filter, Finset.sum_singleton, colour_agree hd]

/-- If all photons are on the side, the bare self-energy is the sum over all self-energy words. -/
private theorem bareS_as_sum (c : Sides) (side : Side) (j : ℕ) (T : Finset Photon)
    (hc : ∀ i ∈ T, c i = side) :
    (fun t => selfEnergyTerm Reference.values side j c t T) =
      fun t => ∑ u ∈ placedWords false T, timeValue Reference.values .self 1 u j 0 t := by
  funext t
  rw [selfEnergyTerm, bareSelfEnergy, ite_eq_left hc, sum_named_words]
  simp [places, timeValue, WordValues.selfEnergy]

/-- The self-energy of a side depends only on the sides of its photons. -/
private theorem side_agree {c d : Sides} {T : Finset Photon} (h : ∀ i ∈ T, c i = d i)
    (side : Side) (j : ℕ) (t : Times) :
    selfEnergyTerm Reference.values side j c t T = selfEnergyTerm Reference.values side j d t T :=
        by
  have he : (∀ i ∈ T, c i = side) ↔ (∀ i ∈ T, d i = side) :=
    ⟨fun hc i hi => (h i hi).symm.trans (hc i hi), fun hd i hi => (h i hi).trans (hd i hi)⟩
  simp only [selfEnergyTerm, bareSelfEnergy, he]

/-- The sum over all self-energy words is `n!` times the sum over the representatives. -/
private theorem side_atom_sum (h12 : BareValueRename) (h07 : SumPlacedWords) {P : Params} (hP :
    Physical P)
    (T : Finset Photon) (j : ℕ) (hb : T.card + j + 0 ≤ 4) :
    (∑ u ∈ placedWords false T, atoms P .self j 0 u) =
      (T.card.factorial : ℂ) * massJetSplit P .self 1 j 0 T.card := by
  rw [massJetSplit, ite_eq_left hb]
  apply h07 false T (atoms P .self j 0)
  intro u hu w hw π hmap hp
  exact atoms_eq_of_rename h12 hP (q := .self) hu hw π hmap hp hb

/-- The self-energy of a side is integrable and contributes only if all its photons are on this
side. -/
private theorem side_reading (h11 : TimeIntegralTimeValue Reference.values) (h12 :
    BareValueRename) (h07 : SumPlacedWords)
    {P : Params} (hP : Physical P) (c : Sides) (side : Side) (T : Finset Photon) (j : ℕ)
    (hb : T.card + j + 0 ≤ 4) :
    let f := fun t => selfEnergyTerm Reference.values side j c t T
    DependsOn T f ∧ IsRegulatedIntegrable P T f ∧ timeIntegral P T f =
      if ∀ i ∈ T, c i = side then (T.card.factorial : ℂ) * massJetSplit P .self 1 j 0 T.card
      else 0 := by
  dsimp only
  by_cases hc : ∀ i ∈ T, c i = side
  · rw [bareS_as_sum c side j T hc, ite_eq_left hc]
    obtain ⟨hl, hg, ht⟩ := integrate_word_sum h11 hP .self T (placedWords false T)
      (fun _ h => h) j 0 hb
    exact ⟨hl, hg, ht.trans (side_atom_sum h12 h07 hP T j hb)⟩
  · have hz : (fun t => selfEnergyTerm Reference.values side j c t T) = fun _ => 0 := by
      funext t
      simp only [selfEnergyTerm, bareSelfEnergy, ite_eq_right hc]
    rw [hz, ite_eq_right hc]
    exact ⟨fun _ _ _ _ _ => rfl, zero_integral P T⟩

/-- The bare self-energies of one side have the momentum integrals of the words as coefficients. -/
theorem hasCoefficients_selfEnergy : HasCoefficientsSelfEnergy := by
  intro h11 h12 h07 P hP b _ side hs j hj
  refine ⟨?_, ?_, ?_⟩
  · intro p _ hp
    have hp0 : SideOrders.total p = 0 := by omega
    simp [onSide, hp0, massJetSplit, keys_zero]
  · intro T hT c _ t _
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst T
    simp only [selfEnergyTerm, bareSelfEnergy, words_empty, Finset.sum_empty, ite_self]
  · intro T hT
    have hb : T.card + j + 0 ≤ 4 := by omega
    have hread (c : Sides) := side_reading h11 h12 h07 hP c side T j hb
    refine ⟨?_, ?_⟩
    · intro c _
      obtain ⟨hl, hg, _⟩ := hread c
      refine ⟨hg, ?_⟩
      intro d hd t ht s hs' htime
      exact (hl t ht s hs' htime).trans (side_agree hd side j s)
    · intro p _ hp
      calc
        sidedIntegral P T p (selfEnergyTerm Reference.values side j) =
            ∑ c ∈ sidesOn T with ordersOf c T = p, if ∀ i ∈ T, c i = side then
              (T.card.factorial : ℂ) * massJetSplit P .self 1 j 0 T.card else 0 :=
          Finset.sum_congr rfl fun c _ => (hread c).2.2
        _ = _ := by
          rw [sum_palette_agree T p (fun _ => side), colour_const hs, onSide, hp]
          by_cases h : p = oneSided side T.card
          · rw [ite_eq_left h.symm, ite_eq_left h]
          · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

/-- The vertex test selects the magnetic or charge projector. -/
private def vertexTest (m : Bool) : Projection := if m then .pauli else .charge

/-- Both vertex projections need an external vertex. -/
private theorem vertexTest_isVertex (m : Bool) : isVertex (vertexTest m) = true := by
  cases m <;> rfl

/-- The photons of the word have the sides that the place of the external vertex gives them. -/
private abbrev matchesTint (c : Sides) (T : Finset Photon) (u : PlacedWord) : Prop :=
  ∀ i ∈ T, c i = sidesAt u.w u.cut i

/-- Renaming the photons does not change the side orders of a word. -/
private theorem facing_eq_of_rename {u w : PlacedWord} (π : Equiv.Perm Photon)
    (hmap : u.w = w.w.map π) (hp : u.p = w.p) : wordOrders u = wordOrders w := by
  have hcut : u.cut = w.cut := by
    unfold PlacedWord.cut PlacedWord.sites
    rw [hmap, hp]
    cases w.p <;> simp [markedWord]
  have htint (i : Photon) : sidesAt u.w u.cut (π i) = sidesAt w.w w.cut i := by
    unfold sidesAt
    rw [hcut, hmap, ← List.map_take, List.count_map_of_injective _ _ π.injective]
  have htags (i : Photon) : π i ∈ u.photons ↔ i ∈ w.photons := by
    simp [PlacedWord.photons, hmap, List.mem_map, π.injective.eq_iff]
  have hcount (a : Side) : sideCount (sidesAt u.w u.cut) a u.photons =
      sideCount (sidesAt w.w w.cut) a w.photons := by
    unfold sideCount
    symm
    refine Finset.card_nbij π ?_ π.injective.injOn ?_
    · intro i hi
      simpa only [Finset.mem_coe, Finset.mem_filter, htags, htint] using hi
    · intro i hi
      refine ⟨π.symm i, ?_, π.apply_symm_apply i⟩
      have hmem : π (π.symm i) ∈ u.photons.filter (fun l => sidesAt u.w u.cut l = a) := by
        simpa only [Finset.mem_coe, Equiv.apply_symm_apply] using hi
      simpa only [Finset.mem_coe, Finset.mem_filter, htags, htint] using hmem
  simp only [wordOrders, ordersOf, hcount]

/-- The bare vertex is the sum over the placed words that match the assignment of sides. -/
private theorem bareV_as_sum (m : Bool) (c : Sides) (j k : ℕ) (T : Finset Photon) :
    (fun t => vertexTerm Reference.values m j k c t T) =
      fun t => ∑ u ∈ (placedWords true T).filter (matchesTint c T),
        timeValue Reference.values (vertexTest m) 1 u j k t := by
  funext t
  rw [Finset.sum_filter, sum_named_words, vertexTerm, bareVertex]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [places, ite_true, List.length_ofFn]
  rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : ∀ i ∈ T, c i = sidesAt (List.ofFn w) p i
  · have hm : matchesTint c T ⟨List.ofFn w, some p⟩ := h
    rw [ite_eq_left h, ite_eq_left hm]
    cases m <;> rfl
  · have hm : ¬ matchesTint c T ⟨List.ofFn w, some p⟩ := h
    rw [ite_eq_right h, ite_eq_right hm]

/-- Without photons the bare vertex term vanishes. -/
private theorem vertex_empty (m : Bool) (j k : ℕ) (c : Sides) (t : Times) :
    vertexTerm Reference.values m j k c t ∅ = 0 := by
  simp only [vertexTerm, bareVertex, words_empty, Finset.sum_empty]

/-- The bare vertex depends only on the sides of the photons in the set. -/
private theorem vertex_agree {c d : Sides} {T : Finset Photon} (h : ∀ i ∈ T, c i = d i)
    (m : Bool) (j k : ℕ) :
    (fun t => vertexTerm Reference.values m j k c t T) =
        fun t => vertexTerm Reference.values m j k d t T := by
  rw [bareV_as_sum, bareV_as_sum]
  funext t
  refine Finset.sum_congr (Finset.filter_congr (fun u _ => ?_)) (fun _ _ => rfl)
  exact ⟨fun hc i hi => (h i hi).symm.trans (hc i hi), fun hd i hi => (h i hi).trans (hd i hi)⟩

/-- The regulated integral of the bare vertex is the sum of the integrals of the matching words. -/
private theorem vertex_reading (h11 : TimeIntegralTimeValue Reference.values) {P : Params} (hP :
    Physical P)
    (c : Sides) (m : Bool) (T : Finset Photon) (j k : ℕ) (hb : T.card + j + k ≤ 4) :
    let f := fun t => vertexTerm Reference.values m j k c t T
    DependsOn T f ∧ IsRegulatedIntegrable P T f ∧
      timeIntegral P T f = ∑ u ∈ (placedWords true T).filter (matchesTint c T),
        atoms P (vertexTest m) j k u := by
  dsimp only
  rw [bareV_as_sum]
  apply integrate_word_sum h11 hP (vertexTest m) T _ ?_ j k hb
  rw [vertexTest_isVertex]
  exact Finset.filter_subset _ _

/-- Every vertex word matches exactly one assignment of sides, which has the side orders of the
word. -/
private theorem sum_vertex_paintings (T : Finset Photon) (p : SideOrders) (f : PlacedWord → ℂ) :
    (∑ c ∈ sidesOn T with ordersOf c T = p,
      ∑ u ∈ (placedWords true T).filter (matchesTint c T), f u) =
      ∑ u ∈ placedWords true T, if wordOrders u = p then f u else 0 := by
  calc
    _ = ∑ c ∈ sidesOn T with ordersOf c T = p, ∑ u ∈ placedWords true T,
          if matchesTint c T u then f u else 0 :=
      Finset.sum_congr rfl fun c _ => by rw [Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [wordOrders, named_tags hu]
      exact sum_palette_agree T p (sidesAt u.w u.cut) (fun _ => f u)

/-- The sum over the vertex words with given side orders is a multiple of `vertexJet`. -/
private theorem vertex_atom_sum (h12 : BareValueRename) (h07 : SumPlacedWords) {P : Params} (hP :
    Physical P)
    (m : Bool) (T : Finset Photon) (p : SideOrders) (j k : ℕ)
    (hdeg : SideOrders.total p = T.card) (hb : T.card + j + k ≤ 4) :
    (∑ u ∈ placedWords true T, if wordOrders u = p then atoms P (vertexTest m) j k u else 0) =
      (T.card.factorial : ℂ) * vertexJet P m j k p := by
  calc
    _ = (T.card.factorial : ℂ) * ∑ w ∈ representatives true T.card,
          if wordOrders w = p then atoms P (vertexTest m) j k w else 0 := by
      apply h07 true T (fun u => if wordOrders u = p then atoms P (vertexTest m) j k u else 0)
      intro u hu w hw π hmap hp
      have hu' : u ∈ placedWords (isVertex (vertexTest m)) T := by rwa [vertexTest_isVertex]
      have hw' : w ∈ representatives (isVertex (vertexTest m)) T.card :=
          by rwa [vertexTest_isVertex]
      rw [facing_eq_of_rename π hmap hp,
        atoms_eq_of_rename h12 hP (q := vertexTest m) hu' hw' π hmap hp hb]
    _ = _ := by
      simp only [vertexJet, hdeg, ite_eq_left hb, Finset.sum_filter, vertexTest, atoms]

/-- The bare vertices have the momentum integrals of the words as coefficients. -/
theorem hasCoefficients_vertex : HasCoefficientsVertex := by
  intro h11 h12 h07 P hP b _ m j k _ _
  refine ⟨?_, ?_, ?_⟩
  · intro p _ hp
    have hp0 : SideOrders.total p = 0 := by omega
    simp only [vertexJet, hp0, keys_zero, Finset.filter_empty, Finset.sum_empty, ite_self]
  · intro T hT c _ t _
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst T
    exact vertex_empty m j k c t
  · intro T hT
    by_cases hb : T.card + j + k ≤ 4
    · have hread (c : Sides) := vertex_reading h11 hP c m T j k hb
      refine ⟨?_, ?_⟩
      · intro c _
        obtain ⟨hl, hg, _⟩ := hread c
        refine ⟨hg, ?_⟩
        intro d hd t ht s hs htime
        exact (hl t ht s hs htime).trans (congrFun (vertex_agree hd m j k) s)
      · intro p _ hp
        calc
          sidedIntegral P T p (vertexTerm Reference.values m j k) =
              ∑ c ∈ sidesOn T with ordersOf c T = p,
                  ∑ u ∈ (placedWords true T).filter (matchesTint c T),
                atoms P (vertexTest m) j k u :=
            Finset.sum_congr rfl fun c _ => (hread c).2.2
          _ = _ := (sum_vertex_paintings T p _).trans (vertex_atom_sum h12 h07 hP m T p j k hp hb)
    · -- When the subtracted budget is zero, an over-budget reading only sees empty tags.
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst T
      have hzero := zero_integral P (∅ : Finset Photon)
      refine ⟨?_, ?_⟩
      · intro c _
        refine ⟨?_, ?_⟩
        · simpa only [vertex_empty] using hzero.1
        · intro d _ t _ s _ _
          simp only [vertex_empty]
      · intro p _ hp
        have hp0 : SideOrders.total p = 0 := hp
        simp only [sidedIntegral, vertex_empty, hzero.2, Finset.sum_const_zero, vertexJet, hp0,
            keys_zero,
          Finset.filter_empty, Finset.sum_empty, ite_self, mul_zero]

end

end QED.FourLoop.GroupV.Link
