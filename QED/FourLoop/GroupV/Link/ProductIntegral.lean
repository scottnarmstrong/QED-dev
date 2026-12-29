/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# Integrals of products, and the sum over all numberings of the photons
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.DimReg.DilVal (orth mem_orth measurableSet_orth)
open QED.ThreeLoopE.SetEShp (setERegulator)

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- Schwinger parameters on two disjoint sets, joined to parameters on the union. -/
private abbrev clockUnion {T U : Finset Photon} (h : Disjoint T U) :
    PhotonTimes T × PhotonTimes U ≃ᵐ PhotonTimes (T ∪ U) :=
  MeasurableEquiv.piFinsetUnion (fun _ : Photon => ℝ) h

/-- On the left set the joined parameters are the left ones. -/
private theorem clockUnion_apply_left {T U : Finset Photon} (h : Disjoint T U)
    (s : PhotonTimes T) (t : PhotonTimes U) {i : Photon} (hi : i ∈ T) (hu : i ∈ T ∪ U) :
    clockUnion h (s, t) ⟨i, hu⟩ = s ⟨i, hi⟩ := by
  change Equiv.piFinsetUnion (fun _ : Photon => ℝ) h (s, t) ⟨i, hu⟩ = _
  exact Equiv.piFinsetUnion_left (fun _ : Photon => ℝ) h hi hu

/-- On the right set the joined parameters are the right ones. -/
private theorem clockUnion_apply_right {T U : Finset Photon} (h : Disjoint T U)
    (s : PhotonTimes T) (t : PhotonTimes U) {i : Photon} (hi : i ∈ U) (hu : i ∈ T ∪ U) :
    clockUnion h (s, t) ⟨i, hu⟩ = t ⟨i, hi⟩ := by
  change Equiv.piFinsetUnion (fun _ : Photon => ℝ) h (s, t) ⟨i, hu⟩ = _
  exact Equiv.piFinsetUnion_right (fun _ : Photon => ℝ) h hi hu

/-- The extended parameters agree on the left set. -/
private theorem extend_clockUnion_left {T U : Finset Photon} (h : Disjoint T U)
    (s : PhotonTimes T) (t : PhotonTimes U) {i : Photon} (hi : i ∈ T) :
    extendTimes (T ∪ U) (clockUnion h (s, t)) i = extendTimes T s i := by
  have hu : i ∈ T ∪ U := Finset.mem_union_left U hi
  simpa only [extendTimes, dite_eq_left hu, dite_eq_left hi] using clockUnion_apply_left h s t hi hu

/-- The extended parameters agree on the right set. -/
private theorem extend_clockUnion_right {T U : Finset Photon} (h : Disjoint T U)
    (s : PhotonTimes T) (t : PhotonTimes U) {i : Photon} (hi : i ∈ U) :
    extendTimes (T ∪ U) (clockUnion h (s, t)) i = extendTimes U t i := by
  have hu : i ∈ T ∪ U := Finset.mem_union_right T hi
  simpa only [extendTimes, dite_eq_left hu, dite_eq_left hi] using clockUnion_apply_right h s t hi
      hu

/-- Positive Schwinger parameters, extended by ones, are positive. -/
theorem extend_mem_orth {T : Finset Photon} {s : PhotonTimes T} (hs : s ∈ orth (↥T)) :
    extendTimes T s ∈ orth Photon := by
  rw [mem_orth] at hs ⊢
  intro i
  by_cases hi : i ∈ T
  · simpa only [extendTimes, dite_eq_left hi] using hs ⟨i, hi⟩
  · simp [extendTimes, hi]

/-- The joined parameters are positive exactly if both parts are positive. -/
private theorem clockUnion_preimage_orth {T U : Finset Photon} (h : Disjoint T U) :
    clockUnion h ⁻¹' orth (↥(T ∪ U)) = orth (↥T) ×ˢ orth (↥U) := by
  ext p
  rcases p with ⟨s, t⟩
  simp only [Set.mem_preimage, Set.mem_prod, mem_orth]
  constructor
  · intro hs
    constructor
    · intro ⟨i, hi⟩
      have hu : i ∈ T ∪ U := Finset.mem_union_left U hi
      simpa only [clockUnion_apply_left h s t hi hu] using hs ⟨i, hu⟩
    · intro ⟨i, hi⟩
      have hu : i ∈ T ∪ U := Finset.mem_union_right T hi
      simpa only [clockUnion_apply_right h s t hi hu] using hs ⟨i, hu⟩
  · rintro ⟨hs, ht⟩ ⟨i, hi⟩
    rcases Finset.mem_union.mp hi with hiT | hiU
    · rw [clockUnion_apply_left h s t hiT hi]
      exact hs ⟨i, hiT⟩
    · rw [clockUnion_apply_right h s t hiU hi]
      exact ht ⟨i, hiU⟩

/-- The regulator factor of a disjoint union is the product of the two factors. -/
private theorem factor_clockUnion (P : Params) {T U : Finset Photon} (h : Disjoint T U)
    (s : PhotonTimes T) (t : PhotonTimes U) :
    regulatorFactor P (T ∪ U) (clockUnion h (s, t)) =
        regulatorFactor P T s * regulatorFactor P U t := by
  have hprod (F : ℝ → ℝ) :
      (∏ i ∈ T ∪ U, F (extendTimes (T ∪ U) (clockUnion h (s, t)) i)) =
        (∏ i ∈ T, F (extendTimes T s i)) * (∏ i ∈ U, F (extendTimes U t i)) := by
    rw [Finset.prod_union h]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => congrArg F (extend_clockUnion_left h s t hi)
    · exact Finset.prod_congr rfl fun i hi => congrArg F (extend_clockUnion_right h s t hi)
  unfold regulatorFactor setERegulator
  rw [hprod (fun x => Real.exp (-((P.mγ / P.m) ^ 2 * x)) -
        Real.exp (-((P.Λ / P.m) ^ 2 * x))), show
      (∏ i ∈ T ∪ U, extendTimes (T ∪ U) (clockUnion h (s, t)) i) =
        (∏ i ∈ T, extendTimes T s i) * (∏ i ∈ U, extendTimes U t i) from hprod id,
    mul_div_mul_comm, Complex.ofReal_mul]

/-- Locality makes the joined integrand the product of the two local integrands. -/
private theorem localFn_clockUnion (P : Params) {T U : Finset Photon} (h : Disjoint T U)
    {f g : Times → ℂ} (hf : DependsOn T f) (hg : DependsOn U g)
    {s : PhotonTimes T} {t : PhotonTimes U} (hs : s ∈ orth (↥T)) (ht : t ∈ orth (↥U)) :
    regulated P (T ∪ U) (fun x => f x * g x) (clockUnion h (s, t)) =
      regulated P T f s * regulated P U g t := by
  have hj : clockUnion h (s, t) ∈ orth (↥(T ∪ U)) := by
    change (s, t) ∈ clockUnion h ⁻¹' orth (↥(T ∪ U))
    rw [clockUnion_preimage_orth h]
    exact ⟨hs, ht⟩
  have hj' := extend_mem_orth hj
  simp only [regulated, factor_clockUnion,
    hf _ hj' _ (extend_mem_orth hs) (fun _ => extend_clockUnion_left h s t),
    hg _ hj' _ (extend_mem_orth ht) (fun _ => extend_clockUnion_right h s t)]
  ac_rfl

/-- Joining the parameters preserves the volume on the positive parameters. -/
private theorem clockUnion_measurePreserving {T U : Finset Photon} (h : Disjoint T U) :
    MeasurePreserving (clockUnion h) ((volume.restrict (orth (↥T))).prod
      (volume.restrict (orth (↥U)))) (volume.restrict (orth (↥(T ∪ U)))) := by
  have hm := (volume_preserving_piFinsetUnion (fun _ : Photon => ℝ) h).restrict_preimage_emb
    (clockUnion h).measurableEmbedding (orth (↥(T ∪ U)))
  rw [clockUnion_preimage_orth h, Measure.volume_eq_prod, ← Measure.prod_restrict] at hm
  exact hm

/-- The local integrands separate almost everywhere for the restricted product measure. -/
private theorem localFn_clockUnion_ae (P : Params) {T U : Finset Photon} (h : Disjoint T U)
    {f g : Times → ℂ} (hf : DependsOn T f) (hg : DependsOn U g) :
    (regulated P (T ∪ U) (fun x => f x * g x) ∘ clockUnion h)
      =ᵐ[(volume.restrict (orth (↥T))).prod (volume.restrict (orth (↥U)))]
      (fun p => regulated P T f p.1 * regulated P U g p.2) := by
  rw [Measure.prod_restrict]
  exact (ae_restrict_mem ((measurableSet_orth (ι := ↥T)).prod
    (measurableSet_orth (ι := ↥U)))).mono
      (fun p hp => localFn_clockUnion P h hf hg hp.1 hp.2)

/-- **The regulated integral of a product of functions of disjoint sets of photons** is the product
of the integrals. -/
theorem timeIntegral_mul : TimeIntegralMul := by
  intro P _ T U h f g hf hg hfi hgi
  have hm := clockUnion_measurePreserving h
  have he := localFn_clockUnion_ae P h hf hg
  refine ⟨(hm.integrable_comp_emb (clockUnion h).measurableEmbedding).mp ?_, ?_⟩
  · exact (Integrable.mul_prod hfi hgi).congr he.symm
  · unfold timeIntegral
    rw [← hm.integral_comp' (regulated P (T ∪ U) (fun x => f x * g x))]
    exact (integral_congr_ae he).trans (integral_prod_mul _ _)

/-- Deleting repeated letters keeps one copy of each letter. -/
private theorem nodup_eraseDups (l : List Photon) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups]
    exact ⟨by simp, nodup_eraseDups _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Injective renaming preserves first-occurrence order. -/
private theorem map_eraseDups (f : Photon → Photon) (hf : Function.Injective f) (l : List Photon) :
    (l.map f).eraseDups = l.eraseDups.map f := by
  cases l with
  | nil => rfl
  | cons a l =>
    simp only [List.map_cons, List.eraseDups_cons, List.filter_map, Function.comp_def, hf.beq_eq]
    rw [map_eraseDups f hf]
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A placed word consists of an irreducible word of the right length and an allowed place. -/
private theorem mem_named_iff {v : Bool} {T : Finset Photon} {u : PlacedWord} :
    u ∈ placedWords v T ↔ IsIrreducibleWord T u.w ∧ u.w.length = 2 * T.card ∧ u.p ∈ places v u.w :=
        by
  classical
  constructor
  · intro hu
    obtain ⟨w, hw, hp⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨p, hp', he⟩ := Finset.mem_image.mp hp
    subst u
    exact ⟨(Finset.mem_filter.mp hw).2, List.length_ofFn, hp'⟩
  · rintro ⟨hw, hlen, hp⟩
    let w : Fin (2 * T.card) → Photon := fun i => u.w.get (Fin.cast hlen.symm i)
    have he : List.ofFn w = u.w :=
      (List.ofFn_congr hlen u.w.get).symm.trans (List.ofFn_get u.w)
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rwa [he]
    · refine Finset.mem_image.mpr ⟨u.p, ?_, ?_⟩
      · rwa [he]
      · exact congrArg (fun l => (⟨l, u.p⟩ : PlacedWord)) he

/-- A permutation of the photons takes irreducible words to irreducible words. -/
private theorem proper_map_perm {S T : Finset Photon} (π : Equiv.Perm Photon)
    (hπ : ∀ i, π i ∈ T ↔ i ∈ S) {l : List Photon} (hl : IsIrreducibleWord S l) :
    IsIrreducibleWord T (l.map π) := by
  rcases hl with ⟨hn, hset, hc, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hn
    exact ⟨π i, (hπ i).2 hi⟩
  · ext i
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [List.mem_toFinset, List.mem_map, hπ, ← hset, List.mem_toFinset]
    constructor
    · rintro ⟨k, hk, hkj⟩
      exact (π.injective hkj) ▸ hk
    · exact fun hj => ⟨j, hj, rfl⟩
  · intro i hi
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [List.count_map_of_injective _ _ π.injective]
    exact hc j ((hπ j).1 hi)
  · intro j hj0 hj
    rw [List.length_map] at hj
    obtain ⟨i, hi, hcount⟩ := hp j hj0 hj
    refine ⟨π i, (hπ i).2 hi, ?_⟩
    rwa [← List.map_take, List.count_map_of_injective _ _ π.injective]

/-- Rename the letters while keeping the place. -/
private def renameKey (π : Equiv.Perm Photon) (u : PlacedWord) : PlacedWord :=
  ⟨u.w.map π, u.p⟩

/-- Renaming by the inverse permutation recovers the original word. -/
private theorem renameKey_leftInverse (π : Equiv.Perm Photon) :
    Function.LeftInverse (renameKey π.symm) (renameKey π) := by
  rintro ⟨l, p⟩
  simp [renameKey, List.map_map, Function.comp_def]

/-- Renaming takes placed words to placed words with the new photons. -/
private theorem renameKey_mem_named {v : Bool} {S T : Finset Photon} (π : Equiv.Perm Photon)
    (hπ : ∀ i, π i ∈ T ↔ i ∈ S) (hcard : S.card = T.card)
    {u : PlacedWord} (hu : u ∈ placedWords v S) : renameKey π u ∈ placedWords v T := by
  obtain ⟨hw, hlen, hp⟩ := mem_named_iff.mp hu
  refine mem_named_iff.mpr ⟨proper_map_perm π hπ hw, ?_, ?_⟩
  · simpa only [renameKey, List.length_map, hcard] using hlen
  · simpa only [renameKey, places, List.length_map] using hp

/-- The extension of a bijection of two sets of photons to all photons takes the one set to the
other. -/
private theorem extendSubtype_mem_iff {S T : Finset Photon} (e : ↥S ≃ ↥T) (i : Photon) :
    e.extendSubtype i ∈ T ↔ i ∈ S := by
  by_cases hi : i ∈ S
  · simp only [hi, e.extendSubtype_mem i hi]
  · simp only [hi, e.extendSubtype_not_mem i hi]

/-- There are `n` first photons, if `n` is the number of photons of a set. -/
private theorem first_card (T : Finset Photon) : (firstPhotons T.card).card = T.card := by
  have h : T.card ≤ 4 := by simpa only [Fintype.card_fin] using Finset.card_le_univ T
  simp only [firstPhotons, Fin.card_filter_val_lt, Nat.min_eq_right h]

/-- Index the photons by a list in which each appears once. -/
private def tagsListEquiv (l : List Photon) (hl : l.Nodup) {S : Finset Photon} (hS : l.toFinset =
    S) :
    Fin l.length ≃ ↥S :=
  (List.Nodup.getEquiv l hl).trans
    (Equiv.subtypeEquivRight fun i => by simp only [← hS, List.mem_toFinset])

/-- Lists of distinct photons of the same length determine a photon bijection by position. -/
private theorem exists_tagsEquiv_map_list {a b : List Photon} {S T : Finset Photon}
    (ha : a.Nodup) (hb : b.Nodup) (hS : a.toFinset = S) (hT : b.toFinset = T)
    (hlen : a.length = b.length) :
    ∃ e : ↥S ≃ ↥T, a.map e.extendSubtype = b := by
  let ea := tagsListEquiv a ha hS
  let eb := tagsListEquiv b hb hT
  let e := (ea.symm.trans (finCongr hlen)).trans eb
  refine ⟨e, ?_⟩
  have h (j : Fin a.length) : e.extendSubtype (a.get j) = b.get (Fin.cast hlen j) := by
    have hj : a.get j ∈ S := (ea j).2
    rw [e.extendSubtype_apply_of_mem _ hj]
    change (e (ea j)).val = _
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  calc
    a.map e.extendSubtype = List.ofFn (fun j : Fin a.length => b.get (Fin.cast hlen j)) := by
      rw [← List.ofFn_getElem_eq_map]
      exact congrArg List.ofFn (funext h)
    _ = b := (List.ofFn_congr hlen.symm b.get).symm.trans (List.ofFn_get b)

/-- Every placed word comes from a representative by renaming. -/
private theorem named_exists_rename {v : Bool} {T : Finset Photon} {u : PlacedWord} (hu :
    u ∈ placedWords v T) :
    ∃ (w : PlacedWord) (e : ↥(firstPhotons T.card) ≃ ↥T),
      w ∈ representatives v T.card ∧ renameKey e.extendSubtype w = u := by
  have hT : u.w.eraseDups.toFinset = T := by
    rw [← (mem_named_iff.mp hu).1.2.1]
    ext i
    simp
  let a := (firstPhotons T.card).sort (· ≤ ·)
  have ha : a.Nodup := Finset.sort_nodup _ _
  have hS : a.toFinset = firstPhotons T.card := Finset.sort_toFinset _ _
  have hb : u.w.eraseDups.Nodup := nodup_eraseDups u.w
  have hlen : a.length = u.w.eraseDups.length := by
    rw [← List.toFinset_card_of_nodup ha, ← List.toFinset_card_of_nodup hb, hS, hT, first_card]
  obtain ⟨e, he⟩ := exists_tagsEquiv_map_list ha hb hS hT hlen
  let π := e.extendSubtype
  let w := renameKey π.symm u
  have hπ (i : Photon) : π.symm i ∈ firstPhotons T.card ↔ i ∈ T := by
    have hi := (extendSubtype_mem_iff e (π.symm i)).symm
    change _ ↔ π (π.symm i) ∈ T at hi
    rwa [Equiv.apply_symm_apply] at hi
  have hw := renameKey_mem_named π.symm hπ (first_card T).symm hu
  refine ⟨w, e, Finset.mem_filter.mpr ⟨hw, ?_, ?_⟩, ?_⟩
  · change w.w.toFinset.card = T.card
    rw [(mem_named_iff.mp hw).1.2.1, first_card]
  · change (u.w.map π.symm).eraseDups = a
    rw [map_eraseDups _ π.symm.injective, ← he]
    change (a.map π).map π.symm = a
    simp [List.map_map, Function.comp_def]
  · simpa only [Equiv.symm_symm] using renameKey_leftInverse π.symm u

/-- The order of the first occurrences determines the renaming and the representative. -/
private theorem renameKey_inj {v : Bool} {T : Finset Photon} {u w : PlacedWord}
    (hu : u ∈ representatives v T.card) (hw : w ∈ representatives v T.card)
    {e e' : ↥(firstPhotons T.card) ≃ ↥T}
    (he : renameKey e.extendSubtype u = renameKey e'.extendSubtype w) :
    u = w ∧ e = e' := by
  have hword := congrArg (fun k : PlacedWord => k.w.eraseDups) he
  change (u.w.map e.extendSubtype).eraseDups = (w.w.map e'.extendSubtype).eraseDups at hword
  rw [map_eraseDups _ e.extendSubtype.injective, map_eraseDups _ e'.extendSubtype.injective,
      (Finset.mem_filter.mp hu).2.2, (Finset.mem_filter.mp hw).2.2] at hword
  have heq : e = e' := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have hi := (Finset.mem_sort (· ≤ ·)).mpr i.2
    have h := List.map_inj_left.mp hword (i : Photon) hi
    simpa only [Equiv.extendSubtype_apply_of_mem e _ i.2,
      Equiv.extendSubtype_apply_of_mem e' _ i.2] using h
  subst e'
  exact ⟨(renameKey_leftInverse e.extendSubtype).injective he, rfl⟩

/-- **The sum over all placed words with the photons `T`** is `n!` times the sum over one word of
each class, if renaming the photons does not change the terms. -/
theorem sum_placedWords : SumPlacedWords := by
  classical
  intro v T f hf
  let S := firstPhotons T.card
  have hcard : S.card = T.card := first_card T
  have hmem (w : PlacedWord) (e : ↥S ≃ ↥T) (hw : w ∈ representatives v T.card) :
      renameKey e.extendSubtype w ∈ placedWords v T :=
    renameKey_mem_named e.extendSubtype (extendSubtype_mem_iff e) hcard (Finset.mem_filter.mp hw).1
  let relabel (p : PlacedWord × (↥S ≃ ↥T)) := renameKey p.2.extendSubtype p.1
  calc
    (∑ u ∈ placedWords v T, f u) =
        ∑ p ∈ (representatives v T.card) ×ˢ (Finset.univ : Finset (↥S ≃ ↥T)), f p.1 := by
      symm
      apply Finset.sum_nbij relabel
      · rintro ⟨w, e⟩ hp
        exact hmem w e (Finset.mem_product.mp hp).1
      · rintro ⟨w, e⟩ hw ⟨w', e'⟩ hw' he
        obtain ⟨rfl, rfl⟩ := renameKey_inj (Finset.mem_product.mp hw).1
          (Finset.mem_product.mp hw').1 he
        rfl
      · intro u hu
        obtain ⟨w, e, hw, he⟩ := named_exists_rename hu
        exact ⟨(w, e), Finset.mem_product.mpr ⟨hw, Finset.mem_univ _⟩, he⟩
      · rintro ⟨w, e⟩ hp
        have hw := (Finset.mem_product.mp hp).1
        exact (hf _ (hmem w e hw) w hw e.extendSubtype rfl rfl).symm
    _ = _ := by
      have hn : Fintype.card (↥S ≃ ↥T) = T.card.factorial := by
        rw [Fintype.card_equiv (Finset.equivOfCardEq hcard), Fintype.card_coe, hcard]
      simp only [Finset.sum_product, Finset.sum_const, Finset.card_univ, hn,
        nsmul_eq_mul, Finset.mul_sum]

end

end QED.FourLoop.GroupV.Link
