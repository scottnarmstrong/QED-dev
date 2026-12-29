/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# The sum of the graphs with given side orders
-/

@[expose] public section

open QED.WickModel QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.OpenCatalogue.Routing (Soft)
open Filter Topology
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- A canonical key has the degree used to select it. -/
private theorem key_order {i : ℕ} {u : PlacedWord} (hu : u ∈ representatives true i) :
    u.photonCount = i :=
  (Finset.mem_filter.mp hu).2.1

/-- The magnetic moment and the charge of a graph with given side orders are the values of its
word; from the statements it depends on. -/
theorem hasProjection_entry_of : PhysicalValueEq → SoftEntryVertex → IsChargeOfEntry →
    HasProjectionEntry := by
  intro h05 h11 hcharge P D hP m p hp i hi u hu r hr e he hcode
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
  have ho := key_order hu
  have hmem (q : Projection) (hv : isVertex q = true) : IsEntry q (SideOrders.total p) u r := by
    refine ⟨by omega, by omega, ?_, (List.mem_filter.mp hr).1⟩
    simpa only [ho, hv] using hu
  have heV : e ∈ vertexCatalogue (SideOrders.total p) := by
    have he' : e ∈ coreEntries (SideOrders.total p) := (List.mem_filter.mp he).1
    exact (List.mem_filter.mp he').1
  have hlo : 1 ≤ SideOrders.total p := hi₁.trans hi₂
  cases m with
  | false =>
    exact hcharge P D hP (SideOrders.total p) hlo hp.2 u r (hmem .charge rfl) e heV hcode
  | true =>
    have hrange : IsOrderFor .pauli (SideOrders.total p) := ⟨hlo, hp.2⟩
    have hm := hmem .pauli rfl
    change Soft P.m (entryVertex P D e) (unitFactor P .pauli (SideOrders.total p) * entryValue P D
        .pauli 1 u r)
    rw [← (h05 P D hP .pauli (SideOrders.total p) hrange 1 (near_one P hP .pauli) u r hm).2]
    exact h11 P D hP (SideOrders.total p) hrange u r hm e heV hcode

/-- The two tests supported by the vertex catalogue. -/
private abbrev vertexTest (m : Bool) : Projection := if m then .pauli else .charge

/-- The codes of all words with counterterms with the side orders `p`. -/
private def rowCodes (p : SideOrders) : List (List (ℕ × ℕ)) :=
  (List.range (SideOrders.total p)).flatMap fun i =>
    (representatives true (i+1)).toList.flatMap fun u => (contactsWith p u).map (wordCode u)

/-- Each occurrence in the row-code list comes from a key and its decoration. -/
private theorem mem_rowCodes {p : SideOrders} {c : List (ℕ × ℕ)} :
    c ∈ rowCodes p ↔ ∃ i ∈ Finset.Icc 1 (SideOrders.total p), ∃ u ∈ representatives true i,
      ∃ r ∈ contactsWith p u, wordCode u r = c := by
  simp only [rowCodes, List.mem_flatMap, List.mem_range, Finset.mem_toList, List.mem_map,
    Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, u, hu, r, hr, hc⟩
    exact ⟨i+1, ⟨by omega, by omega⟩, u, hu, r, hr, hc⟩
  · rintro ⟨i, ⟨hi₁, hi₂⟩, u, hu, r, hr, hc⟩
    have hi : i - 1 + 1 = i := by omega
    exact ⟨i-1, by omega, u, by rwa [hi], r, hr, hc⟩

/-- Summing over a flat-mapped list sums the contributions of each constituent list. -/
private theorem sum_map_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → ℂ) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]

/-- Evaluating each row code in the list recovers the row sum with multiplicities. -/
private theorem rowCodes_sum (P : Params) (D : Ct) (m : Bool) (p : SideOrders)
    (value : List (ℕ × ℕ) → ℂ)
    (hrow : ∀ i ∈ Finset.Icc 1 (SideOrders.total p), ∀ u ∈ representatives true i,
        ∀ r ∈ contactsWith p u,
      value (wordCode u r) = entryValue P D (vertexTest m) 1 u r) :
    ((rowCodes p).map value).sum = wordSum P D m p := by
  have hrange : (List.range (SideOrders.total p)).map (·+1) = List.range' 1 (SideOrders.total p) :=
      by
    rw [List.range'_eq_map_range]
    simp only [Nat.add_comm 1]
  rw [rowCodes, sum_map_flatMap, wordSum, ← List.toFinset_range'_1_1,
    List.sum_toFinset _ List.nodup_range', ← hrange, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun i hi => ?_
  have hi' : i + 1 ∈ Finset.Icc 1 (SideOrders.total p) :=
    Finset.mem_Icc.mpr ⟨by omega, List.mem_range.mp hi⟩
  rw [sum_map_flatMap, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left (hrow (i+1) hi' u hu))

/-- Either vertex projection has a unique value. -/
private theorem projects_unique {P : Params} {D : Ct} {m : Bool} {e : CatalogueEntry 1} {Y Y' :
    EntryValues}
    (h : HasProjection P D m Y e) (h' : HasProjection P D m Y' e) : Y e = Y' e := by
  cases m with
  | false => exact tendsto_nhds_unique (show IsChargeOf P D Y e from h) h'
  | true => exact Soft.unique h h'

/-- Both vertex projectors use the normalization appearing in `unpack`. -/
private theorem scale_vertex (P : Params) (m : Bool) (n : ℕ) :
    unitFactor P (vertexTest m) n = (P.e : ℂ) * loopFactor P ^ n := by
  cases m <;> rfl

/-- The vertex normalization is nonzero for physical parameters. -/
private theorem scale_vertex_ne_zero {P : Params} (hP : Physical P) (m : Bool) (n : ℕ) :
    unitFactor P (vertexTest m) n ≠ 0 := by
  have he : (P.e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.he
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hx : loopFactor P ≠ 0 :=
    div_ne_zero (pow_ne_zero _ he) (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
  rw [scale_vertex]
  exact mul_ne_zero he (pow_ne_zero _ hx)

/-- One normalized value works for all entries having a given row code. -/
private theorem value_of_code (hrow : HasProjectionEntry) (P : Params) (D : Ct) (hP : Physical P)
    (m : Bool) (p : SideOrders) (hp : IsRelevant m p) (c : List (ℕ × ℕ)) (hc : c ∈ rowCodes p) :
    ∃ a : ℂ, ∀ e ∈ entriesWith p, e.code = c →
      HasProjection P D m (fun _ => unitFactor P (vertexTest m) (SideOrders.total p) * a) e := by
  obtain ⟨i, hi, u, hu, r, hr, rfl⟩ := mem_rowCodes.mp hc
  exact ⟨entryValue P D (vertexTest m) 1 u r, hrow P D hP m p hp i hi u hu r hr⟩

/-- Either vertex test has total degree at most four. -/
private theorem range_le_four {m : Bool} {p : SideOrders} (hp : IsRelevant m p) :
    SideOrders.total p ≤ 4 := by
  cases m <;> exact hp.2.trans (by decide)

/-- The graphs with given side orders have values, and their sum is the sum over the words with
counterterms; from the statements it depends on. -/
theorem graphSum_eq_wordSum_of : CodesEntriesWith → HasProjectionEntry → GraphSumEqWordSum := by
  intro h02 hrow P D hP m p hp
  have hperm : ((entriesWith p).map CatalogueEntry.code).Perm (rowCodes p) :=
      h02 p hp.1 (range_le_four hp)
  have hscale := scale_vertex_ne_zero hP m (SideOrders.total p)
  let value (c : List (ℕ × ℕ)) : ℂ :=
    if hc : c ∈ rowCodes p then Classical.choose (value_of_code hrow P D hP m p hp c hc)
    else 0
  let Y₀ : EntryValues := fun e => unitFactor P (vertexTest m) (SideOrders.total p) * value e.code
  have hY₀ (e) (he : e ∈ entriesWith p) : HasProjection P D m Y₀ e := by
    have hc : e.code ∈ rowCodes p := hperm.mem_iff.mp (List.mem_map.mpr ⟨e, he, rfl⟩)
    have h := (Classical.choose_spec (value_of_code hrow P D hP m p hp e.code hc)) e he rfl
    have hvalue : Y₀ e = unitFactor P (vertexTest m) (SideOrders.total p) *
        Classical.choose (value_of_code hrow P D hP m p hp e.code hc) := by
      dsimp only [Y₀, value]
      rw [dite_eq_left hc]
    cases m with
    | false =>
      change IsChargeOf P D Y₀ e
      unfold IsChargeOf
      rw [hvalue]
      exact h
    | true =>
      change Soft P.m (entryVertex P D e) (Y₀ e)
      rw [hvalue]
      exact h
  have hagree (i) (hi : i ∈ Finset.Icc 1 (SideOrders.total p)) (u) (hu : u ∈ representatives true i)
      (r) (hr : r ∈ contactsWith p u) : value (wordCode u r) =
          entryValue P D (vertexTest m) 1 u r := by
    have hc := mem_rowCodes.mpr ⟨i, hi, u, hu, r, hr, rfl⟩
    obtain ⟨e, he, hcode⟩ := List.mem_map.mp (hperm.mem_iff.mpr hc)
    have h := projects_unique (hY₀ e he) (hrow P D hP m p hp i hi u hu r hr e he hcode)
    change unitFactor P (vertexTest m) (SideOrders.total p) * value e.code =
      unitFactor P (vertexTest m) (SideOrders.total p) * entryValue P D (vertexTest m) 1 u r at h
    rw [hcode] at h
    exact mul_left_cancel₀ hscale h
  refine ⟨⟨Y₀, hY₀⟩, fun Y hY => ?_⟩
  calc
    graphSum P Y p = ((entriesWith p).map fun e => value e.code).sum := by
      unfold graphSum
      apply congrArg List.sum
      refine List.map_congr_left fun e he => ?_
      change Y e / ((P.e : ℂ) * loopFactor P ^ SideOrders.total p) = _
      rw [projects_unique (hY e he) (hY₀ e he), ← scale_vertex P m (SideOrders.total p)]
      exact mul_div_cancel_left₀ _ hscale
    _ = ((rowCodes p).map value).sum := by
      change ((entriesWith p).map (value ∘ CatalogueEntry.code)).sum = _
      rw [← List.map_map]
      exact (hperm.map value).sum_eq
    _ = wordSum P D m p := rowCodes_sum P D m p value hagree

/-- Canonical vertex keys have a proper word and a legal interior probe. -/
private theorem key_vertex_spec {n : ℕ} {u : PlacedWord} (hu : u ∈ representatives true n) :
    IsIrreducibleWord u.photons u.w ∧ u.w.length = 2*n ∧
      ∃ j, u.p = some j ∧ 1 ≤ j ∧ j < u.w.length := by
  have ho := key_order hu
  have hn := (Finset.mem_filter.mp hu).1
  unfold placedWords at hn
  obtain ⟨w, hw, hplace⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hplace
  change p ∈ (Finset.Ico 1 (List.ofFn w).length).image some at hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
  have hproper := (Finset.mem_filter.mp hw).2
  refine ⟨?_, ?_, j, rfl, hlo, hhi⟩
  · change IsIrreducibleWord (List.ofFn w).toFinset (List.ofFn w)
    rwa [hproper.2.1]
  · change (List.ofFn w).length = 2 * n
    rw [List.length_ofFn, ← hproper.2.1]
    exact congrArg (2 * ·) ho

/-- The same canonical key fits either vertex test. -/
private theorem key_fits {n : ℕ} {u : PlacedWord} (hu : u ∈ representatives true n) (m : Bool) :
    u.IsFor (vertexTest m) := by
  obtain ⟨hproper, _, j, hj, hlo, hhi⟩ := key_vertex_spec hu
  refine ⟨hproper, ?_, ?_⟩
  · rw [hj]
    exact ⟨hlo, hhi⟩
  · rw [hj]
    cases m <;> rfl

/-- A one-photon vertex key has exactly one site on each side of the probe. -/
private theorem one_photon_sites {n : ℕ} {u : PlacedWord} (hu : u ∈ representatives true n)
    (ho : u.photonCount = 1) : u.cut = 1 ∧ u.sites.length - 1 - u.cut = 1 := by
  obtain ⟨_, hlen, j, hj, hlo, hhi⟩ := key_vertex_spec hu
  have hn := key_order hu
  have hw : u.w.length = 2 := by omega
  have hj₁ : j = 1 := by omega
  have hp : u.p = some 1 := by simpa only [hj₁] using hj
  have hpts : u.sites.length = 3 := by simp [PlacedWord.sites, hp, markedWord, hw]
  have hcut : u.cut = 1 := by simp [PlacedWord.cut, hp]
  exact ⟨hcut, by rw [hcut, hpts]⟩

/-- A proper word has a crossing at its interior probe. -/
private theorem key_facing_pos {n : ℕ} {u : PlacedWord} (hu : u ∈ representatives true n) :
    0 < (wordOrders u).1 := by
  obtain ⟨hproper, _, j, hj, hlo, hhi⟩ := key_vertex_spec hu
  have hcut : u.cut = j := by simp [PlacedWord.cut, hj]
  obtain ⟨i, hi, hc⟩ := hproper.2.2.2 j hlo hhi
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, by simp [sidesAt, hcut, hc]⟩⟩

/-- Each tag contributes once to the degree of a facing profile. -/
private theorem facing_degree (u : PlacedWord) : SideOrders.total (wordOrders u) = u.photonCount :=
    by
  have h := Finset.card_eq_sum_card_fiberwise (f := sidesAt u.w u.cut)
    (s := u.photons) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Fin.sum_univ_three] at h
  exact h.symm

/-- The central profiles have the same crossing count and bounded side counts. -/
private def centralProfiles (p : SideOrders) : Finset SideOrders :=
  (SideOrders.below p).filter fun q => q.1 = p.1

/-- Subprofiles are bounded coordinatewise. -/
private theorem mem_subprofile {p q : SideOrders} :
    q ∈ SideOrders.below p ↔ q.1 ≤ p.1 ∧ q.2.1 ≤ p.2.1 ∧ q.2.2 ≤ p.2.2 := by
  simp [SideOrders.below, Finset.mem_product, Finset.mem_range]

/-- For central profiles the crossing coordinate is fixed. -/
private theorem mem_centralProfiles {p q : SideOrders} :
    q ∈ centralProfiles p ↔ q.1 = p.1 ∧ q.2.1 ≤ p.2.1 ∧ q.2.2 ≤ p.2.2 := by
  rw [centralProfiles, Finset.mem_filter, mem_subprofile]
  constructor
  · rintro ⟨⟨_, hl, hr⟩, hz⟩
    exact ⟨hz, hl, hr⟩
  · rintro ⟨hz, hl, hr⟩
    exact ⟨⟨hz.le, hl, hr⟩, hz⟩

/-- Every row in a direction has a central profile in that direction's box. -/
private theorem facing_mem_centralProfiles {p : SideOrders} {u : PlacedWord} {row : Contacts}
    (h : row ∈ contactsWith p u) : wordOrders u ∈ centralProfiles p := by
  have h' := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  rw [← h'.2, mem_centralProfiles]
  change (wordOrders u).1 = (wordOrders u).1 + 0 ∧
    (wordOrders u).2.1 ≤ (wordOrders u).2.1 + incomingContacts u row ∧
    (wordOrders u).2.2 ≤ (wordOrders u).2.2 + outgoingContacts u row
  omega

/-- The change of profile spends exactly the sum of the two side increments. -/
private theorem central_degree_add {p q : SideOrders} (h : q ∈ centralProfiles p) :
    SideOrders.total q + (p.2.1 - q.2.1) + (p.2.2 - q.2.2) = SideOrders.total p := by
  obtain ⟨hz, hl, hr⟩ := mem_centralProfiles.mp h
  unfold SideOrders.total
  omega

/-- Ordinary decorations spending the specified increments on the two sides. -/
private def sideRows (u : PlacedWord) (l r : ℕ) : List Contacts :=
  (contactsOfOrder u.sites.length (l+r)).filter fun row =>
    isCore u row && incomingContacts u row == l && outgoingContacts u row == r

/-- The directional row filter fixes the increments of the two sides. -/
private theorem byDir_eq_sides (p : SideOrders) (u : PlacedWord) (hq :
    wordOrders u ∈ centralProfiles p) :
    contactsWith p u = sideRows u (p.2.1 - (wordOrders u).2.1) (p.2.2 - (wordOrders u).2.2) := by
  have hd := central_degree_add hq
  rw [facing_degree] at hd
  unfold contactsWith sideRows
  rw [show SideOrders.total p - u.photonCount = (p.2.1 - (wordOrders u).2.1) +
      (p.2.2 - (wordOrders u).2.2) by omega]
  obtain ⟨hz, hl, hr⟩ := mem_centralProfiles.mp hq
  apply List.filter_congr
  intro row _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, contactOrders, Prod.ext_iff]
  change (isCore u row = true ∧ ((wordOrders u).1 + 0 = p.1 ∧
    (wordOrders u).2.1 + incomingContacts u row = p.2.1 ∧ (wordOrders u).2.2 +
        outgoingContacts u row = p.2.2)) ↔
    ((isCore u row = true ∧ incomingContacts u row = p.2.1 - (wordOrders u).2.1) ∧
    outgoingContacts u row = p.2.2 - (wordOrders u).2.2)
  constructor
  · rintro ⟨hord, _, hleft, hright⟩
    exact ⟨⟨hord, by omega⟩, by omega⟩
  · rintro ⟨⟨hord, hleft⟩, hright⟩
    exact ⟨hord, by omega, by omega, by omega⟩

/-- Convolution powers preserve agreement through a fixed degree. -/
private theorem power_agreement {h : ℕ} {a b : Coefficients} (hab : AgreeUpTo h a b) (j : ℕ) :
    AgreeUpTo h (convolutionPower a j) (convolutionPower b j) := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro n hn
    simp only [convolutionPower, convolution]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [hab i (by omega), ih (n - i) (by omega)]

/-- Bring the innermost of three independent sums to the outside. -/
private theorem sum_move_out {α β γ : Type} (s : Finset α) (t : Finset β) (v : Finset γ)
    (f : α → β → γ → ℂ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ v, f a b c) = ∑ c ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c := by
  calc
    _ = ∑ a ∈ s, ∑ c ∈ v, ∑ b ∈ t, f a b c :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The number of mass insertions before the external vertex. -/
private def leftPower (u : PlacedWord) (a : u.Insertions) : ℕ :=
  ∑ i, if i.val < u.cut then (a i).val else 0

/-- The number of mass insertions after the external vertex. -/
private def rightPower (u : PlacedWord) (a : u.Insertions) : ℕ :=
  ∑ i, if u.cut ≤ i.val then (a i).val else 0

/-- The two jet powers partition the extra powers of the word. -/
private theorem extras_eq (u : PlacedWord) (a : u.Insertions) :
    u.insertionCount a = leftPower u a + rightPower u a := by
  unfold PlacedWord.insertionCount leftPower rightPower
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < u.cut
  · simp [hi, Nat.not_le.mpr hi]
  · simp [hi, Nat.le_of_not_gt hi]

/-- A jet fixes the final gap to zero and specifies both side powers. -/
private theorem mem_jets {u : PlacedWord} {j k : ℕ} {a : u.Insertions} :
    a ∈ u.massOrders j k ↔ (∀ i, i.val + 1 = u.sites.length → a i = 0) ∧
      leftPower u a = j ∧ rightPower u a = k := by
  simp [PlacedWord.massOrders, Reference.massOrders, leftPower, rightPower]

/-- Group the allowed patterns by their powers on either side of the probe. -/
private theorem sum_patterns_by_jets (u : PlacedWord) (d : ℕ) (hd : u.photonCount + d ≤ 4)
    (f : u.Insertions → ℂ) :
    (∑ a ∈ insertionPatterns u d, f a) = ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
      if j + k ≤ d then ∑ a ∈ u.massOrders j k, f a else 0 := by
  calc
    _ = ∑ a ∈ insertionPatterns u d, ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
        if leftPower u a = j ∧ rightPower u a = k then f a else 0 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hex := (Finset.mem_filter.mp ha).2.2
      rw [extras_eq] at hex
      have hj : leftPower u a ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
      have hk : rightPower u a ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
      have hinner (j : ℕ) :
          (∑ k ∈ Finset.range 5, if leftPower u a = j ∧ rightPower u a = k then f a else 0) =
          if leftPower u a = j then f a else 0 := by
        by_cases hj' : leftPower u a = j
        · simp only [hj', true_and, Finset.sum_ite_eq, ite_eq_left hk, ite_true]
        · simp [hj']
      simp_rw [hinner, Finset.sum_ite_eq, ite_eq_left hj]
    _ = ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5, ∑ a ∈ insertionPatterns u d,
        if leftPower u a = j ∧ rightPower u a = k then f a else 0 :=
      (sum_move_out _ _ _ _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter]
      by_cases h : j + k ≤ d
      · rw [ite_eq_left h]
        apply Finset.sum_congr ?_ (fun _ _ => rfl)
        ext a
        simp only [insertionPatterns, Finset.mem_filter, Finset.mem_univ, true_and,
          PlacedWord.IsAllowed, extras_eq, mem_jets]
        constructor
        · rintro ⟨⟨⟨ha, _⟩, _⟩, hj, hk⟩
          exact ⟨ha, hj, hk⟩
        · rintro ⟨ha, hj, hk⟩
          exact ⟨⟨⟨ha, by omega⟩, by omega⟩, hj, hk⟩
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero
        intro a ha
        simp only [insertionPatterns, Finset.mem_filter, Finset.mem_univ, true_and,
          PlacedWord.IsAllowed, extras_eq] at ha
        obtain ⟨⟨_, hd'⟩, hj, hk⟩ := ha
        omega

/-- Commute the row list sum with the finite sum of patterns. -/
private theorem list_sum_finset_sum {α β : Type} (L : List α) (s : Finset β)
    (f : α → β → ℂ) :
    (L.map fun x => ∑ y ∈ s, f x y).sum = ∑ y ∈ s, (L.map fun x => f x y).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- Powers of a sequence with zero constant term start at their power degree. -/
private theorem power_vanish {a : Coefficients} (ha : a 0 = 0) {j n : ℕ} (hn : n < j) :
    convolutionPower a j n = 0 := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    rw [convolutionPower, convolution]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    by_cases hz : i = 0
    · rw [hz, ha, zero_mul]
    · rw [ih (by omega : n - i < j), mul_zero]

/-- The mass counterterm series starts at degree one. -/
private theorem H_zero (D : Ct) : massSeries D 0 = 0 := by
  simp [massSeries, convolution, insertionSeries, countertermCoeff, Pi.sub_apply]

/-- Only the zeroth mass power has a nonzero constant coefficient. -/
private theorem H_power_zero (D : Ct) (j : ℕ) :
    convolutionPower (massSeries D) j 0 = if j = 0 then 1 else 0 := by
  cases j with
  | zero => rfl
  | succ j => simp [convolutionPower, convolution, H_zero]

/-- The correction needs three increments on one side and a bare central word. -/
private def cubicWeight (D : Ct) (l r j k : ℕ) : ℂ :=
  if (l = 3 ∨ r = 3) ∧ j = 0 ∧ k = 0 then wardDefect D else 0

/-- At degree four or less the two side factors have at most one cubic correction. -/
private theorem side_product (h05 : SideWeightEq) (D : Ct) (hD : HasLowerWard D) {n : ℕ} {u :
    PlacedWord}
    (hu : u ∈ representatives true n) (l r j k : ℕ) (hbudget : u.photonCount + l + r ≤ 4) :
    sideWeight D u.cut j l * sideWeight D (u.sites.length-1-u.cut) k r =
      convolutionPower (massSeries D) j l * convolutionPower (massSeries D) k r +
          cubicWeight D l r j k := by
  have ho : 0 < u.photonCount := Finset.card_pos.mpr (key_fits hu true).1.1
  rw [h05 D hD u.cut j l (by omega), h05 D hD (u.sites.length-1-u.cut) k r (by omega)]
  by_cases hl : l = 3
  · have hr : r = 0 := by omega
    have hcut := (one_photon_sites hu (by omega)).1
    subst l
    subst r
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;>
      simp [cubicWeight, hj, hk, hcut, H_power_zero]
  · by_cases hr : r = 3
    · have hl₀ : l = 0 := by omega
      have hcut := (one_photon_sites hu (by omega)).2
      subst l
      subst r
      by_cases hj : j = 0 <;> by_cases hk : k = 0 <;>
        simp [cubicWeight, hj, hk, hcut, H_power_zero, mul_add]
    · simp [cubicWeight, hl, hr]

/-- The bare atom sum with the prescribed powers on either side. -/
private def jetAtoms (P : Params) (m : Bool) (u : PlacedWord) (j k : ℕ) : ℂ :=
  ∑ a ∈ u.massOrders j k, bareValue P (vertexTest m) 1 u a

/-- The central jet multiplied by the two folded mass coefficients. -/
private def weightedAtoms (P : Params) (m : Bool) (u : PlacedWord) (j k l r : ℕ) : ℂ :=
  if u.photonCount + j + k ≤ 4 then
    jetAtoms P m u j k * (convolutionPower (bareMassSeries P) j l * convolutionPower
        (bareMassSeries P) k r)
  else 0

/-- The cubic contribution uses only the bare jet with both powers zero. -/
private theorem sum_cubicWeights (P : Params) (D : Ct) (m : Bool) (u : PlacedWord) (l r : ℕ) :
    (∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
        cubicWeight D l r j k * jetAtoms P m u j k) =
      if l = 3 ∨ r = 3 then wardDefect D * jetAtoms P m u 0 0 else 0 := by
  have hinner (j : ℕ) :
      (∑ k ∈ Finset.range 5, cubicWeight D l r j k * jetAtoms P m u j k) =
        if j = 0 then (if l = 3 ∨ r = 3 then wardDefect D * jetAtoms P m u 0 0 else 0) else 0 := by
    by_cases hj : j = 0
    · subst j
      by_cases hside : l = 3 ∨ r = 3 <;> simp [cubicWeight, hside, ite_mul]
    · simp [cubicWeight, hj]
  simp_rw [hinner]
  simp

/-- Expand the rows and group their powers by the two jets. -/
private theorem rows_expand (h04 : EntryValueEqSum) (P : Params) (D : Ct) (hP : Physical P) (m :
    Bool)
    (u : PlacedWord) (hu : u.IsFor (vertexTest m)) (l r : ℕ) (hbudget : u.photonCount + l + r ≤ 4) :
    ((sideRows u l r).map (entryValue P D (vertexTest m) 1 u)).sum =
      ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5, if j + k ≤ l+r then
        ∑ a ∈ u.massOrders j k, ((sideRows u l r).map fun row => insertionWeight D u row a).sum *
          bareValue P (vertexTest m) 1 u a
      else 0 := by
  have hrow (row : Contacts) (hmem : row ∈ sideRows u l r) :
      entryValue P D (vertexTest m) 1 u row =
        ∑ a ∈ insertionPatterns u (l+r), insertionWeight D u row a * bareValue P (vertexTest m) 1 u
            a :=
    (h04 P D hP (vertexTest m) 1 (near_one P hP _) u hu (l+r) (by omega)
      row (List.mem_filter.mp hmem).1).2
  rw [congrArg List.sum (List.map_congr_left hrow), list_sum_finset_sum]
  simp_rw [List.sum_map_mul_right]
  exact sum_patterns_by_jets u (l+r) (by omega) _

/-- The side factors reduce the expanded rows to folded coefficients and a cubic term. -/
private theorem row_sum_by_jets (h04 : EntryValueEqSum) (hfactor : SumInsertionWeightSides) (h05 :
    SideWeightEq)
    (P : Params) (D : Ct) (hP : Physical P) (hD : HasLowerWard D) {h : ℕ}
    (hmass : AgreeUpTo h (massSeries D) (bareMassSeries P)) (m : Bool) {n : ℕ} {u :
        PlacedWord} (hu : u ∈ representatives true n)
    (l r : ℕ) (hl : l ≤ h) (hr : r ≤ h) (hbudget : u.photonCount + l + r ≤ 4) :
    ((sideRows u l r).map (entryValue P D (vertexTest m) 1 u)).sum =
      (∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5, weightedAtoms P m u j k l r) +
        (if l = 3 ∨ r = 3 then wardDefect D * jetAtoms P m u 0 0 else 0) := by
  rw [rows_expand h04 P D hP m u (key_fits hu m) l r hbudget, ← sum_cubicWeights P D m u l r]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hjk : j + k ≤ l+r
  · have hdegree : u.photonCount + j + k ≤ 4 := by omega
    rw [ite_eq_left hjk, weightedAtoms, ite_eq_left hdegree, jetAtoms, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hweight : ((sideRows u l r).map fun row => insertionWeight D u row a).sum =
        sideWeight D u.cut j l * sideWeight D (u.sites.length-1-u.cut) k r :=
      hfactor D u (key_fits hu true) l r hbudget j k hdegree a ha
    rw [hweight, side_product h05 D hD hu l r j k hbudget,
      power_agreement hmass j l hl, power_agreement hmass k r hr, add_mul]
    rw [mul_comm (convolutionPower (bareMassSeries P) j l * convolutionPower (bareMassSeries P) k
        r)]
  · have hzero : bareMassSeries P 0 = 0 := (hmass 0 (Nat.zero_le _)).symm.trans (H_zero D)
    have hprod : convolutionPower (bareMassSeries P) j l * convolutionPower (bareMassSeries P) k r
        = 0 := by
      by_cases hj : l < j
      · rw [power_vanish hzero hj, zero_mul]
      · rw [power_vanish hzero (show r < k by omega), mul_zero]
    have hcubic : cubicWeight D l r j k = 0 := by
      apply ite_eq_right
      rintro ⟨_, hj, hk⟩
      omega
    simp [hjk, weightedAtoms, hprod, hcubic]

/-- Group the row sum by the facing profile of its central key. -/
private theorem byRows_grouped (P : Params) (D : Ct) (m : Bool) (p : SideOrders) (hp : 0 < p.1) :
    wordSum P D m p =
      ∑ q ∈ centralProfiles p, ∑ u ∈ representatives true (SideOrders.total q) with wordOrders u =
          q,
        ((contactsWith p u).map (entryValue P D (vertexTest m) 1 u)).sum := by
  let value (u : PlacedWord) := ((contactsWith p u).map (entryValue P D (vertexTest m) 1 u)).sum
  change (∑ i ∈ Finset.Icc 1 (SideOrders.total p), ∑ u ∈ representatives true i, value u) =
    ∑ q ∈ centralProfiles p, ∑ u ∈ representatives true (SideOrders.total q) with wordOrders u = q,
        value u
  calc
    _ = ∑ i ∈ Finset.Icc 1 (SideOrders.total p), ∑ u ∈ representatives true i,
        ∑ q ∈ centralProfiles p,
        if wordOrders u = q then value u else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_ite_eq]
      by_cases hf : wordOrders u ∈ centralProfiles p
      · rw [ite_eq_left hf]
      · have hnil : contactsWith p u = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro row hmem hfilter
          exact hf (facing_mem_centralProfiles (List.mem_filter.mpr ⟨hmem, hfilter⟩))
        simp [hf, value, hnil]
    _ = ∑ i ∈ Finset.Icc 1 (SideOrders.total p), ∑ q ∈ centralProfiles p,
        ∑ u ∈ representatives true i,
        if wordOrders u = q then value u else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q ∈ centralProfiles p, ∑ i ∈ Finset.Icc 1 (SideOrders.total p),
        ∑ u ∈ representatives true i,
        if wordOrders u = q then value u else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hz := (mem_centralProfiles.mp hq).1
      have hpos : 1 ≤ SideOrders.total q := by unfold SideOrders.total; omega
      have hdeg := central_degree_add hq
      have hm : SideOrders.total q ∈ Finset.Icc 1 (SideOrders.total p) := Finset.mem_Icc.mpr ⟨hpos,
          by omega⟩
      rw [Finset.sum_eq_single_of_mem _ hm, ← Finset.sum_filter]
      intro i _ hi
      refine Finset.sum_eq_zero fun u hu => ite_eq_right fun hface => ?_
      exact hi ((key_order hu).symm.trans ((facing_degree u).symm.trans (congrArg SideOrders.total
          hface)))

/-- The lifted left sequence is supported on profiles with only a left coordinate. -/
private theorem lift_left (a : Coefficients) (p : SideOrders) :
    onSide Side.before a p = if p.1 = 0 ∧ p.2.2 = 0 then a p.2.1 else 0 := by
  rcases p with ⟨z, l, r⟩
  by_cases hz : z = 0 <;> by_cases hr : r = 0 <;> simp [onSide, oneSided, SideOrders.total, hz, hr]

/-- The lifted right sequence is supported on profiles with only a right coordinate. -/
private theorem lift_right (a : Coefficients) (p : SideOrders) :
    onSide Side.after a p = if p.1 = 0 ∧ p.2.1 = 0 then a p.2.2 else 0 := by
  have hrl : Side.after ≠ Side.before := by decide
  rcases p with ⟨z, l, r⟩
  by_cases hz : z = 0 <;> by_cases hl : l = 0 <;> simp [onSide, oneSided, SideOrders.total, hrl,
      hz, hl]

/-- The two side sequences contribute only at the unique monochromatic split. -/
private theorem side_convolution (a b : Coefficients) (p : SideOrders) :
    OrderSeries.mul (onSide Side.before a) (onSide Side.after b) p =
      if p.1 = 0 then a p.2.1 * b p.2.2 else 0 := by
  unfold OrderSeries.mul
  calc
    _ = ∑ q ∈ SideOrders.below p, if q = (0, p.2.1, 0) then
        (if p.1 = 0 then a p.2.1 * b p.2.2 else 0) else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hl := (mem_subprofile.mp hq).2.1
      rw [lift_left, lift_right]
      change (if q.1 = 0 ∧ q.2.2 = 0 then a q.2.1 else 0) *
        (if p.1 - q.1 = 0 ∧ p.2.1 - q.2.1 = 0 then b (p.2.2 - q.2.2) else 0) = _
      by_cases h : q = (0, p.2.1, 0)
      · subst q
        by_cases hz : p.1 = 0 <;> simp [hz]
      · rw [ite_eq_right h]
        by_cases hleft : q.1 = 0 ∧ q.2.2 = 0
        · have hright : ¬ (p.1 - q.1 = 0 ∧ p.2.1 - q.2.1 = 0) := by
            intro hs
            have heq : q.2.1 = p.2.1 := by omega
            exact h (Prod.ext hleft.1 (Prod.ext heq hleft.2))
          simp [hright]
        · simp [hleft]
    _ = _ := by
      rw [Finset.sum_ite_eq', ite_eq_left (mem_subprofile.mpr (by simp))]

/-- Convolving the sides leaves the crossing count of the central profile unchanged. -/
private theorem folded_central (P : Params) (m : Bool) (p : SideOrders) :
    withSideMasses P m p =
      ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5, ∑ q ∈ centralProfiles p,
        vertexJet P m j k q *
          (convolutionPower (bareMassSeries P) j (p.2.1 - q.2.1) * convolutionPower (bareMassSeries
              P) k (p.2.2 - q.2.2)) := by
  simp only [withSideMasses, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  change (∑ q ∈ SideOrders.below p, vertexJet P m j k q *
    OrderSeries.mul (onSide Side.before (convolutionPower (bareMassSeries P) j))
      (onSide Side.after (convolutionPower (bareMassSeries P) k)) (p-q)) = _
  rw [centralProfiles, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hle := (mem_subprofile.mp hq).1
  have hz : (p - q).1 = 0 ↔ q.1 = p.1 := by
    change p.1 - q.1 = 0 ↔ _
    omega
  simp only [side_convolution, hz, mul_ite, mul_zero]
  rfl

/-- The folded sum, grouped in the same order as the expanded rows. -/
private theorem folded_grouped (P : Params) (m : Bool) (p : SideOrders) :
    withSideMasses P m p =
      ∑ q ∈ centralProfiles p, ∑ u ∈ representatives true (SideOrders.total q) with wordOrders u =
          q,
        ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
          weightedAtoms P m u j k (p.2.1 - q.2.1) (p.2.2 - q.2.2) := by
  rw [folded_central, sum_move_out]
  refine Finset.sum_congr rfl fun q _ => ?_
  calc
    _ = ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 5,
        ∑ u ∈ representatives true (SideOrders.total q) with wordOrders u = q,
          weightedAtoms P m u j k (p.2.1 - q.2.1) (p.2.2 - q.2.2) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases h : SideOrders.total q + j + k ≤ 4
      · simp only [vertexJet, ite_eq_left h, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu => ?_
        have ho := key_order (Finset.mem_filter.mp hu).1
        simp [weightedAtoms, jetAtoms, ho, h, Finset.sum_mul]
      · simp only [vertexJet, ite_eq_right h, zero_mul]
        symm
        refine Finset.sum_eq_zero fun u hu => ?_
        have ho := key_order (Finset.mem_filter.mp hu).1
        simp [weightedAtoms, ho, h]
    _ = _ := sum_move_out _ _ _ _

/-- A cubic side increment leaves exactly one central crossing and no central side tags. -/
private theorem side_three_iff {p q : SideOrders} (hp : 0 < p.1) (hd : SideOrders.total p ≤ 4)
    (hq : q ∈ centralProfiles p) :
    (p.2.1 - q.2.1 = 3 ∨ p.2.2 - q.2.2 = 3) ↔
      (p = (1,3,0) ∨ p = (1,0,3)) ∧ q = (1,0,0) := by
  obtain ⟨hz, hl, hr⟩ := mem_centralProfiles.mp hq
  rcases p with ⟨pz, pl, pr⟩
  rcases q with ⟨qz, ql, qr⟩
  dsimp [SideOrders.total] at hp hd hz hl hr
  change (pl - ql = 3 ∨ pr - qr = 3) ↔ _
  simp only [Prod.mk.injEq]
  omega

/-- The one-photon keys all have the pure crossing profile. -/
private theorem facing_one {u : PlacedWord} (hu : u ∈ representatives true 1) : wordOrders u =
    (1,0,0) := by
  have hz := key_facing_pos hu
  have hd := (facing_degree u).trans (key_order hu)
  unfold SideOrders.total at hd
  have hc : (wordOrders u).1 = 1 := by omega
  have hl : (wordOrders u).2.1 = 0 := by omega
  have hr : (wordOrders u).2.2 = 0 := by omega
  exact Prod.ext hc (Prod.ext hl hr)

/-- The bare pure crossing jet is the order-one Pauli coefficient. -/
private theorem one_crossing_atoms (P : Params) :
    (∑ u ∈ representatives true (SideOrders.total (1,0,0)) with wordOrders u = (1,0,0),
        jetAtoms P true u 0 0) =
      massJet P .pauli 1 0 1 := by
  have hfilter : ((representatives true 1).filter fun u => wordOrders u = (1,0,0)) =
      representatives true 1 :=
    Finset.filter_true_of_mem fun u hu => facing_one hu
  change (∑ u ∈ (representatives true 1).filter (fun u => wordOrders u = (1,0,0)),
      jetAtoms P true u 0 0) = _
  rw [hfilter]
  simp only [massJet, Finset.sum_apply, Nat.zero_add, Finset.sum_range_one, Nat.zero_sub]
  rfl

/-- The cubic terms give one Pauli coefficient in either exceptional direction. -/
private theorem defect_grouped (P : Params) (D : Ct) (m : Bool) (p : SideOrders) (hp :
    IsRelevant m p) :
    (∑ q ∈ centralProfiles p, ∑ u ∈ representatives true (SideOrders.total q) with wordOrders u = q,
      if p.2.1 - q.2.1 = 3 ∨ p.2.2 - q.2.2 = 3 then
        wardDefect D * jetAtoms P m u 0 0 else 0) = orderDefect P D p := by
  have hside {q : SideOrders} (hq : q ∈ centralProfiles p) :=
    side_three_iff hp.1 (range_le_four hp) hq
  by_cases hprofile : p = (1,3,0) ∨ p = (1,0,3)
  · have hdegree : SideOrders.total p = 4 := by rcases hprofile with rfl | rfl <;> rfl
    have hm : m = true := by
      cases m with
      | false =>
        have hsmall : SideOrders.total p ≤ 3 := hp.2
        omega
      | true => rfl
    subst m
    have hq₀ : (1,0,0) ∈ centralProfiles p := by
      apply mem_centralProfiles.mpr
      rcases hprofile with rfl | rfl <;> decide
    rw [orderDefect, ite_eq_left hprofile, Finset.sum_eq_single_of_mem _ hq₀]
    · simp only [(hside hq₀).mpr ⟨hprofile, rfl⟩, ite_true]
      rw [← Finset.mul_sum, one_crossing_atoms]
    · intro q hq hne
      simp [hside hq, hne]
  · rw [orderDefect, ite_eq_right hprofile]
    refine Finset.sum_eq_zero fun q hq => ?_
    simp [hside hq, hprofile]

/-- The sum over the words with counterterms is the vertex series with the mass series on both
sides, up to one term in set 1; from the statements it depends on. -/
theorem wordSum_eq_of : EntryValueEqSum → SumInsertionWeightSides → SideWeightEq → ∀ h, (h =
    2 ∨ h = 3) → WordSumEq h := by
  intro h04 hfactor h05 h _ P D hP hD hmass m p hp hl hr
  rw [byRows_grouped P D m p hp.1, folded_grouped, ← defect_grouped P D m p hp]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨hkey, hface⟩ := Finset.mem_filter.mp hu
  have hfacing : wordOrders u ∈ centralProfiles p := hface.symm ▸ hq
  rw [byDir_eq_sides p u hfacing, hface]
  have ho := key_order hkey
  have hdegree := central_degree_add hq
  have hbudget := range_le_four hp
  exact row_sum_by_jets h04 hfactor h05 P D hP hD hmass m hkey
    (p.2.1 - q.2.1) (p.2.2 - q.2.2) (by omega) (by omega) (by omega)

end

end QED.FourLoop.GroupV.Link
