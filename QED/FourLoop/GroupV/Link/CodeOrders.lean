/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# The orders on the two sides, read from the code of a graph
-/

@[expose] public section

open QED QED.WickModel
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The order of a vertex and its photon. -/
private abbrev Node := ℕ × Option Photon

/-- The order of the counterterms at a vertex and on the line after it. -/
def spend (t : SiteContacts) : ℕ := t.1 + t.2.sum

/-- The counterterms on a line, as vertices of the graph. -/
private def contactsOf (t : SiteContacts) : List Node := t.2.map fun k => (2 * k, none)

/-- A list of vertices with their counterterms, as vertices of the graph. -/
private def expand (ts : List (Option Photon × SiteContacts)) : List Node :=
  ts.flatMap fun (a, t) => (2 * t.1 + 1, a) :: contactsOf t

/-- Each decoration puts one tile at each site. -/
private theorem dec_length {m d : ℕ} {r : Contacts} (hr : r ∈ contactsOfOrder m d) : r.length =
    m := by
  induction m using Nat.twoStepInduction generalizing d r with
  | zero =>
    by_cases h : d = 0 <;> simp_all [contactsOfOrder]
  | one =>
    simpa [contactsOfOrder] using congrArg List.length (List.mem_singleton.mp hr)
  | more m _ ih =>
    rw [contactsOfOrder] at hr
    obtain ⟨t, _, hmap⟩ := List.mem_flatMap.mp hr
    obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp hmap
    simp [ih ht]

/-- A slice of a list sums over the corresponding interval of indices. -/
private theorem slice_sum {α : Type} (xs : List α) (a : α) (f : α → ℕ)
    (b k : ℕ) (h : b + k ≤ xs.length) :
    (((xs.drop b).take k).map f).sum =
      ∑ j ∈ Finset.Ico b (b+k), f (xs[j]?.getD a) := by
  have hlen : ((xs.drop b).take k).length = k := by
    simp only [List.length_take, List.length_drop]
    omega
  have hlist : (((xs.drop b).take k).map f) =
      List.ofFn (fun i : Fin k => f (xs[b+i.val]?.getD a)) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_ofFn, hlen]
    · intro i hi hi'
      have hi₀ : b+i < xs.length := by simp only [List.length_ofFn] at hi'; omega
      simp [List.getElem?_eq_getElem hi₀]
  rw [hlist, List.sum_ofFn,
    Fin.sum_univ_eq_sum_range (fun j => f (xs[b+j]?.getD a)), Finset.sum_Ico_eq_sum_range]
  simp

/-- A list of contacts costs twice the sum of its grades. -/
private theorem contacts_cost (t : SiteContacts) :
    ((contactsOf t).map Prod.fst).sum = 2 * t.2.sum := by
  simp only [contactsOf, List.map_map, Function.comp_def]
  simpa only [List.map_id_fun, id_eq] using List.sum_map_mul_left (l := t.2) (r := 2) (f := id)

/-- Expansion charges one unit per photon end and two per increment. -/
private theorem expand_cost {w : List (Option Photon)} {r : Contacts} (h : w.length = r.length) :
    ((expand (w.zip r)).map Prod.fst).sum = w.length + 2 * (r.map spend).sum := by
  induction w generalizing r with
  | nil => have : r = [] := by simpa using h.symm
           subst r
           rfl
  | cons a w ih =>
    cases r with
    | nil => simp at h
    | cons t r =>
      have ht := ih (r := r) (by simpa using h)
      simp only [List.zip_cons_cons, expand, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, List.length_cons, spend]
      rw [contacts_cost]
      change 2 * t.1 + 1 + 2 * t.2.sum + ((expand (w.zip r)).map Prod.fst).sum = _
      rw [ht]
      omega

/-- Expansion preserves the count of each photon tag. -/
private theorem expand_count {w : List Photon} {r : Contacts} (h : w.length = r.length) (i :
    Photon) :
    ((expand ((w.map some).zip r)).map Prod.snd).count (some i) = w.count i := by
  have hc (t : SiteContacts) : ((contactsOf t).map Prod.snd).count (some i) = 0 := by
    apply List.count_eq_zero.mpr
    simp [contactsOf]
  induction w generalizing r with
  | nil => simp [expand]
  | cons a w ih =>
    cases r with
    | nil => simp at h
    | cons t r =>
      have ht := ih (r := r) (by simpa using h)
      simp only [List.map_cons, List.zip_cons_cons, expand, List.flatMap_cons, List.cons_append,
        List.map_append, List.count_cons, List.count_append, hc, zero_add, Option.some_beq_some]
      change (((expand ((w.map some).zip r)).map Prod.snd).count (some i)) + _ = _
      rw [ht]
      by_cases hEq : a = i <;> simp [hEq]

/-- The vertices of the graph before the external vertex. -/
private def incomingNodes (u : PlacedWord) (r : Contacts) : List Node :=
  expand (((u.w.take u.cut).map some).zip (r.take u.cut))

/-- The vertices of the graph after the external vertex. -/
private def outgoingNodes (u : PlacedWord) (r : Contacts) : List Node :=
  contactsOf (contactsAt r u.cut) ++
    expand (((u.w.drop u.cut).map some).zip (r.drop (u.cut+1)))

/-- The vertex word has a cut strictly between its two ends. -/
private theorem vertex_cut {u : PlacedWord} (hf : u.IsFor .pauli) :
    0 < u.cut ∧ u.cut < u.w.length ∧ u.p = some u.cut ∧ u.sites.length = u.w.length+1 := by
  obtain ⟨_, hl, hp⟩ := hf
  cases h : u.p with
  | none => simp [h, isVertex] at hp
  | some j =>
    have hj : 0 < j ∧ j < u.w.length := by simpa [h, IsPosition] using hl
    have hcut : u.cut = j := by simp [PlacedWord.cut, h]
    refine ⟨by omega, by omega, by simp [hcut], ?_⟩
    simp only [PlacedWord.sites, markedWord, h, List.length_append, List.length_map,
        List.length_cons,
      List.length_nil, List.length_take, List.length_drop]
    omega

/-- The cut keeps the gap after the probe on the outgoing side. -/
private theorem nodes_split {u : PlacedWord} {r : Contacts} (hf : u.IsFor .pauli)
    (hr : r.length = u.sites.length) :
    nodes u r = incomingNodes u r ++ (2*(contactsAt r u.cut).1+1, none) :: outgoingNodes u r := by
  obtain ⟨_, hc, hp, hl⟩ := vertex_cut hf
  have hrc : u.cut < r.length := by omega
  have htake : ((u.w.take u.cut).map some).length = (r.take u.cut).length := by
    simp [Nat.min_eq_left hc.le, Nat.min_eq_left hrc.le]
  have htiles : r = r.take u.cut ++ contactsAt r u.cut :: r.drop (u.cut+1) := by
    conv_lhs => rw [← List.take_append_drop u.cut r]
    rw [List.drop_eq_getElem_cons hrc]
    simp [contactsAt, List.getElem?_eq_getElem hrc]
  have hpts : u.sites =
      (u.w.take u.cut).map some ++ none :: (u.w.drop u.cut).map some := by
    simp [PlacedWord.sites, markedWord, hp]
  have hz := congrArg₂ List.zip hpts htiles
  rw [List.zip_append htake, List.zip_cons_cons] at hz
  change expand (u.sites.zip r) = _
  rw [hz]
  simp [incomingNodes, outgoingNodes, expand]

/-- The prefix up to the expanded probe still records the original incoming tags. -/
private theorem incoming_count {u : PlacedWord} {r : Contacts} (hf : u.IsFor .pauli)
    (hr : r.length = u.sites.length) (i : Photon) :
    ((incomingNodes u r).map Prod.snd).count (some i) = (u.w.take u.cut).count i := by
  obtain ⟨_, hc, _, hl⟩ := vertex_cut hf
  apply expand_count
  have hrc : u.cut ≤ r.length := by omega
  simp [Nat.min_eq_left hc.le, Nat.min_eq_left hrc]

/-- The incoming block has all the costs before the probe. -/
private theorem incoming_cost {u : PlacedWord} {r : Contacts} (hf : u.IsFor .pauli)
    (hr : r.length = u.sites.length) :
    ((incomingNodes u r).map Prod.fst).sum = (u.w.take u.cut).length + 2 * incomingContacts u r :=
        by
  obtain ⟨_, hc, _, hl⟩ := vertex_cut hf
  have hrc : u.cut ≤ r.length := by omega
  have he : ((u.w.take u.cut).map some).length = (r.take u.cut).length := by
    simp [Nat.min_eq_left hc.le, Nat.min_eq_left hrc]
  rw [incomingNodes, expand_cost he, List.length_map]
  congr 1
  have hs := slice_sum r (0, []) spend 0 u.cut (by simpa using hrc)
  simpa [incomingContacts, contactsAt, spend, Nat.Ico_zero_eq_range] using hs

/-- The outgoing block includes the contacts immediately after the probe. -/
private theorem outgoing_cost {u : PlacedWord} {r : Contacts} (hf : u.IsFor .pauli)
    (hr : r.length = u.sites.length) :
    ((outgoingNodes u r).map Prod.fst).sum = (u.w.drop u.cut).length + 2 * outgoingContacts u r :=
        by
  obtain ⟨_, hc, _, hl⟩ := vertex_cut hf
  have hrc : u.cut + 1 ≤ r.length := by omega
  have he : ((u.w.drop u.cut).map some).length = (r.drop (u.cut+1)).length := by
    simp only [List.length_map, List.length_drop]
    omega
  have hs := slice_sum r (0, []) spend (u.cut+1) (r.length-(u.cut+1)) (by omega)
  rw [Nat.add_sub_of_le hrc, List.take_of_length_le (by simp), hr] at hs
  change _ = ∑ j ∈ Finset.Ico (u.cut+1) u.sites.length, spend (contactsAt r j) at hs
  have h := Finset.sum_eq_sum_Ico_succ_bot (by omega : u.cut < u.sites.length)
    (fun i => (contactsAt r i).2.sum)
  simp only [outgoingNodes, List.map_append, List.sum_append, contacts_cost, expand_cost he,
    List.length_map, hs, spend, Finset.sum_add_distrib, outgoingContacts, h]
  omega

/-- Every catalogue grade is read back from its positive cost. -/
private theorem sample_costs {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n) :
    (∑ i : Fin e.N, OpenCatalogue.cost e.g i) = 2*n+1 ∧
    ∀ i, e.kinds i = OpenCatalogue.kind (OpenCatalogue.cost e.g i) := by
  unfold vertexCatalogue at he
  obtain ⟨N, _, he⟩ := List.mem_flatMap.mp he
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp he
  unfold OpenCatalogue.entries at hr
  obtain ⟨w, hw, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hr
  have h := (OpenCatalogue.mem_codes w).mp hw
  change (∑ i : Fin N, OpenCatalogue.cost (OpenCatalogue.grad w) i) = 2*n+1 ∧
    ∀ i, OpenCatalogue.kinds w i = OpenCatalogue.kind (OpenCatalogue.cost (OpenCatalogue.grad w) i)
  rw [OpenCatalogue.cost_grad h.1]
  exact ⟨h.2, fun _ => rfl⟩

/-- On a catalogue vertex there is exactly one slot for odd cost. -/
private theorem slots_cost {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n) (i :
    Fin e.N) :
    (e.kinds i).photonSlots = OpenCatalogue.cost e.g i % 2 := by
  rw [(sample_costs he).2 i, OpenCatalogue.kind]
  split_ifs with h₁ h₂
  · simp [Wick.VertexKind.photonSlots, h₁]
  · simpa [Wick.VertexKind.photonSlots] using h₂.symm
  · simp only [Wick.VertexKind.photonSlots]
    omega

/-- Catalogue vertices have at most one photon field. -/
private theorem slots_bound {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n) (i :
    Fin e.N) :
    (e.kinds i).photonSlots ≤ 1 := by
  rw [slots_cost he]
  omega

/-- Reversing the catalogue order switches between the two index conventions. -/
private theorem get_reverse {N : ℕ} (i : Fin N) :
    (List.finRange N).reverse[i.rev.val]'(by simpa using i.rev.isLt) = i := by
  rw [List.getElem_reverse, List.getElem_finRange]
  apply Fin.ext
  change (List.finRange N).length - 1 - i.rev.val = i.val
  rw [List.length_finRange, Fin.val_rev]
  have := i.isLt
  omega

/-- The position of a catalogue vertex in the word is its reversed index. -/
private theorem idx_reverse {e : CatalogueEntry 1} (ho : e.lineOrder = (List.finRange e.N).reverse)
    (i : Fin e.N) : e.lineOrder.idxOf i = i.rev.val := by
  have hn := List.nodup_reverse.mpr (List.nodup_finRange e.N)
  have h := hn.idxOf_getElem i.rev.val (by simpa using i.rev.isLt)
  rw [get_reverse i] at h
  rwa [ho]

/-- The vertex `j` of the graph. -/
private def nodeAt (u : PlacedWord) (r : Contacts) (j : ℕ) : Node :=
  (nodes u r)[j]?.getD (0, none)

/-- Wiring identifies the cost at a catalogue vertex with its reversed word position. -/
private theorem cost_at_index {e : CatalogueEntry 1} {u : PlacedWord} {r : Contacts}
    (ho : e.lineOrder = (List.finRange e.N).reverse) (hw : HasWiring e u r) (i : Fin e.N) :
    OpenCatalogue.cost e.g i = (nodeAt u r i.rev.val).1 := by
  have hi : i.rev.val < (nodes u r).length := hw.2.1 ▸ i.rev.isLt
  have hj : i.rev.val < (List.finRange e.N).reverse.length := by simpa using i.rev.isLt
  have h := congrArg (fun l : List ℕ => l[i.rev.val]?) hw.2.2.1
  rw [ho, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, get_reverse i] at h
  rw [nodeAt, List.getElem?_eq_getElem hi]
  exact Option.some.inj h

/-- The two fields of a catalogue photon line are ordered by vertex. -/
private theorem photon_vertices {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n)
    (g : PhotonLine e.C) : g.1.1.val < g.head.1.val := by
  have h := g.key_lt_head
  have h₁ := g.1.2.isLt
  have h₂ := g.head.2.isLt
  have hb₁ := slots_bound he g.1.1
  have hb₂ := slots_bound he g.head.1
  unfold Wick.photonKey at h
  omega

/-- A slot is determined by its catalogue vertex. -/
private theorem slot_injective {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n) :
    Function.Injective (fun a : Wick.PhotonSlot e.kinds => a.1) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ (h : i = j)
  subst j
  have ha := a.isLt
  have hb := b.isLt
  have hs := slots_bound he i
  have hab : a = b := Fin.ext (by omega)
  cases hab
  rfl

/-- The unique untagged odd node at the cut is paired with the external field. -/
private theorem probe_index {n : ℕ} {e : CatalogueEntry 1} {u : PlacedWord} {r : Contacts}
    (he : e ∈ vertexCatalogue n) (ho : e.lineOrder = (List.finRange e.N).reverse) (hw :
        HasWiring e u r)
    (hf : u.IsFor .pauli) (hr : r.length = u.sites.length) :
    ∃ v : Fin e.N, v.rev.val = (incomingNodes u r).length ∧ externalPosition e = v.val := by
  let k := (incomingNodes u r).length
  have hs := nodes_split hf hr
  have hk : k < e.N := by
    rw [hw.2.1, hs, List.length_append, List.length_cons]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  let v : Fin e.N := (⟨k, hk⟩ : Fin e.N).rev
  have hv : v.rev.val = k := by simp [v]
  have hn : nodeAt u r k = (2*(contactsAt r u.cut).1+1, none) := by
    rw [nodeAt, hs, List.getElem?_append_right (by exact Nat.le_refl k)]
    simp [k]
  have hslot : 0 < (e.kinds v).photonSlots := by
    rw [slots_cost he, cost_at_index ho hw, hv, hn]
    omega
  let a : Wick.PhotonSlot e.kinds := ⟨v, ⟨0, hslot⟩⟩
  rcases hpair : e.C.1.2 (.inr a) with i | b
  · have hat : e.C.1.2 (.inl 0) = .inr a := by
      rw [← Subsingleton.elim i 0, ← hpair]
      exact (e.C.2 _).1
    exact ⟨v, hv, by simp [externalPosition, hat, a]⟩
  · have hne : a ≠ b := fun h => (e.C.2 (.inr a)).2 (h ▸ hpair)
    obtain ⟨ρ, hρ⟩ := hw.2.2.2
    let g := photonLineOfPair hpair hne
    let i := ρ.symm g
    have hi : ρ i = g := ρ.apply_symm_apply g
    have hp : g.1 = a ∨ g.head = a := by
      rcases photonLineOfPair_spec hpair hne with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
    have htag := (hρ i).1 k hk
    change (nodeAt u r k).2 = some i.val ↔ _ at htag
    have : (nodeAt u r k).2 = some i.val := htag.mpr (by
      simp only [hi, idx_reverse ho]
      rcases hp with h | h
      · exact Or.inl (by rw [h]; exact hv.symm)
      · exact Or.inr (by rw [h]; exact hv.symm))
    simp [hn] at this

/-- A catalogue sum over a slice is the cost of the corresponding word slice. -/
private theorem cost_slice {e : CatalogueEntry 1} {u : PlacedWord} {r : Contacts}
    (ho : e.lineOrder = (List.finRange e.N).reverse) (hw : HasWiring e u r)
    (b k : ℕ) (h : b+k ≤ (nodes u r).length) :
    (∑ i : Fin e.N, if b ≤ i.rev.val ∧ i.rev.val < b+k then OpenCatalogue.cost e.g i else 0) =
      ((((nodes u r).drop b).take k).map Prod.fst).sum := by
  let f : ℕ → ℕ := fun j =>
    if b ≤ j ∧ j < b+k then (nodeAt u r j).1 else 0
  have hs : (∑ i : Fin e.N, f i.rev.val) = ∑ i : Fin e.N, f i.val :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin e.N => f i.val)
  simp_rw [cost_at_index ho hw]
  change (∑ i : Fin e.N, f i.rev.val) = _
  rw [hs, Fin.sum_univ_eq_sum_range f, hw.2.1, slice_sum _ _ Prod.fst b k h]
  unfold f
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- The expanded probe separates the two side costs in reverse catalogue order. -/
private theorem catalogue_costs {e : CatalogueEntry 1} {u : PlacedWord} {r : Contacts}
    (ho : e.lineOrder = (List.finRange e.N).reverse) (hw : HasWiring e u r)
    (hf : u.IsFor .pauli) (hr : r.length = u.sites.length)
    (v : Fin e.N) (hv : v.rev.val = (incomingNodes u r).length)
    (hp : externalPosition e = v.val) :
    externalOrder e = 2*(contactsAt r u.cut).1+1 ∧
    orderAfter e = ((incomingNodes u r).map Prod.fst).sum ∧
    orderBefore e = ((outgoingNodes u r).map Prod.fst).sum := by
  let k := (incomingNodes u r).length
  let d := (outgoingNodes u r).length
  have hs := nodes_split hf hr
  have hlen : (nodes u r).length = k+1+d := by
    simp only [hs, List.length_append, List.length_cons, k, d]
    omega
  have hidx : ∀ i : Fin e.N, (i.val = externalPosition e ↔ k ≤ i.rev.val ∧ i.rev.val < k+1) ∧
      (externalPosition e < i.val ↔ 0 ≤ i.rev.val ∧ i.rev.val < 0+k) ∧
      (i.val < externalPosition e ↔ k+1 ≤ i.rev.val ∧ i.rev.val < k+1+d) := by
    intro i
    have hi := i.isLt
    have hv' := v.isLt
    have hn := hw.2.1
    change v.rev.val = k at hv
    simp only [Fin.val_rev] at hv ⊢
    omega
  have hmiddle := cost_slice ho hw k 1 (by omega)
  have hleft := cost_slice ho hw 0 k (by omega)
  have hright := cost_slice ho hw (k+1) d (by omega)
  simp only [externalOrder, orderAfter, orderBefore, hidx]
  refine ⟨hmiddle.trans ?_, hleft.trans ?_, hright.trans ?_⟩
  · rw [hs, List.drop_append_length]
    rfl
  · simp [hs, k]
  · rw [hs, List.drop_append]
    have hk : k + 1 - (incomingNodes u r).length = 1 := by simp [k]
    have hd : (incomingNodes u r).drop (k+1) = [] := List.drop_of_length_le (by simp [k])
    simp [hk, hd, d]

/-- A tag crosses the cut exactly when it occurs once in the prefix. -/
private theorem tint_z_iff (w : List Photon) (j : ℕ) (i : Photon) :
    sidesAt w j i = Side.crossing ↔ (w.take j).count i = 1 := by
  unfold sidesAt
  cases (w.take j).count i with
  | zero => decide
  | succ x =>
    cases x with
    | zero => simp
    | succ x =>
      change Side.before = Side.crossing ↔ x+2 = 1
      have hn : Side.before ≠ Side.crossing := by decide
      simp [hn]

/-- The prefix and suffix count the photon ends of their respective colours. -/
private theorem side_lengths {u : PlacedWord} (hf : u.IsFor .pauli) :
    (u.w.take u.cut).length = (wordOrders u).1 + 2*(wordOrders u).2.1 ∧
    (u.w.drop u.cut).length = (wordOrders u).1 + 2*(wordOrders u).2.2 := by
  have hsum (w : List Photon) (hw : ∀ i ∈ w, i ∈ u.photons) :
      (∑ i ∈ u.photons, w.count i) = w.length :=
    by simpa only [Multiset.coe_count, Multiset.coe_card] using
      Multiset.sum_count_eq_card (m := (w : Multiset Photon)) (by simpa using hw)
  have htag {i : Photon} (hi : i ∈ u.w) : i ∈ u.photons := by simpa [PlacedWord.photons] using hi
  have hleft := hsum (u.w.take u.cut) (fun i hi => htag (List.mem_of_mem_take hi))
  have hright := hsum (u.w.drop u.cut) (fun i hi => htag (List.mem_of_mem_drop hi))
  let c := sidesAt u.w u.cut
  have hzL : Side.crossing ≠ Side.before := by decide
  have hzR : Side.crossing ≠ Side.after := by decide
  have hlR : Side.before ≠ Side.after := by decide
  have hc₁ (i : Photon) (hi : i ∈ u.photons) :
      (u.w.take u.cut).count i = (if c i = Side.crossing then 1 else 0) +
        2*(if c i = Side.before then 1 else 0) := by
    have h := (List.take_sublist u.cut u.w).count_le i
    rw [hf.1.2.2.1 i hi] at h
    change (u.w.take u.cut).count i = (if sidesAt u.w u.cut i = Side.crossing then 1 else 0) +
        2*(if sidesAt u.w u.cut i = Side.before then 1 else 0)
    unfold sidesAt
    generalize (u.w.take u.cut).count i = m at h ⊢
    interval_cases m <;> decide
  have hc₂ (i : Photon) (hi : i ∈ u.photons) :
      (u.w.drop u.cut).count i = (if c i = Side.crossing then 1 else 0) +
        2*(if c i = Side.after then 1 else 0) := by
    have h := congrArg (List.count i) (List.take_append_drop u.cut u.w)
    rw [List.count_append, hf.1.2.2.1 i hi] at h
    change (u.w.drop u.cut).count i = (if sidesAt u.w u.cut i = Side.crossing then 1 else 0) +
        2*(if sidesAt u.w u.cut i = Side.after then 1 else 0)
    unfold sidesAt
    generalize (u.w.take u.cut).count i = m at h ⊢
    have hm : m ≤ 2 := by omega
    interval_cases m <;>
      simp [hzL.symm, hzR.symm, hzR, hlR] <;> omega
  rw [← hleft, ← hright]
  have hl := Finset.sum_congr rfl hc₁
  have hr := Finset.sum_congr rfl hc₂
  change (∑ i ∈ u.photons, (u.w.take u.cut).count i) = sideCount c Side.crossing u.photons +
      2*sideCount c Side.before u.photons ∧
    (∑ i ∈ u.photons, (u.w.drop u.cut).count i) = sideCount c Side.crossing u.photons +
        2*sideCount c Side.after u.photons
  constructor
  · simpa only [sideCount, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter] using hl
  · simpa only [sideCount, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter] using hr

/-- The catalogue's crossing test reads the second endpoint of an internal line. -/
private theorem across_line {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n)
    (g : PhotonLine e.C) :
    crossesExternal e g.1.1 = decide (externalPosition e < g.head.1.val) := by
  have hs : 0 < (e.kinds g.1.1).photonSlots := Nat.zero_lt_of_lt g.1.2.isLt
  have ha : (⟨g.1.1, ⟨0, hs⟩⟩ : Wick.PhotonSlot e.kinds) = g.1 := slot_injective he rfl
  rw [crossesExternal, dite_eq_left hs, ha, g.apply_eq_inr_head]
  rfl

/-- Every vertex counted by the catalogue is the first endpoint of a crossing line. -/
private theorem line_of_crossing {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n)
    (t : Fin e.N) (ht : t.val < externalPosition e) (ha : crossesExternal e t = true) :
    ∃ g : PhotonLine e.C, g.1.1 = t ∧ externalPosition e < g.head.1.val := by
  unfold crossesExternal at ha
  split at ha
  next hs =>
    let a : Wick.PhotonSlot e.kinds := ⟨t, ⟨0, hs⟩⟩
    change Sum.elim (fun _ => false) (fun b => decide (externalPosition e < b.1.val))
      (e.C.1.2 (.inr a)) = true at ha
    rcases hp : e.C.1.2 (.inr a) with i | b
    · simp [hp] at ha
    have hb : externalPosition e < b.1.val := by simpa [hp] using ha
    have hn : a ≠ b := by
      rintro rfl
      exact (e.C.2 (.inr a)).2 hp
    let g := photonLineOfPair hp hn
    rcases photonLineOfPair_spec hp hn with h | h
    · exact ⟨g, congrArg Sigma.fst h.1, by rwa [h.2]⟩
    · have hlt := photon_vertices he g
      change g.1.1.val < g.head.1.val at hlt
      rw [h.1, h.2] at hlt
      change b.1.val < t.val at hlt
      omega
  next => contradiction

/-- Wiring puts a tag in the crossing colour exactly when its endpoints straddle the probe. -/
private theorem wiring_crosses {n : ℕ} {e : CatalogueEntry 1} {u : PlacedWord} {r : Contacts}
    (he : e ∈ vertexCatalogue n) (ho : e.lineOrder = (List.finRange e.N).reverse) (hw :
        HasWiring e u r)
    (hf : u.IsFor .pauli) (hr : r.length = u.sites.length)
    (v : Fin e.N) (hv : v.rev.val = (incomingNodes u r).length) (hp : externalPosition e = v.val) :
    ∃ ρ : ↥u.photons ≃ PhotonLine e.C, ∀ i : ↥u.photons,
      sidesAt u.w u.cut i.val = Side.crossing ↔
        (ρ i).1.1.val < externalPosition e ∧ externalPosition e < (ρ i).head.1.val := by
  obtain ⟨ρ, hρ⟩ := hw.2.2.2
  refine ⟨ρ, ?_⟩
  let k := (incomingNodes u r).length
  have hs := nodes_split hf hr
  have hk : k < e.N := by
    change (incomingNodes u r).length < e.N
    rw [← hv]
    exact v.rev.isLt
  have hk' : 0 < k := by
    obtain ⟨hc, hc', _, _⟩ := vertex_cut hf
    obtain ⟨i, _, hi⟩ := hf.1.2.2.2 u.cut hc hc'
    have h := incoming_count hf hr i
    rw [hi] at h
    have hl := List.count_le_length (a := some i) (l := (incomingNodes u r).map Prod.snd)
    simp only [h, List.length_map] at hl
    exact hl
  have hnone : (nodeAt u r k).2 = none := by
    rw [nodeAt, hs, List.getElem?_append_right (by exact Nat.le_refl k)]
    simp [k]
  intro i
  have htags := (hρ i).1 k hk
  change (nodeAt u r k).2 = some i.val ↔ _ at htags
  rw [hnone] at htags
  have hne : k ≠ (ρ i).1.1.rev.val ∧ k ≠ (ρ i).head.1.rev.val := by
    simpa only [idx_reverse ho, reduceCtorEq, false_iff, not_or] using htags
  have h := (hρ i).2 (k-1) (by omega)
  have htake : (nodes u r).take (k-1+1) = incomingNodes u r := by
    rw [show k-1+1 = (incomingNodes u r).length by change k-1+1 = k; omega,
      hs, List.take_append_length]
  have hab := photon_vertices he (ρ i)
  have hleft := (ρ i).1.1.isLt
  have hright := (ρ i).head.1.isLt
  have hv' := v.isLt
  change v.rev.val = k at hv
  rw [htake, incoming_count hf hr i.val] at h
  simp only [idx_reverse ho, Fin.val_rev] at h hne hv
  rw [tint_z_iff, h]
  omega

/-- The outgoing catalogue endpoints are in bijection with the crossing tags. -/
private theorem crossings_eq_facing {n : ℕ} {e : CatalogueEntry 1} {u : PlacedWord}
    (he : e ∈ vertexCatalogue n) (ρ : ↥u.photons ≃ PhotonLine e.C)
    (hρ : ∀ i : ↥u.photons, sidesAt u.w u.cut i.val = Side.crossing ↔
      (ρ i).1.1.val < externalPosition e ∧ externalPosition e < (ρ i).head.1.val) :
    crossingPhotons e = (wordOrders u).1 := by
  let test (t : Fin e.N) := decide (t.val < externalPosition e) && crossesExternal e t
  let T := (Finset.univ : Finset (Fin e.N)).filter fun t => test t = true
  let S := u.photons.filter fun i => sidesAt u.w u.cut i = Side.crossing
  have hT : crossingPhotons e = T.card := by
    have hF : (List.finRange e.N).toFinset = Finset.univ := by ext; simp
    change ((List.finRange e.N).filter test).length = _
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter test),
      List.toFinset_filter, hF]
  have hmem {i : Photon} (hi : i ∈ S) : i ∈ u.photons := (Finset.mem_filter.mp hi).1
  change crossingPhotons e = S.card
  rw [hT]
  symm
  apply Finset.card_bij (fun i hi => (ρ ⟨i, hmem hi⟩).1.1)
  · intro i hi
    have hc := (hρ ⟨i, hmem hi⟩).mp (Finset.mem_filter.mp hi).2
    simp [T, test, across_line he, hc.1, hc.2]
  · intro a ha b hb hab
    have hg : ρ ⟨a, hmem ha⟩ = ρ ⟨b, hmem hb⟩ :=
      Subtype.ext (slot_injective he hab)
    exact congrArg Subtype.val (ρ.injective hg)
  · intro t ht
    have hc : t.val < externalPosition e ∧ crossesExternal e t = true := by simpa [T, test] using ht
    obtain ⟨g, hgt, hg⟩ := line_of_crossing he t hc.1 hc.2
    let i := ρ.symm g
    have hi : ρ i = g := ρ.apply_symm_apply g
    have hz : i.val ∈ S := Finset.mem_filter.mpr ⟨i.property, (hρ i).mpr (by
      rw [hi, hgt]
      exact ⟨hc.1, hg⟩)⟩
    exact ⟨i.val, hz, (congrArg (fun g : PhotonLine e.C => g.1.1) hi).trans hgt⟩

/-- The crossing colour is nonempty at an interior cut of a proper word. -/
private theorem facing_pos {u : PlacedWord} (hf : u.IsFor .pauli) : 0 < (wordOrders u).1 := by
  obtain ⟨hp, hp', _, _⟩ := vertex_cut hf
  obtain ⟨i, hi, h⟩ := hf.1.2.2.2 u.cut hp hp'
  change 0 < (u.photons.filter fun j => sidesAt u.w u.cut j = Side.crossing).card
  apply Finset.card_pos.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, (tint_z_iff _ _ _).2 h⟩⟩

/-- The orders on the two sides of the external vertex can be read from the code of a graph; from
the statements it depends on. -/
theorem entryOrders_of_code_of : CatalogueShape → CatalogueWiring → EntryOrdersOfCode := by
  intro hV hW n hn hn' u r hm e he hcode
  have ho := (hV n hn hn' e he).2.2.2.1
  obtain ⟨hf, hw⟩ := hW n hn hn' u r hm
  have hw := hw e he hcode
  have hr := dec_length hm.2.2.2
  obtain ⟨v, hv, hp⟩ := probe_index he ho hw hf hr
  obtain ⟨hprobe, hlater, hearlier⟩ := catalogue_costs ho hw hf hr v hv hp
  obtain ⟨ρ, hρ⟩ := wiring_crosses he ho hw hf hr v hv hp
  have hcross := crossings_eq_facing he ρ hρ
  obtain ⟨hl, hr'⟩ := side_lengths hf
  rw [incoming_cost hf hr, hl] at hlater
  rw [outgoing_cost hf hr, hr'] at hearlier
  refine ⟨hprobe, ?_⟩
  change 0 < (wordOrders u).1 + 0 ∧ crossingPhotons e = (wordOrders u).1 + 0 ∧
    orderAfter e = 2*((wordOrders u).2.1+incomingContacts u r) + ((wordOrders u).1+0) ∧
    orderBefore e = 2*((wordOrders u).2.2+outgoingContacts u r) + ((wordOrders u).1+0)
  simp only [Nat.add_zero]
  exact ⟨facing_pos hf, hcross, by omega, by omega⟩

section CatalogueRows

open QED.ChainProof.SetCLink

/-- On the standard electron line the inverse steps visit the vertices in decreasing order. -/
theorem standard_walk (e : CatalogueEntry 1)
    (hk : ∀ i, e.kinds i ≠ .photonCt) (hs : OpenCatalogue.Std e.C)
    (j : ℕ) (hj : j < e.N) :
    (e.C.1.1.symm^[j+1]) (.inl 0) = toFN e.kinds (e.N - (j+1)) := by
  induction j with
  | zero =>
    rw [Function.iterate_one]
    apply e.C.1.1.injective
    rw [Equiv.apply_symm_apply, OpenCatalogue.node hk (by omega), hs, OpenCatalogue.next]
    simp [toFN, show e.N - (0+1) + 1 = e.N by omega]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    apply e.C.1.1.injective
    rw [Equiv.apply_symm_apply, hs]
    have hindex : e.N - (j+1+1) < e.N := by omega
    conv_rhs => rw [OpenCatalogue.node hk hindex, OpenCatalogue.next]
    congr 1
    change e.N - (j+1) = e.N - (j+1+1) + 1
    omega

/-- On the standard electron line `lineOrder` lists all vertices in decreasing order. -/
theorem order_of_standard (e : CatalogueEntry 1)
    (hk : ∀ i, e.kinds i ≠ .photonCt) (hs : OpenCatalogue.Std e.C) :
    e.lineOrder = (List.finRange e.N).reverse := by
  have hr : List.range e.N = (List.finRange e.N).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [CatalogueEntry.lineOrder, hr, List.filterMap_map, List.finRange_reverse,
      ← List.filterMap_eq_map']
  apply List.filterMap_congr
  intro i _
  rw [Function.comp_apply, standard_walk e hk hs i.val i.isLt,
    OpenCatalogue.node hk (by have := i.isLt; omega)]
  rfl

/-- Every entry in the catalogue uses the standard fermion permutation. -/
private theorem catalogue_order {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n) :
    e.lineOrder = (List.finRange e.N).reverse := by
  unfold vertexCatalogue at he
  obtain ⟨N, _, he⟩ := List.mem_flatMap.mp he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  unfold OpenCatalogue.entries at hr
  obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp hr
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hw
  cases N with
  | zero => simp [CatalogueEntry.lineOrder]
  | succ N =>
    apply order_of_standard _ (OpenCatalogue.kind_ne w)
    exact (OpenCatalogue.std_of_mem (OpenCatalogue.kind_ne w) (Nat.succ_pos _) hC).1

end CatalogueRows

/-- A sample with the one-site tree code has no crossing. -/
private theorem tree_crossings {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n)
    (hc : e.code = treeCode true n) : crossingPhotons e = 0 := by
  have hN : e.N = 1 := by
    simpa [CatalogueEntry.code, catalogue_order he, treeCode] using congrArg List.length hc
  have hval (i : Fin e.N) : i.val = 0 := by have := i.isLt; omega
  have hn (i : Fin e.N) : crossesExternal e i = false := by
    unfold crossesExternal
    split
    next h =>
      cases e.C.1.2 (.inr ⟨i, ⟨0, h⟩⟩) with
      | inl _ => rfl
      | inr b => simp [hval b.1]
    next => rfl
  simp [crossingPhotons, hn]

/-- The key index is its order, so a row in the book satisfies the member predicate. -/
private theorem row_member {n i : ℕ} {u : PlacedWord} {r : Contacts} (hi : i < n)
    (hu : u ∈ representatives true (i+1)) (hr : r ∈ contactsOfOrder u.sites.length (n-(i+1))) :
    IsEntry .pauli n u r := by
  have ho := (Finset.mem_filter.mp hu).2.1
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rwa [ho]
  · rwa [ho]

/-- A book code comes from the tree or from a member row. -/
private theorem book_cases {n : ℕ} {c : List (ℕ × ℕ)} (hc : c ∈ codeList true n) :
    c = treeCode true n ∨ ∃ u r, IsEntry .pauli n u r ∧ c = wordCode u r := by
  rcases List.mem_cons.mp hc with ht | hc
  · exact Or.inl ht
  · obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨u, hu, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨r, hr, hc⟩ := List.mem_map.mp hc
    exact Or.inr ⟨u, r, row_member (List.mem_range.mp hi) (Finset.mem_toList.mp hu) hr, hc.symm⟩

/-- A row at a listed key contributes its code to the book. -/
private theorem row_in_book {n i : ℕ} {u : PlacedWord} {r : Contacts} (hi : i < n)
    (hu : u ∈ representatives true (i+1)) (hr : r ∈ contactsOfOrder u.sites.length (n-(i+1))) :
    wordCode u r ∈ codeList true n := by
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
    List.mem_flatMap.mpr ⟨u, Finset.mem_toList.mpr hu, List.mem_map.mpr ⟨r, hr, rfl⟩⟩⟩)

/-- A matching row determines the probe test and the directed profile. -/
private theorem matching_profile (hg : EntryOrdersOfCode) {n : ℕ} (hn : 1 ≤ n) (h4 : n ≤ 4)
    {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n) {u : PlacedWord} {r : Contacts} (hm :
        IsEntry .pauli n u r)
    (hc : e.code = wordCode u r) :
    (externalOrder e = 1 ↔ isCore u r = true) ∧
      0 < crossingPhotons e ∧ entryOrders e = contactOrders u r := by
  obtain ⟨hp, hz, hc', hl, hr⟩ := hg n hn h4 u r hm e he hc
  have hL : (orderAfter e - crossingPhotons e)/2 = (contactOrders u r).2.1 := by omega
  have hR : (orderBefore e - crossingPhotons e)/2 = (contactOrders u r).2.2 := by omega
  refine ⟨?_, by omega, Prod.ext hc' (Prod.ext hL hR)⟩
  simp only [isCore, beq_iff_eq, hp]
  omega

/-- The graph has the side orders `p`. -/
private def selects (p : SideOrders) (e : CatalogueEntry 1) : Prop :=
  externalOrder e = 1 ∧ 0 < crossingPhotons e ∧ entryOrders e = p

/-- The code is that of a graph with the side orders `p`. -/
private noncomputable def keepCode (p : SideOrders) (c : List (ℕ × ℕ)) : Bool :=
  decide (∃ e ∈ vertexCatalogue (SideOrders.total p), e.code = c ∧ selects p e)

/-- The two catalogue filters are one directed-profile test. -/
private theorem atProfile_filter (p : SideOrders) :
    entriesWith p = (vertexCatalogue (SideOrders.total p)).filter (fun e => decide (selects p e))
        := by
  rw [entriesWith, coreEntries, List.filter_filter]
  congr 1
  funext e
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨hprofile, hordinary⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hprobe, hcross⟩ := Bool.and_eq_true_iff.mp hordinary
    exact decide_eq_true (show selects p e from
      ⟨eq_of_beq hprobe, of_decide_eq_true hcross, eq_of_beq hprofile⟩)
  · intro h
    obtain ⟨hprobe, hcross, hprofile⟩ : selects p e := of_decide_eq_true h
    exact Bool.and_eq_true_iff.mpr
      ⟨beq_of_eq hprofile, Bool.and_eq_true_iff.mpr ⟨beq_of_eq hprobe, decide_eq_true hcross⟩⟩

/-- Equal codes agree on selection because they read the same member row. -/
private theorem selects_of_equal_code (hR : VertexCodes) (hG : EntryOrdersOfCode) {p : SideOrders}
    (hn : 1 ≤ SideOrders.total p) (h4 : SideOrders.total p ≤ 4) {e e' : CatalogueEntry 1}
    (he : e ∈ vertexCatalogue (SideOrders.total p)) (he' :
        e' ∈ vertexCatalogue (SideOrders.total p)) (hc : e.code = e'.code)
    (hs : selects p e') : selects p e := by
  have hb := (hR (SideOrders.total p) hn h4).mem_iff.mp (List.mem_map_of_mem (f :=
      CatalogueEntry.code) he)
  rcases book_cases hb with ht | ⟨u, r, hm, hu⟩
  · exact (Nat.ne_of_gt hs.2.1 (tree_crossings he' (hc.symm.trans ht))).elim
  · have h := matching_profile hG hn h4 he hm hu
    have h' := matching_profile hG hn h4 he' hm (hc.symm.trans hu)
    exact ⟨h.1.mpr (h'.1.mp hs.1), h.2.1, h.2.2.trans (h'.2.2.symm.trans hs.2.2)⟩

/-- Filtering the catalogue by the profile is the same as filtering its codes. -/
private theorem catalogue_filter_codes (hR : VertexCodes) (hG : EntryOrdersOfCode) {p : SideOrders}
    (hn : 1 ≤ SideOrders.total p) (h4 : SideOrders.total p ≤ 4) :
    ((entriesWith p).map CatalogueEntry.code) = ((vertexCatalogue (SideOrders.total p)).map
        CatalogueEntry.code).filter (keepCode p) := by
  rw [atProfile_filter, List.filter_map]
  apply congrArg (List.map CatalogueEntry.code)
  apply List.filter_congr
  intro e he
  rw [Bool.eq_iff_iff]
  simp only [keepCode, Function.comp_apply, decide_eq_true_eq]
  constructor
  · exact fun hs => ⟨e, he, rfl, hs⟩
  · rintro ⟨e', he', hc, hs⟩
    exact selects_of_equal_code hR hG hn h4 he he' hc.symm hs

/-- In each member row the code filter is exactly the test used in `byDir`. -/
private theorem keep_row (hR : VertexCodes) (hG : EntryOrdersOfCode) {p : SideOrders} (hn :
    1 ≤ SideOrders.total p)
    (h4 : SideOrders.total p ≤ 4) {i : ℕ} (hi : i < SideOrders.total p) {u : PlacedWord}
    (hu : u ∈ representatives true (i+1)) {r : Contacts} (hr :
        r ∈ contactsOfOrder u.sites.length (SideOrders.total p-(i+1))) :
    keepCode p (wordCode u r) = (isCore u r && contactOrders u r == p) := by
  have hm := row_member hi hu hr
  rw [Bool.eq_iff_iff]
  simp only [keepCode, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hc, hs⟩
    have h := matching_profile hG hn h4 he hm hc
    exact ⟨h.1.mp hs.1, h.2.2.symm.trans hs.2.2⟩
  · rintro ⟨hp, heq⟩
    have hz := (hR (SideOrders.total p) hn h4).mem_iff.mpr (row_in_book hi hu hr)
    obtain ⟨e, he, hc⟩ := List.mem_map.mp hz
    have h := matching_profile hG hn h4 he hm hc
    exact ⟨e, he, hc, h.1.mpr hp, h.2.1, h.2.2.trans heq⟩

/-- Filtering the book drops the tree and restricts each decoration list by direction. -/
private theorem filter_book (hR : VertexCodes) (hG : EntryOrdersOfCode) {p : SideOrders}
    (hn : 1 ≤ SideOrders.total p) (h4 : SideOrders.total p ≤ 4) :
    (codeList true (SideOrders.total p)).filter (keepCode p) =
      (List.range (SideOrders.total p)).flatMap (fun i =>
        (representatives true (i+1)).toList.flatMap fun u => (contactsWith p u).map (wordCode u))
            := by
  have ht : ¬ keepCode p (treeCode true (SideOrders.total p)) := by
    simp only [keepCode, decide_eq_true_eq]
    rintro ⟨e, he, hc, hs⟩
    exact Nat.ne_of_gt hs.2.1 (tree_crossings he hc)
  rw [codeList, List.filter_cons_of_neg ht, List.filter_flatMap]
  apply List.flatMap_congr
  intro i hi
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro u hu
  have ho := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2.1
  rw [List.filter_map, contactsWith, ho]
  apply congrArg (List.map (wordCode u))
  apply List.filter_congr
  intro r hr
  exact keep_row hR hG hn h4 (List.mem_range.mp hi) (Finset.mem_toList.mp hu) hr

/-- The codes of the graphs with given side orders are those of the words with counterterms with
these side orders; from the statements it depends on. -/
theorem codes_entriesWith_of : VertexCodes → EntryOrdersOfCode → CodesEntriesWith := by
  intro hR hG p hp h4
  have hn : 1 ≤ SideOrders.total p := by unfold SideOrders.total; omega
  rw [catalogue_filter_codes hR hG hn h4, ← filter_book hR hG hn h4]
  exact (hR _ hn h4).filter (keepCode p)

/-- The probe and both strict sides account for the full catalogue cost. -/
private theorem total_cost {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n) :
    orderBefore e + orderAfter e + externalOrder e = 2*n+1 := by
  rw [orderBefore, orderAfter, externalOrder, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← (sample_costs he).1]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i.val (externalPosition e) with h | h | h
  · simp [h, not_lt_of_ge h.le, h.ne]
  · simp [h]
  · simp [h, not_lt_of_ge h.le, h.ne']

/-- A catalogue sample with a crossing has the directed costs of a member row. -/
private theorem ordinary_costs (hR : VertexCodes) (hG : EntryOrdersOfCode) {n : ℕ}
    (hn : 1 ≤ n) (h4 : n ≤ 4) {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n) (hc :
        0 < crossingPhotons e) :
    orderAfter e = 2*(entryOrders e).2.1 + (entryOrders e).1 ∧
      orderBefore e = 2*(entryOrders e).2.2 + (entryOrders e).1 := by
  have hb := (hR n hn h4).mem_iff.mp (List.mem_map_of_mem (f := CatalogueEntry.code) he)
  rcases book_cases hb with ht | ⟨u, r, hm, hu⟩
  · exact (Nat.ne_of_gt hc (tree_crossings he ht)).elim
  · have h := (matching_profile hG hn h4 he hm hu).2.2
    rw [h]
    obtain ⟨_, _, _, hl, hr⟩ := hG n hn h4 u r hm e he hu
    exact ⟨hl, hr⟩

/-- The side orders of a graph add up to its order; from the statements it depends on. -/
theorem total_entryOrders_of : VertexCodes → EntryOrdersOfCode → TotalEntryOrders := by
  intro hR hG n hn h4 e he
  obtain ⟨heV, ht⟩ := List.mem_filter.mp he
  obtain ⟨hprobe, hcross⟩ : externalOrder e = 1 ∧ 0 < crossingPhotons e := by simpa using ht
  obtain ⟨hl, hr⟩ := ordinary_costs hR hG hn h4 heV hcross
  have hs := total_cost heV
  unfold SideOrders.total
  omega

/-- The signature lists the smaller side first and has total order four. -/
private theorem signature_bounds (s : SetIndex) :
    0 < (setType s).1 ∧ (setType s).2.1 ≤ (setType s).2.2 ∧
      SideOrders.total (setType s) = 4 := by
  fin_cases s <;> decide

/-- Sorting the side costs forgets only the orientation of the profile. -/
private theorem side_matches (hR : VertexCodes) (hG : EntryOrdersOfCode)
    {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue 4) (hc : 0 < crossingPhotons e)
    {z l r : ℕ} (hlr : l ≤ r) :
    sideData e = (z, 2*l+z, 2*r+z) ↔ entryOrders e = (z,l,r) ∨ entryOrders e = (z,r,l) := by
  obtain ⟨hl, hr⟩ := ordinary_costs hR hG (by decide) (by decide) he hc
  have hz : (entryOrders e).1 = crossingPhotons e := rfl
  rw [sideData, hl, hr, ← hz]
  generalize entryOrders e = p
  rcases p with ⟨a,b,c⟩
  simp only [Prod.mk.injEq]
  rcases le_total b c with h | h
  · have hh : 2*b+a ≤ 2*c+a := by omega
    rw [min_eq_right hh, max_eq_left hh]
    omega
  · have hh : 2*c+a ≤ 2*b+a := by omega
    rw [min_eq_left hh, max_eq_right hh]
    omega

/-- The symmetric graph test is the union of the two directed tests. -/
private theorem direct_test (hR : VertexCodes) (hG : EntryOrdersOfCode)
    {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue 4) {z l r : ℕ} (hz : 0 < z) (hlr : l ≤ r) :
    (externalOrder e == 1 && sideData e == (z, 2*l+z, 2*r+z)) =
      (decide (selects (z,l,r) e) || decide (selects (z,r,l) e)) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases hp : externalOrder e = 1
  · by_cases hc : 0 < crossingPhotons e
    · rw [side_matches hR hG he hc hlr]
      simp [selects, hp, hc]
    · have hside : sideData e ≠ (z, 2*l+z, 2*r+z) := by
        intro h
        have hEq : crossingPhotons e = z := congrArg Prod.fst h
        omega
      simp [selects, hp, hc, hside]
  · simp [selects, hp]

/-- Filtering by two disjoint predicates permutes to the two lists of hits. -/
private theorem partition_filters {α : Type} (xs : List α) (p q : α → Bool)
    (hd : ∀ a, (p a && q a) = false) :
    (xs.filter fun a => p a || q a).Perm (xs.filter p ++ xs.filter q) := by
  have h := (List.filter_append_perm p (xs.filter fun a => p a || q a)).symm
  simp only [List.filter_filter] at h
  have hp : (fun a => p a && (p a || q a)) = p := by
    funext a
    cases p a <;> cases q a <;> rfl
  have hq : (fun a => !p a && (p a || q a)) = q := by
    funext a
    have ha := hd a
    cases hp : p a <;> cases hq : q a <;> simp_all
  rwa [hp, hq] at h

/-- Distinct directed profiles cannot select the same sample. -/
private theorem selects_disjoint {p q : SideOrders} (hne : p ≠ q) (e : CatalogueEntry 1) :
    (decide (selects p e) && decide (selects q e)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp h
  have hp : selects p e := of_decide_eq_true hp
  have hq : selects q e := of_decide_eq_true hq
  exact hne (hp.2.2.symm.trans hq.2.2)

/-- The graphs of the set `s` are those with the side orders of `s`, in both directions; from the
statements it depends on. -/
theorem setEntries_perm_of : VertexCodes → EntryOrdersOfCode → ∀ s, SetEntriesPerm s := by
  intro hR hG s
  rcases hsig : setType s with ⟨z,l,r⟩
  have hsb := signature_bounds s
  rw [hsig] at hsb
  obtain ⟨hz, hlr, hdeg⟩ := hsb
  let p : SideOrders := (z,l,r)
  let q : SideOrders := (z,r,l)
  have hp4 : SideOrders.total p = 4 := hdeg
  have hq4 : SideOrders.total q = 4 := by
    change z + r + l = 4
    change z + l + r = 4 at hdeg
    omega
  have hd : setEntries s = (vertexCatalogue 4).filter (fun e => decide (selects p e) || decide
      (selects q e)) := by
    unfold setEntries
    apply List.filter_congr
    intro e he
    simp only [setSideData, hsig]
    exact direct_test hR hG he hz hlr
  have hp : entriesWith p = (vertexCatalogue 4).filter (fun e => decide (selects p e)) := by
    rw [atProfile_filter, hp4]
  have hq : entriesWith q = (vertexCatalogue 4).filter (fun e => decide (selects q e)) := by
    rw [atProfile_filter, hq4]
  have hdirs : setOrders s = {p,q} := by simp only [setOrders, hsig, p, q]
  unfold SetEntriesPerm
  by_cases h : p = q
  · simp [hd, hdirs, ← h, hp]
  · have hlist : ([p,q] : List SideOrders).Nodup := by simp [h]
    have hperm := (List.toFinset_toList hlist).flatMap_right entriesWith
    have hset : ([p,q] : List SideOrders).toFinset = setOrders s := by simp [hdirs]
    rw [hset] at hperm
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hperm
    rw [hd]
    apply List.Perm.trans _ hperm.symm
    rw [hp, hq]
    exact partition_filters _ _ _ (selects_disjoint h)

end

end QED.FourLoop.GroupV.Link
