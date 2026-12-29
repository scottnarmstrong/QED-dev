/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.List.NodupEquivFin
public import QED.FourLoop.GroupV.Link.EntryMatch
public import QED.FourLoop.GroupV.Link.CodeOrders
public import QED.FourLoop.GroupV.Link.FirstOrders

/-!
# The graphs of the catalogues and their photon lines
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.OrderNine.Campaign.Source
open QED.ChainProof.SetCLink
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-! ## Catalogue properties -/

/-- Every fermion field is in the external cycle of a retained self-energy row. -/
private theorem self_sameCycle {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 0 κ} (ho : IsOpenSelfEnergy C) :
    ∀ y, C.1.1.SameCycle (.inl 0) y := by
  rintro (i | t)
  · rw [Subsingleton.elim i 0]
  · obtain ⟨s, hs, hc⟩ := ho t.1
    rwa [show s = t from Subtype.ext hs] at hc

/-- A single nontrivial fermion cycle has positive fermion sign. -/
private theorem fermionSign_of_cycle {v N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 v κ} (hpi : IsOnePI C)
    (hc : ∀ y, C.1.1.SameCycle (.inl 0) y) : fermionSign C = 1 := by
  have hx : C.1.1 (.inl 0) ≠ .inl 0 := hpi.1.1 _ _
  have hcyc : C.1.1.IsCycle := ⟨.inl 0, hx, fun y _ => hc y⟩
  have hs : C.1.1.support = Finset.univ := Finset.eq_univ_of_forall fun y =>
    Equiv.Perm.mem_support.mpr (fun hy => hx ((hc y).apply_eq_self_iff.mpr hy))
  rw [fermionSign, hcyc.sign, hs, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, pow_add]
  simp [← mul_pow]

/-- Filtering a source table retains its degree and irreducibility certificates. -/
private theorem table_properties {k : ℕ} {T : Campaign.Source.Table 1 0 k} {e : CatalogueEntry 0}
    (he : e ∈ openRows T) :
    IsOnePI e.C ∧ IsOpenSelfEnergy e.C ∧ Graded.gradedOrder e.kinds e.g = k ∧
      fermionSign e.C = 1 := by
  obtain ⟨N, _, hN⟩ := List.mem_flatMap.mp he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hN
  have ho : IsOpenSelfEnergy r.rep := of_decide_eq_true (List.mem_filter.mp hr).2
  exact ⟨r.irreducible, ho, r.degree, fermionSign_of_cycle r.irreducible (self_sameCycle ho)⟩

/-- Each vertex sample inherits the certificates of its open catalogue entry. -/
private theorem vertex_properties {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n) :
    IsOnePI e.C ∧ ThreeLoop.IsOpenLineOnly e.C ∧
      Graded.gradedOrder e.kinds e.g = 2*n+1 ∧
      e.lineOrder = (List.finRange e.N).reverse ∧ fermionSign e.C = 1 := by
  obtain ⟨N, _, hN⟩ := List.mem_flatMap.mp he
  obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hN
  have hpos : 0 < 2*n+1 := by omega
  have props := OpenCatalogue.entry_props hpos R hR
  have hNpos := OpenCatalogue.pos_N props.2.2.1 hpos
  cases N with
  | zero => omega
  | succ N =>
    have hstd := OpenCatalogue.Routing.standard_of_entry hpos R hR
    exact ⟨hstd.one, hstd.open_only, props.2.2.1, order_of_standard _ hstd.hk hstd.std,
      OpenCatalogue.entry_sign hpos R hR⟩

/-- Each graph of the catalogues is irreducible, has one open line and no closed loop, has the
right order, and the sign of its photon and electron pairing is `1`. -/
theorem catalogue_facts : CatalogueFacts := by
  constructor
  · intro n hlo hhi e he
    by_cases h : n ≤ 2
    · exact selfEnergy_facts_two n hlo h e he
    · have hn : n = 3 := by omega
      subst n
      exact table_properties (T := Sigma.table) he
  · intro n _ _ e he
    exact vertex_properties he

/-! ## Vertex order and decorated words -/

/-- The external cycle enumerates every self-energy vertex in the inverse walk. -/
private theorem self_order {e : CatalogueEntry 0} (ho : IsOpenSelfEnergy e.C) :
    e.lineOrder.Perm (List.finRange e.N) := by
  let p : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex e.kinds) := e.C.1.1.symm
  let x : Fin 1 ⊕ Wick.FermionVertex e.kinds := .inl 0
  let U : Finset (Fin 1 ⊕ Wick.FermionVertex e.kinds) := Finset.univ
  have hcycle : p.IsCycleOn (U : Set _) := by
    have hU : (↑U : Set (Fin 1 ⊕ Wick.FermionVertex e.kinds)) = Set.univ := by simp [U]
    rw [hU]
    exact ⟨p.bijective.bijOn_univ, fun a _ b _ =>
      ((self_sameCycle ho a).symm.trans (self_sameCycle ho b)).inv⟩
  have hvertices : Fintype.card (Wick.FermionVertex e.kinds) = e.N := by
    have hb : Function.Bijective (fun a : Wick.FermionVertex e.kinds => a.val) := by
      exact ⟨Subtype.val_injective, fun t => by
        obtain ⟨a, ha, _⟩ := ho t
        exact ⟨a, ha⟩⟩
    simpa only [Fintype.card_fin] using Fintype.card_of_bijective hb
  have hcard : U.card = e.N + 1 := by simp [U, hvertices, Nat.add_comm]
  have hmem (t : Fin e.N) : t ∈ e.lineOrder := by
    obtain ⟨a, ha, _⟩ := ho t
    obtain ⟨j, hj, hwalk⟩ := hcycle.exists_pow_eq (a := x) (b := .inr a)
      (by simp [U]) (by simp [U])
    have hjpos : 0 < j := by
      cases j with
      | zero => simp [x] at hwalk
      | succ j => exact Nat.succ_pos j
    rw [hcard] at hj
    apply List.mem_filterMap.mpr
    refine ⟨j-1, List.mem_range.mpr (by omega), ?_⟩
    change Sum.elim (fun _ => none) (fun t => some t.val) ((p^[j-1+1]) x) = some t
    rw [show j-1+1 = j by omega, p.iterate_eq_pow, hwalk]
    exact congrArg some ha
  have hi : (List.finRange e.N).Subperm e.lineOrder :=
    (List.nodup_finRange _).subperm (fun t _ => hmem t)
  have hlength : e.lineOrder.length ≤ e.N := by
    simpa only [CatalogueEntry.lineOrder, List.length_range] using
      List.length_filterMap_le _ (List.range e.N)
  exact (hi.perm_of_length_le (by simpa using hlength)).symm

/-- Key membership gives a proper word and the prescribed kind of mark. -/
private theorem fits_of_member {q : Projection} {n : ℕ} {u : PlacedWord} {r : Contacts}
    (hm : IsEntry q n u r) : u.IsFor q := by
  have hk := hm.2.2.1
  rw [representatives, Finset.mem_filter, placedWords, Finset.mem_biUnion] at hk
  obtain ⟨w, hw, hu⟩ := hk.1
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hu
  have hw' := (Finset.mem_filter.mp hw).2
  rw [← he]
  refine ⟨?_, ?_⟩
  · change IsIrreducibleWord (List.ofFn w).toFinset (List.ofFn w)
    rwa [hw'.2.1]
  · change IsPosition (List.ofFn w) p ∧ p.isSome = isVertex q
    cases hv : isVertex q with
    | false =>
      have hp' : p = none := by simpa [places, hv] using hp
      subst p
      exact ⟨trivial, rfl⟩
    | true =>
      have hp' : p ∈ (Finset.Ico 1 (List.ofFn w).length).image some := by
        simpa [places, hv] using hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp'
      exact ⟨Finset.mem_Ico.mp hj, rfl⟩

/-- Decorations give one tile per marked word site. -/
private theorem decs_length {m d : ℕ} {r : Contacts} (hr : r ∈ contactsOfOrder m d) :
    r.length = m := by
  induction m using Nat.twoStepInduction generalizing d r with
  | zero =>
    by_cases hd : d = 0 <;> simp_all [contactsOfOrder]
  | one =>
    simpa [contactsOfOrder] using congrArg List.length (List.mem_singleton.mp hr)
  | more m _ ih =>
    rw [contactsOfOrder, List.mem_flatMap] at hr
    obtain ⟨t, _, ht⟩ := hr
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    simp [ih hr]

/-- A vertex with the counterterms on the line after it, as a list of vertices of the graph. -/
private def expandBlock_aux (t : Option Photon × SiteContacts) : List (ℕ × Option Photon) :=
  (2*t.2.1 + 1, t.1) :: t.2.2.map (fun k => (2*k, none))

/-- Expanding an electron contact contributes no occurrence of a photon letter. -/
private theorem count_expandBlocks (a : List (Option Photon)) (r : Contacts)
    (hr : r.length = a.length) (l : Photon) :
    (((a.zip r).flatMap expandBlock_aux).map Prod.snd).count (some l) = a.count (some l) := by
  induction a generalizing r with
  | nil => simp
  | cons x xs ih =>
    cases r with
    | nil => simp at hr
    | cons t ts =>
      simp only [List.length_cons, Nat.succ_inj] at hr
      have hzero : ((t.2.map fun k => (2*k, (none : Option Photon))).map Prod.snd).count (some l) =
          0 := by
        apply List.count_eq_zero_of_not_mem
        simp [List.map_map, Function.comp_def]
      simp only [List.zip_cons_cons, List.flatMap_cons, expandBlock_aux, List.cons_append,
        List.map_cons, List.map_append, List.count_cons, List.count_append, hzero, zero_add]
      rw [ih ts hr]

/-- The vertex `i` of the graph that belongs to a word with counterterms. -/
private def readNode_aux (u : PlacedWord) (r : Contacts) (i : ℕ) : ℕ × Option Photon :=
  (nodes u r)[i]?.getD (0, none)

/-- The other end of the photon at the vertex `i`. -/
private def nodePartner_aux (u : PlacedWord) (r : Contacts) (i : ℕ) : ℕ :=
  match (readNode_aux u r i).2 with
  | none => 0
  | some l =>
      match (List.range (nodes u r).length).find?
        (fun j => j != i && (readNode_aux u r j).2 == some l) with
      | none => 0
      | some j => j+1

/-- Each tag has two positions in the decorated word. -/
private theorem label_positions_aux {N : ℕ} (u : PlacedWord) (r : Contacts)
    (hp : IsIrreducibleWord u.photons u.w) (hr : r.length = u.sites.length)
    (hl : (nodes u r).length = N) (l : ↥u.photons) :
    ∃ a b : Fin N, a ≠ b ∧ ∀ i : Fin N,
      (readNode_aux u r i).2 = some l.val ↔ i = a ∨ i = b := by
  let v := (nodes u r).map Prod.snd
  have hv : v.length = N := by simpa [v] using hl
  have hc : v.count (some l.val) = 2 := by
    change (((u.sites.zip r).flatMap expandBlock_aux).map Prod.snd).count (some l.val) = 2
    rw [count_expandBlocks _ _ hr, count_pts]
    exact hp.2.2.1 _ l.2
  have hset :
      (Finset.univ.filter fun i : Fin v.length => v[i] = some l.val).card = 2 := by
    simpa using (count_take_positions v (some l.val) v.length).symm.trans (by simpa using hc)
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hset
  refine ⟨a.cast hv, b.cast hv, fun e => hab (Fin.ext (congrArg (Fin.val : Fin N → ℕ) e)), ?_⟩
  intro i
  have hi : i.val < (nodes u r).length := hl ▸ i.isLt
  have he : i.cast hv.symm ∈ (Finset.univ.filter fun j : Fin v.length => v[j] = some l.val) ↔
      i.cast hv.symm ∈ ({a,b} : Finset (Fin v.length)) := by rw [hpair]
  simpa [Finset.mem_filter, v, readNode_aux, List.getElem?_eq_getElem hi, Fin.ext_iff] using he

/-- Every photon letter in the decorated word belongs to the key. -/
private theorem node_label_mem_aux (u : PlacedWord) (r : Contacts) (hr : r.length = u.sites.length)
    {i : ℕ} {l : Photon} (h : (readNode_aux u r i).2 = some l) : l ∈ u.photons := by
  have hi : i < (nodes u r).length := by
    by_contra! hi
    simp [readNode_aux, List.getElem?_eq_none_iff.mpr hi] at h
  have hmem : some l ∈ (nodes u r).map Prod.snd := by
    rw [readNode_aux, List.getElem?_eq_getElem hi, Option.getD_some] at h
    exact List.mem_map.mpr ⟨_, List.getElem_mem hi, h⟩
  have hp := List.count_pos_iff.mpr hmem
  change 0 < (((u.sites.zip r).flatMap expandBlock_aux).map Prod.snd).count (some l) at hp
  rw [count_expandBlocks _ _ hr, count_pts, List.count_pos_iff] at hp
  exact List.mem_toFinset.mpr hp

/-- Each occurrence of a tag records the other occurrence as its partner. -/
private theorem nodePartner_of_pair {N : ℕ} (u : PlacedWord) (r : Contacts)
    (hl : (nodes u r).length = N) (l : Photon) (a b : Fin N) (hab : a ≠ b)
    (he : ∀ i : Fin N, (readNode_aux u r i).2 = some l ↔ i = a ∨ i = b) :
    nodePartner_aux u r a = b.val+1 := by
  have ha := (he a).mpr (.inl rfl)
  have hb := (he b).mpr (.inr rfl)
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  unfold nodePartner_aux
  rw [ha]
  have hfind : (List.range (nodes u r).length).find?
      (fun j => j != a.val && (readNode_aux u r j).2 == some l) = some b.val := by
    rw [List.find?_eq_some_iff_getElem]
    have hb' : b.val < (List.range (nodes u r).length).length := by simp [hl, b.isLt]
    refine ⟨by simp [hb, hne.symm], b.val, hb', by simp, ?_⟩
    intro j hj
    have hj' : j < N := by omega
    rw [List.getElem_range]
    by_cases ha : j = a.val
    · simp [ha]
    · have hn : (readNode_aux u r j).2 ≠ some l := by
        intro hjl
        rcases (he ⟨j,hj'⟩).mp hjl with e | e
        · exact ha (congrArg Fin.val e)
        · have hval : j = b.val := congrArg Fin.val e
          omega
      simp [hn]
  simp [hfind]

/-- A positive partner number implies a photon label at the source position. -/
private theorem nodePartner_label (u : PlacedWord) (r : Contacts) (i : ℕ)
    (h : nodePartner_aux u r i ≠ 0) : ∃ l, (readNode_aux u r i).2 = some l := by
  cases hi : (readNode_aux u r i).2 with
  | none => exact (h (by simp [nodePartner_aux, hi])).elim
  | some l => exact ⟨l, rfl⟩

/-- The matrix of the vertex `i`. -/
private def vertexAt {v : ℕ} (e : CatalogueEntry v) (ho : e.lineOrder.Perm (List.finRange e.N)) :
    Fin e.lineOrder.length ≃ Fin e.N :=
  List.Nodup.getEquivOfForallMemList e.lineOrder
    (ho.nodup_iff.mpr (List.nodup_finRange _)) (fun i => ho.mem_iff.mpr (by simp))

/-- Equal codes identify the cost and partner at each position. -/
private theorem code_at {v : ℕ} {e : CatalogueEntry v} {u : PlacedWord} {r : Contacts}
    (ho : e.lineOrder.Perm (List.finRange e.N)) (hc : e.code = wordCode u r)
    (hl : e.lineOrder.length = (nodes u r).length) (i : Fin e.lineOrder.length) :
    (OpenCatalogue.cost e.g (vertexAt e ho i), e.partner (vertexAt e ho i)) =
      ((readNode_aux u r i).1, nodePartner_aux u r i) := by
  have hleft : e.code[i.val]? =
      some (OpenCatalogue.cost e.g (vertexAt e ho i), e.partner (vertexAt e ho i)) := by
    simp only [CatalogueEntry.code, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        Option.map_some]
    rfl
  have hi : i.val < (nodes u r).length := by rw [← hl]; exact i.isLt
  have hright : (wordCode u r)[i.val]? = some ((readNode_aux u r i).1, nodePartner_aux u r i) := by
    unfold wordCode
    rw [List.getElem?_map, List.getElem?_range hi]
    rfl
  have he := congrArg (fun l : List (ℕ × ℕ) => l[i.val]?) hc
  rw [hleft, hright] at he
  exact Option.some.inj he

/-- The first components of the codes give the full list of vertex costs. -/
private theorem costs_of_code {v : ℕ} {e : CatalogueEntry v} {u : PlacedWord} {r : Contacts}
    (hc : e.code = wordCode u r) :
    e.lineOrder.map (OpenCatalogue.cost e.g) = (nodes u r).map Prod.fst := by
  have h := congrArg (List.map Prod.fst) hc
  have hkey : (wordCode u r).map Prod.fst = (nodes u r).map Prod.fst := by
    apply List.ext_getElem
    · simp [wordCode]
    · intro i _ hright
      have hi : i < (nodes u r).length := by simpa using hright
      simp [wordCode, List.getElem?_eq_getElem hi]
  simpa only [hkey, CatalogueEntry.code, List.map_map, Function.comp_def] using h

/-- Every photon slot on a fermion vertex has index zero. -/
private theorem slot_zero {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (hk : ∀ i, κ i ≠ .photonCt) (s : Wick.PhotonSlot κ) : s.2.val = 0 := by
  have h : (κ s.1).photonSlots ≤ 1 := by
    have hn := hk s.1
    cases he : κ s.1 <;> first | decide | exact (hn he).elim
  have hs := s.2.isLt
  omega

/-- A vertex determines its photon slot whenever it has one. -/
private theorem slot_injective {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (hk : ∀ i, κ i ≠ .photonCt) :
    Function.Injective (fun s : Wick.PhotonSlot κ => s.1) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  change a = b at h
  subst b
  have he : i = j := Fin.ext ((slot_zero hk ⟨a,i⟩).trans (slot_zero hk ⟨a,j⟩).symm)
  rw [he]

/-- A paired slot records the position of the other end plus one. -/
private theorem partner_of_pair {v : ℕ} (e : CatalogueEntry v) (hk : ∀ i, e.kinds i ≠ .photonCt)
    {s t : Wick.PhotonSlot e.kinds} (hpair : e.C.1.2 (.inr s) = .inr t) :
    e.partner s.1 = e.lineOrder.idxOf t.1 + 1 := by
  have hslot : 0 < (e.kinds s.1).photonSlots := Nat.zero_lt_of_lt s.2.isLt
  have hs : (⟨s.1,⟨0,hslot⟩⟩ : Wick.PhotonSlot e.kinds) = s := slot_injective hk rfl
  simp only [CatalogueEntry.partner, dite_eq_left hslot, hs, hpair, Sum.elim_inr]

/-- A nonzero partner in a sample code comes from an internal paired slot. -/
private theorem pair_of_partner {v : ℕ} (e : CatalogueEntry v) {i : Fin e.N} {b : ℕ}
    (hp : e.partner i = b+1) :
    ∃ s t : Wick.PhotonSlot e.kinds, s.1 = i ∧ e.C.1.2 (.inr s) = .inr t ∧
      e.lineOrder.idxOf t.1 = b := by
  by_cases hslot : 0 < (e.kinds i).photonSlots
  · let s : Wick.PhotonSlot e.kinds := ⟨i, ⟨0,hslot⟩⟩
    rw [CatalogueEntry.partner, dite_eq_left hslot] at hp
    change Sum.elim (fun _ => 0) (fun t => e.lineOrder.idxOf t.1 + 1)
      (e.C.1.2 (.inr s)) = b+1 at hp
    cases he : e.C.1.2 (.inr s) with
    | inl j => simp [he] at hp
    | inr t => exact ⟨s, t, rfl, he, by simpa [he] using hp⟩
  · simp [CatalogueEntry.partner, hslot] at hp

/-- The two positions of a tag are the ends of an internal photon line. -/
private theorem line_of_label {v : ℕ} {e : CatalogueEntry v} {u : PlacedWord} {r : Contacts}
    (ho : e.lineOrder.Perm (List.finRange e.N)) (hc : e.code = wordCode u r)
    (hl : e.lineOrder.length = (nodes u r).length) (hp : IsIrreducibleWord u.photons u.w)
    (hr : r.length = u.sites.length) (l : ↥u.photons) :
    ∃ g : PhotonLine e.C, ∀ i : Fin e.lineOrder.length,
      (readNode_aux u r i).2 = some l.val ↔
        i = (vertexAt e ho).symm g.1.1 ∨ i = (vertexAt e ho).symm g.head.1 := by
  let A := vertexAt e ho
  obtain ⟨a, b, hab, hpos⟩ := label_positions_aux u r hp hr hl.symm l
  have hm := congrArg Prod.snd (code_at ho hc hl a)
  change e.partner (A a) = nodePartner_aux u r a at hm
  rw [nodePartner_of_pair u r hl.symm l.val a b hab hpos] at hm
  obtain ⟨s, t, hs, hpair, ht⟩ := pair_of_partner e hm
  have hs' : A.symm s.1 = a := by rw [hs, Equiv.symm_apply_apply]
  have ht' : A.symm t.1 = b := Fin.ext ht
  have hne : s ≠ t := fun h => hab (hs'.symm.trans (h ▸ ht'))
  refine ⟨photonLineOfPair hpair hne, fun i => (hpos i).trans ?_⟩
  rcases photonLineOfPair_spec hpair hne with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂, hs', ht']
  · rw [h₁, h₂, hs', ht', or_comm]

/-- Matching partner positions identifies the tags bijectively with the internal lines. -/
private theorem match_photons {v : ℕ} {e : CatalogueEntry v} {u : PlacedWord} {r : Contacts}
    (ho : e.lineOrder.Perm (List.finRange e.N)) (hk : ∀ i, e.kinds i ≠ .photonCt)
    (hc : e.code = wordCode u r) (hl : e.lineOrder.length = (nodes u r).length)
    (hp : IsIrreducibleWord u.photons u.w) (hr : r.length = u.sites.length) :
    ∃ ρ : ↥u.photons ≃ PhotonLine e.C, ∀ (l : ↥u.photons) (i : Fin e.lineOrder.length),
      (readNode_aux u r i).2 = some l.val ↔
        i = (vertexAt e ho).symm (ρ l).1.1 ∨ i = (vertexAt e ho).symm (ρ l).head.1 := by
  choose line hline using (line_of_label ho hc hl hp hr)
  let A := vertexAt e ho
  have hinj : Function.Injective line := by
    intro a b he
    let i := A.symm (line a).1.1
    have ha := (hline a i).mpr (.inl rfl)
    have hb := (hline b i).mpr (.inl (by rw [← he]))
    exact Subtype.ext (Option.some.inj (ha.symm.trans hb))
  have hsurj : Function.Surjective line := by
    intro g
    let i := A.symm g.1.1
    have hm := congrArg Prod.snd (code_at ho hc hl i)
    change e.partner (A i) = nodePartner_aux u r i at hm
    rw [A.apply_symm_apply, partner_of_pair e hk g.apply_eq_inr_head] at hm
    obtain ⟨l, he⟩ := nodePartner_label u r i (by omega)
    let tag : ↥u.photons := ⟨l, node_label_mem_aux u r hr he⟩
    refine ⟨tag, PhotonLine.eq_of_mem ?_ (.inl rfl)⟩
    rcases (hline tag i).mp he with he | he
    · exact .inl (slot_injective hk (A.symm.injective he.symm))
    · exact .inr (slot_injective hk (A.symm.injective he.symm))
  exact ⟨Equiv.ofBijective line ⟨hinj, hsurj⟩, hline⟩

/-- A prefix contains one member of a pair precisely between the two positions. -/
private theorem filter_pair_card_one_aux {N : ℕ} (a b : Fin N) (hab : a ≠ b) (j : ℕ) :
    (({a,b} : Finset (Fin N)).filter (fun i => i.val < j+1)).card = 1 ↔
      min a.val b.val ≤ j ∧ j < max a.val b.val := by
  rw [Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : a.val < j+1
  · rw [ite_eq_left ha]
    by_cases hb : b.val < j+1
    · rw [ite_eq_left hb, Finset.card_pair hab]
      omega
    · rw [ite_eq_right hb, Finset.insert_empty, Finset.card_singleton]
      omega
  · rw [ite_eq_right ha]
    by_cases hb : b.val < j+1
    · rw [ite_eq_left hb, Finset.card_singleton]
      omega
    · rw [ite_eq_right hb, Finset.card_empty]
      omega

/-- The two positions of a photon determine exactly which prefixes cross its line. -/
private theorem prefix_count_of_ends {N : ℕ} (u : PlacedWord) (r : Contacts)
    (hl : (nodes u r).length = N) (l : Photon) (a b : Fin N) (hab : a ≠ b)
    (he : ∀ i : Fin N, (readNode_aux u r i).2 = some l ↔ i = a ∨ i = b) (j : ℕ) :
    (((nodes u r).take (j+1)).map Prod.snd).count (some l) = 1 ↔
      min a.val b.val ≤ j ∧ j < max a.val b.val := by
  let v := (nodes u r).map Prod.snd
  have hv : v.length = N := by simpa [v] using hl
  have hpos (i : Fin v.length) :
      v[i] = some l ↔ i = a.cast hv.symm ∨ i = b.cast hv.symm := by
    have hi : i.val < (nodes u r).length := by simpa [v] using i.isLt
    have h := he (i.cast hv)
    simpa [v, readNode_aux, List.getElem?_eq_getElem hi, Fin.ext_iff] using h
  rw [List.map_take]
  change (v.take (j+1)).count (some l) = 1 ↔ _
  rw [count_take_positions]
  simp_rw [hpos]
  have hf : (Finset.univ.filter fun i : Fin v.length =>
      i.val < j+1 ∧ (i = a.cast hv.symm ∨ i = b.cast hv.symm)) =
      ({a.cast hv.symm,b.cast hv.symm} : Finset (Fin v.length)).filter (fun i => i.val < j+1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
    exact and_comm
  rw [hf]
  exact filter_pair_card_one_aux (a.cast hv.symm) (b.cast hv.symm)
    (fun h => hab (Fin.ext (congrArg (Fin.val : Fin v.length → ℕ) h))) j

/-- Equal codes give the vertex order, costs, photon ends, and prefix counts. -/
private theorem wired_of_code {v : ℕ} {e : CatalogueEntry v} {u : PlacedWord} {r : Contacts}
    (ho : e.lineOrder.Perm (List.finRange e.N)) (hk : ∀ i, e.kinds i ≠ .photonCt)
    (hp : IsIrreducibleWord u.photons u.w) (hr : r.length = u.sites.length) (hc : e.code =
        wordCode u r) :
    HasWiring e u r := by
  have hl : e.lineOrder.length = (nodes u r).length := by
    simpa [CatalogueEntry.code, wordCode] using congrArg List.length hc
  have hn : e.lineOrder.length = e.N := by simpa using ho.length_eq
  obtain ⟨ρ, hρ⟩ := match_photons ho hk hc hl hp hr
  refine ⟨ho, hn.symm.trans hl, costs_of_code hc, ρ, ?_⟩
  intro l
  let a := (vertexAt e ho).symm (ρ l).1.1
  let b := (vertexAt e ho).symm (ρ l).head.1
  change (∀ j < e.N, (readNode_aux u r j).2 = some l.val ↔ j = a.val ∨ j = b.val) ∧
    ∀ j < e.N, (((nodes u r).take (j+1)).map Prod.snd).count (some l.val) = 1 ↔
      min a.val b.val ≤ j ∧ j < max a.val b.val
  constructor
  · intro j hj
    have hj' : j < e.lineOrder.length := by simpa [hn] using hj
    simpa only [Fin.ext_iff] using hρ l ⟨j,hj'⟩
  · intro j _
    have hab : a ≠ b := by
      intro he
      have hslot := slot_injective hk ((vertexAt e ho).symm.injective he)
      exact (ne_of_lt (ρ l).key_lt_head) (congrArg Wick.photonKey hslot)
    exact prefix_count_of_ends u r hl.symm l.val a b hab (hρ l) j

/-- A graph with the code of a word with counterterms has the photon lines of the word. -/
theorem hasWiring_of_code : HasWiringOfCode := by
  intro q n hn u r hm
  have hf := fits_of_member hm
  have hr := decs_length hm.2.2.2
  refine ⟨hf, ?_, ?_⟩
  · intro e he hq hc
    subst q
    have hn' : 1 ≤ n ∧ n ≤ 3 := hn
    have ho := (catalogue_facts.1 n hn'.1 hn'.2 e he).2.1
    apply wired_of_code (self_order ho) ?_ hf.1 hr hc
    intro i
    obtain ⟨a, ha, _⟩ := ho i
    exact ha ▸ a.2
  · intro e he _ hc
    have h := vertex_properties he
    have ho : e.lineOrder.Perm (List.finRange e.N) := by
      rw [h.2.2.2.1]
      exact List.reverse_perm _
    apply wired_of_code ho ?_ hf.1 hr hc
    intro i
    obtain ⟨a, ha, _⟩ := h.2.1 i
    exact ha ▸ a.2

end

end QED.FourLoop.GroupV.Link
