/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Entries

/-!
# The photon pairs of a catalogue graph, read from its code
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainProof.SetCLink
open QED.OpenCatalogue.Routing
open scoped Classical
open QED.ChainProof.SetCLink QED.OpenCatalogue.Routing
open QED.ChainProof.SetCLink QED.OpenCatalogue.Routing QED.TwoLoop.LoopBound

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-! ## Catalogue order and decoration membership -/

/-- The catalogue's inverse fermion permutation visits the vertices in descending order. -/
private theorem sample_order_standard {m : ℕ} {R : RepC (m+1)} (h : Standard R.rep) :
    (⟨m+1,R.kinds,R.rep,R.grad⟩ : CatalogueEntry 1).lineOrder = (List.finRange (m+1)).reverse := by
  let next := R.rep.1.1
  have hit (j : ℕ) (hj : j < m+1) :
      ∃ t : Wick.FermionVertex R.kinds, (next.symm^[j+1]) (.inl 0) = .inr t ∧
        t.val.val = m - j := by
    induction j with
    | zero =>
      have hn : R.kinds (Fin.last m) ≠ .photonCt := h.hk _
      refine ⟨⟨Fin.last m, hn⟩, ?_, by simp⟩
      simpa [next] using next.symm_apply_eq.mpr
        ((h.end_in ⟨Fin.last m, hn⟩).mpr rfl).symm
    | succ j ih =>
      obtain ⟨t, ht, hv⟩ := ih (by omega)
      let i : Fin m := ⟨m - (j+1), by omega⟩
      have he : (h.strand i).tail = t := by
        apply Subtype.ext
        rw [h.tail_at, Fin.ext_iff]
        simp only [Fin.val_succ, i]
        omega
      refine ⟨(h.strand i).1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', ht, ← he]
        apply next.symm_apply_eq.mpr
        exact (h.strand i).apply_eq_inr_tail.symm
      · rw [h.head_at]
        rfl
  unfold CatalogueEntry.lineOrder
  have h1 : List.range (m+1) = (List.finRange (m+1)).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro k hk hl
      simp
  rw [h1, List.filterMap_map]
  have h2 : (fun i : Fin (m+1) => (Sum.elim (fun _ => none) (fun t => some t.val)
      ((next.symm^[i.val+1]) (.inl 0)))) = fun i => some i.rev := by
    funext i
    obtain ⟨t, ht, hv⟩ := hit i i.isLt
    rw [ht]
    exact congrArg some (Fin.ext (by simpa [Fin.val_rev] using hv))
  simp only [Function.comp_def]
  change (List.finRange (m+1)).filterMap _ = _
  rw [h2]
  simp [List.finRange_reverse]

/-- There is one entry for each vertex, and no contact after the last one. -/
theorem decs_shape {n d : ℕ} {r : Contacts} (hr : r ∈ contactsOfOrder n d) :
    r.length = n ∧ (∀ t, r.getLast? = some t → t.2 = []) := by
  induction n using Nat.twoStepInduction generalizing d r with
  | zero =>
    by_cases hd : d = 0 <;> simp_all [contactsOfOrder]
  | one =>
    simp only [contactsOfOrder, List.mem_singleton] at hr
    subst r
    simp
  | more n _ ih =>
    rw [contactsOfOrder, List.mem_flatMap] at hr
    obtain ⟨t, _, htmap⟩ := hr
    obtain ⟨r, hrec, rfl⟩ := List.mem_map.mp htmap
    obtain ⟨hlen, hlast⟩ := ih hrec
    refine ⟨by simp [hlen], fun t' ht' => hlast t' ?_⟩
    cases r with
    | nil => simp at hlen
    | cons hd tl => simpa only [List.getLast?_cons_cons] using ht'

/-- The word of an entry is irreducible, and the external vertex lies inside it. -/
theorem member_shape {n : ℕ} {u : PlacedWord} {r : Contacts} (hm : IsEntry .pauli n u r) :
    IsIrreducibleWord u.photons u.w ∧ ∃ p, u.p = some p ∧ p < u.w.length := by
  have h := hm.2.2.1
  rw [representatives, Finset.mem_filter, placedWords, Finset.mem_biUnion] at h
  obtain ⟨w, hw, hu⟩ := h.1
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hu
  change p ∈ (Finset.Ico 1 (List.ofFn w).length).image some at hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_, hj'⟩ := Finset.mem_Ico.mp hj
  have hw' := (Finset.mem_filter.mp hw).2
  rw [← he, show (PlacedWord.mk (List.ofFn w) (some j)).photons = (List.ofFn w).toFinset by rfl,
      hw'.2.1]
  exact ⟨hw', j, rfl, hj'⟩

/-! ## The expanded word and its prefix counts -/

/-- A vertex with the counterterms on the line after it, as a list of vertices of the graph. -/
def expandBlock (t : Option Photon × SiteContacts) : List (ℕ × Option Photon) :=
  (2*t.2.1 + 1, t.1) :: t.2.2.map (fun k => (2*k, none))

/-- Contacts do not change how often a photon occurs. -/
private theorem count_expandBlocks (a : List (Option Photon)) (r : Contacts)
    (hr : r.length = a.length) (l : Photon) :
    (((a.zip r).flatMap expandBlock).map Prod.snd).count (some l) = a.count (some l) := by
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
      simp only [List.zip_cons_cons, List.flatMap_cons, expandBlock, List.cons_append,
        List.map_cons, List.map_append, List.count_cons, List.count_append, hzero,
        zero_add]
      rw [ih ts hr]

/-- The external vertex does not change how often a photon occurs. -/
theorem count_pts (u : PlacedWord) (l : Photon) :
    u.sites.count (some l) = u.w.count l := by
  cases hp : u.p with
  | none =>
    simpa [PlacedWord.sites, markedWord, hp] using List.count_map_of_injective u.w Option.some
        (Option.some_injective Photon) l
  | some p =>
    have ht := List.count_map_of_injective (u.w.take p) (@Option.some Photon)
        (Option.some_injective Photon) l
    have hd := List.count_map_of_injective (u.w.drop p) (@Option.some Photon)
        (Option.some_injective Photon) l
    simp only [PlacedWord.sites, hp, markedWord, List.count_append, ht, hd, List.count_cons,
      List.count_nil, beq_iff_eq, reduceCtorEq, ite_false, add_zero]
    rw [← List.count_append, List.take_append_drop]

/-- Prefix counts equal the cardinalities of the corresponding sets of positions. -/
theorem count_take_positions {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) (k : ℕ) :
    (l.take k).count a = (Finset.univ.filter fun i : Fin l.length => i.val < k ∧ l[i] = a).card :=
        by
  have hlist : ∀ L : List α, L.count a = (L.map fun x => if x = a then 1 else 0).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.count_cons, beq_iff_eq, List.map_cons, List.sum_cons, ih]
      omega
  rw [hlist, List.map_take, ← List.ofFn_getElem_eq_map, List.sum_take_ofFn, Finset.sum_boole,
    Finset.filter_filter]
  rfl

/-- The local index of a site in a flattened list of nonempty blocks. -/
def blockStart {α γ : Type} (f : α → List γ) (l : List α) (i : ℕ) : ℕ :=
  ((l.take i).flatMap f).length

/-- Decompose the flattening at one of its blocks. -/
theorem flatMap_split {α γ : Type} (f : α → List γ) (l : List α)
    (i : Fin l.length) :
    l.flatMap f = (l.take i).flatMap f ++ (f l[i] ++ (l.drop (i+1)).flatMap f) := by
  have h : (l.take (i : ℕ) ++ [l[i]]) ++ l.drop (i.val+1) = l :=
    (congrArg (· ++ l.drop (i.val+1)) (List.take_succ_eq_append_getElem i.isLt)).symm.trans
      (List.take_append_drop _ _)
  calc
    l.flatMap f = ((l.take (i : ℕ) ++ [l[i]]) ++ l.drop (i.val+1)).flatMap f :=
      congrArg (List.flatMap f) h.symm
    _ = _ := by simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]

/-- At any offset in a block, only its opening letter contributes to the prefix count. -/
theorem count_at_block (u : PlacedWord) (r : Contacts) (hr : r.length = u.sites.length)
    (i : Fin (u.sites.zip r).length) (k : Fin (expandBlock (u.sites.zip r)[i]).length) (l :
        Photon) :
    (((nodes u r).take (blockStart expandBlock (u.sites.zip r) i + k + 1)).map Prod.snd).count
      (some l) = (u.sites.take (i+1)).count (some l) := by
  let L := u.sites.zip r
  have hlen : L.length = u.sites.length := by simp [L, hr]
  have hi : i.val < u.sites.length := hlen ▸ i.isLt
  have htake : L.take (i : ℕ) = (u.sites.take (i : ℕ)).zip (r.take (i : ℕ)) := by
    simp only [L, List.zip_eq_zipWith, List.take_zipWith]
  have hpast : (((L.take i).flatMap expandBlock).map Prod.snd).count (some l) =
      (u.sites.take i).count (some l) := by
    rw [htake]
    exact count_expandBlocks _ _ (by simp [hr]) l
  have hhere :
    ((((expandBlock L[i]).take (k.val+1)).map Prod.snd).count (some l)) =
        if u.sites[i.val] = some l then 1 else 0 := by
    have hz : (((((L[i]).2.2.map fun k => (2*k, (none : Option Photon))).take k).map
        Prod.snd).count (some l)) = 0 := by
      apply List.count_eq_zero_of_not_mem
      intro he
      obtain ⟨v, hv, hv'⟩ := List.mem_map.mp he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hv)
      cases hv'
    simp only [expandBlock, List.take_succ_cons, List.map_cons, List.count_cons, beq_iff_eq, hz,
      zero_add]
    have hz' : L[i].1 = u.sites[i.val] := congrArg Prod.fst
      (List.getElem_zip (l := u.sites) (l' := r) (h := i.isLt))
    rw [hz']
  change (((L.flatMap expandBlock).take (blockStart expandBlock L i + k.val +
      1)).map Prod.snd).count _ = _
  rw [flatMap_split expandBlock L i]
  change (((((L.take (i : ℕ)).flatMap expandBlock) ++
      (expandBlock L[i] ++ (L.drop (i+1)).flatMap expandBlock)).take
        (((L.take (i : ℕ)).flatMap expandBlock).length + k.val + 1)).map Prod.snd).count _ = _
  rw [add_assoc, List.take_length_add_append]
  rw [List.take_append_of_le_length (Nat.succ_le_of_lt k.isLt),
    List.map_append, List.count_append, hpast, hhere,
    List.take_succ_eq_append_getElem hi, List.count_append]
  simp [List.count_cons, beq_iff_eq]

/-! ## Reading vertex costs and photon partners -/

/-- The vertex `i` of the graph that belongs to a word with counterterms. -/
def readNode (u : PlacedWord) (r : Contacts) (i : ℕ) : ℕ × Option Photon :=
  (nodes u r)[i]?.getD (0, none)

/-- The other end of the photon at the vertex `i`. -/
def nodePartner (u : PlacedWord) (r : Contacts) (i : ℕ) : ℕ :=
  match (readNode u r i).2 with
  | none => 0
  | some l =>
      match (List.range (nodes u r).length).find?
          (fun j => j != i && (readNode u r j).2 == some l) with
      | none => 0
      | some j => j+1

/-- The code exposes the cost and partner of each vertex in electron order. -/
private theorem code_at {m : ℕ} (R : RepC (m+1)) (h : Standard R.rep)
    (u : PlacedWord) (r : Contacts)
    (hc : (⟨m+1,R.kinds,R.rep,R.grad⟩ : CatalogueEntry 1).code = wordCode u r) :
    (nodes u r).length = m+1 ∧ ∀ i : Fin (m+1),
      (OpenCatalogue.cost R.grad i.rev, (⟨m+1,R.kinds,R.rep,R.grad⟩ :
          CatalogueEntry 1).partner i.rev) =
        ((readNode u r i).1, nodePartner u r i) := by
  have hl : (nodes u r).length = m+1 := by
    have he := congrArg List.length hc
    simpa [CatalogueEntry.code, sample_order_standard h, wordCode] using he.symm
  refine ⟨hl, fun i => ?_⟩
  have he := congrArg (fun l : List (ℕ × ℕ) => l[i.val]?) hc
  have hi : i.val < (nodes u r).length := by rw [hl]; exact i.isLt
  have hleft : (⟨m+1,R.kinds,R.rep,R.grad⟩ : CatalogueEntry 1).code[i.val]? =
      some (OpenCatalogue.cost R.grad i.rev,
        (⟨m+1,R.kinds,R.rep,R.grad⟩ : CatalogueEntry 1).partner i.rev) := by
    simp [CatalogueEntry.code, sample_order_standard h, List.finRange_reverse,
      i.isLt]
  have hright : (wordCode u r)[i.val]? = some ((readNode u r i).1, nodePartner u r i) := by
    unfold wordCode
    rw [List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [hleft,hright] at he
  exact Option.some.inj he

/-- The number of the partner of a photon end is its reversed vertex index plus one. -/
private theorem partner_at {m : ℕ} (R : RepC (m+1)) (h : Standard R.rep)
    (s : Wick.PhotonSlot R.kinds) :
    (⟨m+1,R.kinds,R.rep,R.grad⟩ : CatalogueEntry 1).partner s.1 =
      Sum.elim (fun _ => 0) (fun t : Wick.PhotonSlot R.kinds => t.1.rev.val+1)
        (R.rep.1.2 (.inr s)) := by
  have hslot : 0 < (R.kinds s.1).photonSlots := Nat.zero_lt_of_lt s.2.isLt
  have hs : (⟨s.1,⟨0,hslot⟩⟩ : Wick.PhotonSlot R.kinds) = s := by
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (h.slot0 s).symm))
  simp only [CatalogueEntry.partner, dite_eq_left hslot, hs, sample_order_standard h]
  cases ht : R.rep.1.2 (.inr s) with
  | inl j => rfl
  | inr t =>
    simp only [Sum.elim_inr, Nat.add_right_cancel_iff]
    have hi : t.1.rev.val < ((List.finRange (m+1)).reverse).length := by simp
    have hg : ((List.finRange (m+1)).reverse)[t.1.rev.val]'hi = t.1 := by
      simp only [List.finRange_reverse, List.getElem_map, List.getElem_finRange]
      exact Fin.rev_rev t.1
    exact (congrArg ((List.finRange (m+1)).reverse.idxOf) hg.symm).trans
      (List.Nodup.idxOf_getElem (List.nodup_reverse.mpr (List.nodup_finRange _)) _ hi)

/-- The positions of a given photon are two distinct elements of the expanded word. -/
theorem label_positions {m : ℕ} (u : PlacedWord) (r : Contacts)
    (hp : IsIrreducibleWord u.photons u.w) (hr : r.length = u.sites.length)
    (hl : (nodes u r).length = m+1) (l : ↥u.photons) :
    ∃ a b : Fin (m+1), a ≠ b ∧ ∀ i : Fin (m+1),
      (readNode u r i).2 = some l.val ↔ i = a ∨ i = b := by
  let v := (nodes u r).map Prod.snd
  have hv : v.length = m+1 := by simpa [v] using hl
  have hc : v.count (some l.val) = 2 := by
    change (((u.sites.zip r).flatMap expandBlock).map Prod.snd).count (some l.val) = 2
    rw [count_expandBlocks _ _ hr, count_pts]
    exact hp.2.2.1 _ l.2
  have hset :
      (Finset.univ.filter fun i : Fin v.length => v[i] = some l.val).card = 2 := by
    have htake := count_take_positions v (some l.val) v.length
    symm
    simpa using (show (v.take v.length).count (some l.val) = 2 by simpa using hc).symm.trans htake
  obtain ⟨a,b,hab,hpair⟩ := Finset.card_eq_two.mp hset
  refine ⟨a.cast hv, b.cast hv, fun e => hab (Fin.ext (congrArg (Fin.val : Fin (m+1) → ℕ) e)),
      fun i => ?_⟩
  have hi : i.val < (nodes u r).length := by rw [hl]; exact i.isLt
  have he : i.cast hv.symm ∈ (Finset.univ.filter fun j : Fin v.length => v[j] = some l.val) ↔
      i.cast hv.symm ∈ ({a,b} : Finset (Fin v.length)) := by rw [hpair]
  simpa [Finset.mem_filter, v, readNode, List.getElem?_eq_getElem hi, Fin.ext_iff] using he

/-- The photon at a vertex is a photon of the word. -/
theorem node_label_mem (u : PlacedWord) (r : Contacts) (hr : r.length = u.sites.length)
    {i : ℕ} {l : Photon} (h : (readNode u r i).2 = some l) : l ∈ u.photons := by
  have hi : i < (nodes u r).length := by
    by_contra! hi
    simp [readNode, List.getElem?_eq_none_iff.mpr hi] at h
  have hmem : some l ∈ (nodes u r).map Prod.snd := by
    rw [readNode, List.getElem?_eq_getElem hi, Option.getD_some] at h
    exact List.mem_map.mpr ⟨_, List.getElem_mem hi, h⟩
  have hp := List.count_pos_iff.mpr hmem
  change 0 < (((u.sites.zip r).flatMap expandBlock).map Prod.snd).count (some l) at hp
  rw [count_expandBlocks _ _ hr, count_pts, List.count_pos_iff] at hp
  exact List.mem_toFinset.mpr hp

/-- A photon-bearing node has odd cost. -/
theorem node_label_odd (u : PlacedWord) (r : Contacts) {i : ℕ} {l : Photon}
    (h : (readNode u r i).2 = some l) : (readNode u r i).1 % 2 = 1 := by
  have hi : i < (nodes u r).length := by
    by_contra! hi
    simp [readNode, List.getElem?_eq_none_iff.mpr hi] at h
  rw [readNode, List.getElem?_eq_getElem hi, Option.getD_some] at h ⊢
  have hm := List.getElem_mem hi
  change (nodes u r)[i] ∈ (u.sites.zip r).flatMap expandBlock at hm
  obtain ⟨t, ht, ht'⟩ := List.mem_flatMap.mp hm
  rcases List.mem_cons.mp ht' with he | he
  · rw [he]
    dsimp
    omega
  · obtain ⟨k, hk, he⟩ := List.mem_map.mp he
    rw [← he] at h
    cases h

/-- The order of a vertex is odd exactly if it has a photon. -/
theorem cost_odd_iff {m : ℕ} (R : RepC (m+1)) (h : Standard R.rep) (t : Fin (m+1)) :
    OpenCatalogue.cost R.grad t % 2 = 1 ↔ 0 < (R.kinds t).photonSlots := by
  have hk := h.hk t
  unfold OpenCatalogue.cost
  by_cases he : R.kinds t = .gauge
  · simp [he, Wick.VertexKind.order, Wick.VertexKind.photonSlots]
  · rw [dite_eq_left he]
    generalize R.grad ⟨t,he⟩ = k
    cases ht : R.kinds t <;>
      simp_all [Wick.VertexKind.order, Wick.VertexKind.photonSlots]

/-- For two occurrences, the code points from either occurrence to the other. -/
private theorem nodePartner_of_pair {m : ℕ} (u : PlacedWord) (r : Contacts)
    (hl : (nodes u r).length = m+1) (l : Photon) (a b : Fin (m+1)) (hab : a ≠ b)
    (he : ∀ i : Fin (m+1), (readNode u r i).2 = some l ↔ i = a ∨ i = b) :
    nodePartner u r a = b.val+1 := by
  have ha := (he a).mpr (.inl rfl)
  have hb := (he b).mpr (.inr rfl)
  have ha' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  unfold nodePartner
  rw [ha]
  have hfind : (List.range (nodes u r).length).find?
      (fun j => j != a.val && (readNode u r j).2 == some l) = some b.val := by
    rw [List.find?_eq_some_iff_getElem]
    have hb' : b.val < (List.range (nodes u r).length).length := by simp [hl, b.isLt]
    refine ⟨by simp [hb, ha'.symm], b.val, hb', by simp, ?_⟩
    intro j hj
    have hj' : j < m+1 := by omega
    rw [List.getElem_range]
    by_cases ha : j = a.val
    · simp [ha]
    · have hn : (readNode u r j).2 ≠ some l := by
        intro hjl
        rcases (he ⟨j,hj'⟩).mp hjl with e | e
        · exact ha (congrArg Fin.val e)
        · have hval : j = b.val := congrArg Fin.val e
          omega
      simp [hn]
  simp [hfind]

/-- A nonzero code partner identifies the two matching photon letters. -/
theorem nodePartner_some (u : PlacedWord) (r : Contacts) (i j : ℕ)
    (h : nodePartner u r i = j+1) :
    ∃ l, (readNode u r i).2 = some l ∧ (readNode u r j).2 = some l := by
  unfold nodePartner at h
  cases ha : (readNode u r i).2 with
  | none => simp [ha] at h
  | some l =>
    rw [ha] at h
    cases hj : (List.range (nodes u r).length).find?
        (fun j => j != i && (readNode u r j).2 == some l) with
    | none => simp [hj] at h
    | some k =>
      simp only [hj, Nat.add_right_cancel_iff] at h
      subst k
      have hh := List.find?_some hj
      exact ⟨l, rfl, by simpa using (Bool.and_eq_true_iff.mp hh).2⟩

/-! ## Matching the photon pairs -/

/-- A representative of an orbit as an entry of the catalogue. -/
abbrev catalogueSample {m : ℕ} (R : RepC (m+1)) : CatalogueEntry 1 :=
  ⟨m+1,R.kinds,R.rep,R.grad⟩

/-- The vertices of a graph are those of the word with counterterms: the same orders, and the same
photon lines. -/
structure WordMatch {m : ℕ} (R : RepC (m+1)) (h : Standard R.rep)
    (u : PlacedWord) (r : Contacts) where
  length_eq : (nodes u r).length = m+1
  cost_eq : ∀ i : Fin (m+1), OpenCatalogue.cost R.grad i.rev = (readNode u r i).1
  photon : ↥u.photons ≃ PhotonLine R.rep
  ends : ∀ (l : ↥u.photons) (i : Fin (m+1)),
    (readNode u r i).2 = some l.val ↔
      i = (photon l).1.1.rev ∨ i = (photon l).head.1.rev
  probe : (readNode u r h.x0.1.rev).2 = none

/-- The partner code identifies the pair of positions of every catalogue photon. -/
theorem wordMatch_of_code {m : ℕ} (R : RepC (m+1)) (h : Standard R.rep)
    (u : PlacedWord) (r : Contacts) (hp : IsIrreducibleWord u.photons u.w) (hr : r.length =
        u.sites.length)
    (hc : (catalogueSample R).code = wordCode u r) : Nonempty (WordMatch R h u r) := by
  obtain ⟨hl, hcode⟩ := code_at R h u r hc
  have hcost (i : Fin (m+1)) : OpenCatalogue.cost R.grad i.rev = (readNode u r i).1 :=
    congrArg Prod.fst (hcode i)
  have hpartner (i : Fin (m+1)) : (catalogueSample R).partner i.rev = nodePartner u r i :=
    congrArg Prod.snd (hcode i)
  have hprobe : (readNode u r h.x0.1.rev).2 = none := by
    have hz := hpartner h.x0.1.rev
    rw [Fin.rev_rev, partner_at R h h.x0, h.ext_in] at hz
    change 0 = nodePartner u r h.x0.1.rev at hz
    cases he : (readNode u r h.x0.1.rev).2 with
    | none => rfl
    | some l =>
      let x : ↥u.photons := ⟨l, node_label_mem u r hr he⟩
      obtain ⟨a,b,hab,heq⟩ := label_positions u r hp hr hl x
      rcases (heq _).mp he with e | e
      · rw [e, nodePartner_of_pair u r hl l a b hab heq] at hz
        omega
      · have H (i) := (heq i).trans or_comm
        rw [e, nodePartner_of_pair u r hl l b a hab.symm H] at hz
        omega
  have hedge (g : PhotonLine R.rep) : ∃ l : ↥u.photons, ∀ i : Fin (m+1),
      (readNode u r i).2 = some l.val ↔ i = g.1.1.rev ∨ i = g.head.1.rev := by
    have he := hpartner g.1.1.rev
    rw [Fin.rev_rev, partner_at R h g.1, apply_inr_photonLine] at he
    change g.head.1.rev.val+1 = nodePartner u r g.1.1.rev at he
    obtain ⟨l, ha, hb⟩ := nodePartner_some u r _ _ he.symm
    let x : ↥u.photons := ⟨l, node_label_mem u r hr ha⟩
    obtain ⟨a,b,hab,hs⟩ := label_positions u r hp hr hl x
    have hne : g.1.1.rev ≠ g.head.1.rev :=
      fun e => (ne_of_lt (h.ordered g)) (Fin.rev_injective e)
    have ha' := (hs _).mp ha
    have hb' := (hs _).mp hb
    refine ⟨x, fun i => (hs i).trans ?_⟩
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact (hne (ha'.trans hb'.symm)).elim
    · rw [ha',hb']
    · rw [ha',hb',or_comm]
    · exact (hne (ha'.trans hb'.symm)).elim
  choose name hname using hedge
  have hinj : Function.Injective name := by
    intro a b e
    have ha := (hname a a.1.1.rev).mpr (.inl rfl)
    rw [e] at ha
    apply Subtype.ext
    apply h.slot_inj
    rcases (hname b _).mp ha with eq | eq
    · exact Fin.rev_injective eq
    · exact (h.separates a b (Fin.rev_injective eq)).elim
  have hsurj : Function.Surjective name := by
    intro l
    obtain ⟨i,j,_,hi⟩ := label_positions u r hp hr hl l
    have hai := (hi i).mpr (.inl rfl)
    have ho := node_label_odd u r hai
    rw [← hcost i] at ho
    let s : Wick.PhotonSlot R.kinds := ⟨i.rev, ⟨0,(cost_odd_iff R h i.rev).mp ho⟩⟩
    rcases h.coverage h.numbering s with he | ⟨j,he | he⟩
    · have e : i = h.x0.1.rev := by
        have es : i.rev = h.x0.1 := congrArg Sigma.fst he
        rw [← es, Fin.rev_rev]
      rw [e,hprobe] at hai
      cases hai
    · refine ⟨h.numbering j, Subtype.ext ?_⟩
      have e : i = (h.numbering j).1.1.rev := by
        rw [← he]
        simp [s]
      exact Option.some.inj (((hname _ i).mpr (.inl e)).symm.trans hai)
    · refine ⟨h.numbering j, Subtype.ext ?_⟩
      have e : i = (h.numbering j).head.1.rev := by
        rw [← he]
        simp [s]
      exact Option.some.inj (((hname _ i).mpr (.inr e)).symm.trans hai)
  let equiv : PhotonLine R.rep ≃ ↥u.photons := Equiv.ofBijective name ⟨hinj,hsurj⟩
  refine ⟨⟨hl, hcost, equiv.symm, ?_, hprobe⟩⟩
  intro l i
  simpa only [show name (equiv.symm l) = l from equiv.apply_symm_apply l] using
    hname (equiv.symm l) i

/-- Exactly the earlier of two positions is in a prefix ending between them. -/
theorem filter_pair_card_one {N : ℕ} (a b : Fin N) (hab : a < b) (j : ℕ) :
    (({a,b} : Finset (Fin N)).filter (fun i => i.val < j+1)).card = 1 ↔
      a.val ≤ j ∧ j < b.val := by
  have hn : a ≠ b := ne_of_lt hab
  have hab' : a.val < b.val := hab
  rw [Finset.filter_insert, Finset.filter_singleton]
  by_cases hb : b.val < j+1
  · have ha : a.val < j+1 := hab'.trans hb
    rw [ite_eq_left ha, ite_eq_left hb, Finset.card_pair hn]
    omega
  · by_cases ha : a.val < j+1
    · rw [ite_eq_left ha, ite_eq_right hb, Finset.insert_empty, Finset.card_singleton]
      omega
    · rw [ite_eq_right ha, ite_eq_right hb, Finset.card_empty]
      omega

/-- A photon is open over a line exactly if one of its two ends comes before the line. -/
theorem WordMatch.open_iff {m : ℕ} {R : RepC (m+1)} {h : Standard R.rep}
    {u r} (M : WordMatch R h u r) (j : ℕ) (l : ↥u.photons) :
    (((nodes u r).take (j+1)).map Prod.snd).count (some l.val) = 1 ↔
      (M.photon l).head.1.rev.val ≤ j ∧ j < (M.photon l).1.1.rev.val := by
  let a := (M.photon l).head.1.rev
  let b := (M.photon l).1.1.rev
  have hab : a < b := by simpa [a,b] using h.ordered (M.photon l)
  let v := (nodes u r).map Prod.snd
  have hl : v.length = m+1 := by simpa [v] using M.length_eq
  have he (i : Fin v.length) : v[i] = some l.val ↔ i = a.cast hl.symm ∨ i = b.cast hl.symm := by
    have hi : i.val < (nodes u r).length := by simpa [v] using i.isLt
    have hep := M.ends l (i.cast hl)
    change (readNode u r i.val).2 = some l.val ↔ i.cast hl = b ∨ i.cast hl = a at hep
    unfold readNode at hep
    rw [List.getElem?_eq_getElem hi, Option.getD_some] at hep
    change ((nodes u r).map Prod.snd)[i.val] = _ ↔ _
    rw [List.getElem_map]
    simp only [Fin.ext_iff, Fin.val_cast] at hep ⊢
    exact hep.trans or_comm
  rw [List.map_take]
  change (v.take (j+1)).count (some l.val) = 1 ↔ a.val ≤ j ∧ j < b.val
  rw [count_take_positions]
  simp_rw [he]
  have hf : (Finset.univ.filter fun i : Fin v.length =>
      i.val < j+1 ∧ (i = a.cast hl.symm ∨ i = b.cast hl.symm)) =
      ({a.cast hl.symm,b.cast hl.symm} : Finset (Fin v.length)).filter (fun i => i.val < j+1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
    exact and_comm
  rw [hf]
  exact filter_pair_card_one (a.cast hl.symm) (b.cast hl.symm) hab j

end

end QED.FourLoop.GroupV.Link
