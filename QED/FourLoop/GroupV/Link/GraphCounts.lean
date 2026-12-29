/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.OpenLine.OpenReading
public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# The numbers of graphs and of products of each set
-/

@[expose] public section

open QED

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-! ## Catalogue readings -/

/-- Zero-based site numbers, their costs, and any internal photon mates. -/
private structure EntryData where
  probe : ℕ
  sites : List (ℕ × ℕ × Option ℕ)

/-- The zero-based mate of a photon site, when its partner is internal. -/
private def internalMate (e : CatalogueEntry 1) (i : Fin e.N) : Option ℕ :=
  if h : 0 < (e.kinds i).photonSlots then
    Sum.elim (fun _ => none) (fun s => some s.1.val) (e.C.1.2 (.inr ⟨i, ⟨0, h⟩⟩))
  else none

/-- The data of a catalogue entry. -/
private def sampleData (e : CatalogueEntry 1) : EntryData :=
  ⟨externalPosition e, (List.finRange e.N).map fun i => (i.val, OpenCatalogue.cost e.g i,
      internalMate e i)⟩

/-- The same data from the catalogue, where the vertices are numbered from one. -/
private def readingData (r : ℕ × List (ℕ × ℕ)) : EntryData :=
  ⟨if r.1 = 0 then r.2.length else r.1 - 1,
    r.2.zipIdx.map fun s => (s.2, s.1.1, if s.1.2 = 0 then none else some (s.1.2 - 1))⟩

/-- Changing the numbering convention recovers the data of the original sample. -/
private theorem sampleData_reading (e : CatalogueEntry 1) :
    sampleData e = readingData (OpenCatalogue.reading ⟨e.kinds, e.C, e.g⟩) := by
  rw [sampleData, readingData]
  congr 1
  · change _ = if _ then ((List.finRange e.N).map _).length else _
    rw [List.length_map, List.length_finRange]
    unfold externalPosition OpenCatalogue.reading OpenCatalogue.fieldNumber
    rcases e.C.1.2 (.inl 0) with i | t <;> simp
  · unfold OpenCatalogue.reading
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_finRange, Nat.zero_add,
        internalMate, OpenCatalogue.fieldNumber]
      refine Prod.ext (by simp) (Prod.ext rfl ?_)
      dsimp only
      split
      · have hmate (x : Fin 1 ⊕ Wick.PhotonSlot e.kinds) :
            Sum.elim (fun _ => none) (fun s => some s.1.val) x =
              if OpenCatalogue.fieldNumber x = 0 then none
              else some (OpenCatalogue.fieldNumber x - 1) := by
          cases x <;> simp [OpenCatalogue.fieldNumber]
        exact hmate _
      · simp

/-- The number of crossing photons. -/
private def EntryData.cross (d : EntryData) : ℕ :=
  d.sites.countP fun s => decide (s.1 < d.probe) && s.2.2.any (fun j => decide (d.probe < j))

/-- The order of the vertices that pass the test. -/
private def EntryData.cost (d : EntryData) (test : ℕ → Bool) : ℕ :=
  (d.sites.map fun s => if test s.1 then s.2.1 else 0).sum

/-- A photon crosses exactly if its other end is beyond the external vertex. -/
private theorem across_internalMate (e : CatalogueEntry 1) (i : Fin e.N) :
    crossesExternal e i = (internalMate e i).any (fun j => decide (externalPosition e < j)) := by
  unfold crossesExternal internalMate
  split <;> rename_i h
  · cases e.C.1.2 (.inr ⟨i, ⟨0, h⟩⟩) <;> rfl
  · rfl

private theorem crossings_data (e : CatalogueEntry 1) : (sampleData e).cross = crossingPhotons e :=
    by
  simp only [crossingPhotons, EntryData.cross, sampleData, List.countP_eq_length_filter,
      List.filter_map,
    List.length_map, across_internalMate]
  rfl

/-- The list-based cost calculation agrees with the finite sum. -/
private theorem cost_data (e : CatalogueEntry 1) (test : ℕ → Bool) :
    (sampleData e).cost test =
      ∑ i : Fin e.N, if test i.val then OpenCatalogue.cost e.g i else 0 := by
  simp only [EntryData.cost, sampleData, List.map_map]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  rfl

/-- The orders at the external vertex and on its two sides. -/
private theorem costs_data (e : CatalogueEntry 1) :
    (sampleData e).cost (fun i => i == externalPosition e) = externalOrder e ∧
    (sampleData e).cost (fun i => decide (i < externalPosition e)) = orderBefore e ∧
    (sampleData e).cost (fun i => decide (externalPosition e < i)) = orderAfter e := by
  simp [cost_data, externalOrder, orderBefore, orderAfter]

/-- Restrict the catalogue to a specified vertex count. -/
private def catalogueSlice (n k : ℕ) : List (CatalogueEntry 1) :=
  (OpenCatalogue.entries (2*n+1) k).map fun r => ⟨k, r.kinds, r.rep, r.grad⟩

/-- In a catalogue entry the gauge sites are exactly the sites of unit cost. -/
private theorem plain_data {n k : ℕ} {e : CatalogueEntry 1} (he : e ∈ catalogueSlice n k) :
    (sampleData e).sites.all (fun s => s.2.1 == 1) = isBare e := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  unfold OpenCatalogue.entries at hr
  obtain ⟨w, hw, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hr
  simp only [sampleData, List.all_map, isBare]
  congr 1
  funext i
  change (OpenCatalogue.cost (OpenCatalogue.grad w) i == 1) =
    (OpenCatalogue.kind (w i) == .gauge)
  rw [OpenCatalogue.cost_grad ((OpenCatalogue.mem_codes w).mp hw).1]
  unfold OpenCatalogue.kind
  split_ifs with h <;> simp [h]

/-! ## Parent and contact counts -/

/-- The side orders of the six sets. -/
private def sideTargets : List SideOrders := List.ofFn setSideData

/-- The number of a class: the set, without or with counterterms. -/
private def parentBucket (d : EntryData) : ℕ :=
  if d.cost (fun i => i == d.probe) == 1 then
    let a := d.cost (fun i => decide (i < d.probe))
    let b := d.cost (fun i => decide (d.probe < i))
    let isPlain := d.sites.all (fun s => s.2.1 == 1)
    2 * sideTargets.idxOf (d.cross, min a b, max a b) + (!isPlain).toNat
  else 12

/-- The number of the class of graphs: the set, without or with counterterms. -/
private def stageBucket (s : SetIndex) (isPlain : Bool) : ℕ :=
  2 * s.val + (!isPlain).toNat

private theorem stageBucket_lt (s : SetIndex) (isPlain : Bool) :
    stageBucket s isPlain < 12 := by
  have hs := s.isLt
  cases isPlain <;> simp [stageBucket] <;> omega

/-- The side orders of the six sets are different, and their position in the list is the number of
the set. -/
private theorem sideTarget_index (s : SetIndex) (p : SideOrders) :
    sideTargets.idxOf p = s.val ↔ p = setSideData s := by
  have hn : sideTargets.Nodup := by decide +kernel
  have hs : s.val < sideTargets.length := by simp [sideTargets]
  have hget : sideTargets[s.val] = setSideData s := List.getElem_ofFn (f := setSideData) hs
  constructor
  · intro h
    have hi : sideTargets.idxOf p < sideTargets.length := h ▸ hs
    have he := List.getElem_idxOf hi
    simpa [h, hget] using he.symm
  · rintro rfl
    simpa only [hget] using hn.idxOf_getElem _ hs

/-- A bucket corresponds to the direct filter followed by the choice of grade. -/
private theorem parentBucket_matches (s : SetIndex) (isPlain : Bool)
    {k : ℕ} {e : CatalogueEntry 1} (he : e ∈ catalogueSlice 4 k) :
    (parentBucket (sampleData e) == stageBucket s isPlain) =
      ((isBare e == isPlain) && (externalOrder e == 1 && sideData e == setSideData s)) := by
  have ⟨hp, hl, hr⟩ := costs_data e
  have hprobe : (sampleData e).probe = externalPosition e := rfl
  simp only [parentBucket, hprobe, hp, hl, hr, crossings_data, plain_data he]
  by_cases hp : externalOrder e = 1
  · simp only [hp, beq_self_eq_true, ite_true, Bool.true_and]
    change (2 * sideTargets.idxOf (sideData e) + (!isBare e).toNat == stageBucket s isPlain) = _
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Bool.and_eq_true, stageBucket, ← sideTarget_index]
    generalize sideTargets.idxOf (sideData e) = k
    cases isBare e <;> cases isPlain <;> simp <;> omega
  · have hf : (externalOrder e == 1) = false := Bool.eq_false_iff.mpr fun h => hp (eq_of_beq h)
    rw [hf]
    simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.and_false]
    have hb := stageBucket_lt s isPlain
    exact Bool.eq_false_iff.mpr fun h => by have := eq_of_beq h; omega

/-- Store each bucket's multiplicity in one digit of a common base. -/
private def packedCounts (base : ℕ) (buckets : List ℕ) : ℕ :=
  (buckets.map fun k => base ^ k).sum

/-- The classes without the first one. -/
private def lowerBuckets (buckets : List ℕ) : List ℕ :=
  buckets.filterMap fun
    | 0 => none
    | k+1 => some k

/-- Separate the units digit from the higher buckets. -/
private theorem packed_step (base : ℕ) (buckets : List ℕ) :
    packedCounts base buckets = buckets.count 0 + base * packedCounts base (lowerBuckets buckets)
        := by
  induction buckets with
  | nil => simp [packedCounts, lowerBuckets]
  | cons k buckets ih =>
    cases k with
    | zero =>
      simp only [packedCounts, List.map_cons, List.sum_cons, pow_zero] at *
      rw [ih, List.count_cons_self]
      change _ = _ + base * packedCounts base (lowerBuckets buckets)
      unfold packedCounts
      omega
    | succ k =>
      have hzero : k+1 ≠ 0 := Nat.succ_ne_zero k
      simp only [packedCounts, lowerBuckets, List.filterMap_cons, List.map_cons, List.sum_cons,
        List.count_cons_of_ne hzero] at *
      rw [ih, pow_succ', Nat.mul_add]
      ac_rfl

/-- Dropping the units digit lowers every remaining bucket index by one. -/
private theorem lowerBuckets_count (buckets : List ℕ) (k : ℕ) :
    (lowerBuckets buckets).count k = buckets.count (k+1) := by
  induction buckets with
  | nil => rfl
  | cons i buckets ih =>
    cases i <;> simp [lowerBuckets, ← ih, List.count_cons]

/-- Extract one bucket count without carry into the adjacent digits. -/
private theorem packed_digit (base : ℕ) (k : ℕ) (buckets : List ℕ) (hb : buckets.length < base) :
    (packedCounts base buckets / base ^ k) % base = buckets.count k := by
  have h0 : buckets.count 0 < base := List.count_le_length.trans_lt hb
  induction k generalizing buckets with
  | zero =>
    rw [pow_zero, Nat.div_one, packed_step, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  | succ k ih =>
    have hl : (lowerBuckets buckets).length < base := (List.length_filterMap_le _ _).trans_lt hb
    rw [pow_succ', ← Nat.div_div_eq_div_mul, packed_step, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt h0, zero_add, ih _ hl (List.count_le_length.trans_lt hl), lowerBuckets_count]

/-- The numbers of graphs in all classes, for graphs with `k` vertices, as one natural number. -/
private def parentPacked (k : ℕ) : ℕ :=
  packedCounts 2048 ((OpenCatalogue.readings 9 k).map (parentBucket ∘ readingData))

/-- Each part of the catalogue has fewer than 2048 graphs. -/
private theorem reading_length_lt {k : ℕ} (hk : k < 10) :
    (OpenCatalogue.readings 9 k).length < 2048 := by
  rw [← OpenCatalogue.map_reading_entries, List.length_map]
  have hb : (OpenCatalogue.entries 9 k).length ≤
      ∑ i ∈ Finset.range 10, (OpenCatalogue.entries 9 i).length :=
    Finset.single_le_sum (f := fun i => (OpenCatalogue.entries 9 i).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  rw [OpenCatalogue.size.1] at hb
  omega

/-- The number of graphs in the class `k`. -/
private def parentDigit (counts k : ℕ) : ℕ := counts / 2048 ^ k % 2048

/-- The digit of the packed number is the number of graphs in the class. -/
private theorem parent_digit_count (s : SetIndex) (isPlain : Bool) (k : ℕ) (hk : k < 10) :
    parentDigit (parentPacked k) (stageBucket s isPlain) =
      (catalogueSlice 4 k).countP fun e => (isBare e == isPlain) &&
        (externalOrder e == 1 && sideData e == setSideData s) := by
  unfold parentDigit parentPacked
  rw [packed_digit _ _ _ (by simpa using reading_length_lt hk)]
  simp only [List.count, List.countP_map, ← OpenCatalogue.map_reading_entries]
  unfold catalogueSlice
  simp only [List.countP_map]
  apply List.countP_congr
  intro r hr
  have he : (⟨k, r.kinds, r.rep, r.grad⟩ : CatalogueEntry 1) ∈ catalogueSlice 4 k :=
    List.mem_map_of_mem hr
  simpa only [Function.comp_apply, sampleData_reading] using
    (Bool.eq_iff_iff.mp (parentBucket_matches s isPlain he))

/-- Add the bucket counts over the ten vertex sizes of order four. -/
private theorem parent_length (s : SetIndex) (isPlain : Bool) :
    ((setEntries s).filter fun e => isBare e == isPlain).length =
      ((List.range 10).map fun k => parentDigit (parentPacked k) (stageBucket s isPlain)).sum := by
  rw [setEntries, List.filter_filter, ← List.countP_eq_length_filter]
  change List.countP _ ((List.range 10).flatMap (catalogueSlice 4)) = _
  rw [List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro k hk
  exact (parent_digit_count s isPlain k (List.mem_range.mp hk)).symm

/-- The numbers of graphs by the number of vertices, two for each set. -/
private def checkedParentHistogram : ℕ → List ℕ
  | 3 => [0,2,0,0,0,2,0,0,0,0,0,0]
  | 4 => [0,6,0,0,0,6,0,0,0,0,0,0]
  | 5 => [0,30,0,12,0,22,0,8,0,0,0,0]
  | 6 => [0,50,0,24,0,34,0,16,0,0,0,0]
  | 7 => [0,124,0,92,0,60,0,48,0,36,0,0]
  | 8 => [0,100,0,80,0,44,0,40,0,36,0,0]
  | 9 => [148,0,148,0,40,0,50,0,108,0,24,0]
  | _ => List.replicate 12 0

/-- The numbers of graphs that belong to none of the six sets, by the number of vertices. -/
private def outsideStage : ℕ → ℕ
  | 1 => 1
  | 3 => 6
  | 4 => 8
  | 5 => 33
  | 6 => 24
  | 7 => 50
  | _ => 0

/-- The table of these numbers, as one natural number. -/
private def checkedPacked (k : ℕ) : ℕ :=
  (((checkedParentHistogram k ++ [outsideStage k]).zipIdx).map fun (c,i) => c * 2048 ^ i).sum

/-- The numbers of graphs with 0 vertices in all classes. -/
private theorem parent_histogram_0 : parentPacked 0 = checkedPacked 0 := by
  decide +kernel

/-- The numbers of graphs with 1 vertices in all classes. -/
private theorem parent_histogram_1 : parentPacked 1 = checkedPacked 1 := by
  decide +kernel

/-- The numbers of graphs with 2 vertices in all classes. -/
private theorem parent_histogram_2 : parentPacked 2 = checkedPacked 2 := by
  decide +kernel

/-- The numbers of graphs with 3 vertices in all classes. -/
private theorem parent_histogram_3 : parentPacked 3 = checkedPacked 3 := by
  decide +kernel

/-- The numbers of graphs with 4 vertices in all classes. -/
private theorem parent_histogram_4 : parentPacked 4 = checkedPacked 4 := by
  decide +kernel

/-- The numbers of graphs with 5 vertices in all classes. -/
private theorem parent_histogram_5 : parentPacked 5 = checkedPacked 5 := by
  decide +kernel

/-- The numbers of graphs with 6 vertices in all classes. -/
private theorem parent_histogram_6 : parentPacked 6 = checkedPacked 6 := by
  decide +kernel

/-- The numbers of graphs with 7 vertices in all classes. -/
private theorem parent_histogram_7 : parentPacked 7 = checkedPacked 7 := by
  decide +kernel

/-- The numbers of graphs with 8 vertices in all classes. -/
private theorem parent_histogram_8 : parentPacked 8 = checkedPacked 8 := by
  decide +kernel

/-- The numbers of graphs with 9 vertices in all classes. -/
private theorem parent_histogram_9 : parentPacked 9 = checkedPacked 9 := by
  decide +kernel

/-- The table for all ten numbers of vertices. -/
private theorem parent_histogram_checked (k : ℕ) (hk : k < 10) :
    parentPacked k = checkedPacked k := by
  interval_cases k
  · exact parent_histogram_0
  · exact parent_histogram_1
  · exact parent_histogram_2
  · exact parent_histogram_3
  · exact parent_histogram_4
  · exact parent_histogram_5
  · exact parent_histogram_6
  · exact parent_histogram_7
  · exact parent_histogram_8
  · exact parent_histogram_9

/-- The number of graphs of a set, summed over the number of vertices. -/
private def parentTotal (s : SetIndex) (isPlain : Bool) : ℕ :=
  ((List.range 10).map fun k => parentDigit (checkedPacked k) (stageBucket s isPlain)).sum

/-- Each number of graphs is the sum of one column of the table. -/
private theorem parent_length_checked (s : SetIndex) (isPlain : Bool) :
    ((setEntries s).filter fun e => isBare e == isPlain).length = parentTotal s isPlain := by
  rw [parent_length, parentTotal]
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  exact congrArg (fun counts => parentDigit counts (stageBucket s isPlain))
    (parent_histogram_checked k (List.mem_range.mp hk))

/-- The number of all graphs of a set, without and with counterterms. -/
private theorem parent_totals (s : SetIndex) :
    parentTotal s true = (![148,148,40,50,108,24] : SetIndex → ℕ) s ∧
    parentTotal s false = (![312,208,168,112,72,0] : SetIndex → ℕ) s := by
  fin_cases s <;> decide +kernel

/-- The numbers of graphs of the set `s` without and with counterterms. -/
theorem setEntries_length : ∀ s, SetEntriesLength s := by
  intro s
  have h := parent_totals s
  rw [← parent_length_checked s true, ← parent_length_checked s false] at h
  have ht : (fun e : CatalogueEntry 1 => isBare e == true) = isBare := by
    funext e
    cases isBare e <;> rfl
  have hf : (fun e : CatalogueEntry 1 => isBare e == false) = (fun e => !isBare e) := by
    funext e
    cases isBare e <;> rfl
  rw [ht, hf] at h
  exact h

/-! ## Product counts -/

/-- The side orders, if the external vertex carries no counterterm and a photon crosses. -/
private def ordinaryProfile? (d : EntryData) : Option SideOrders :=
  let z := d.cross
  if d.cost (fun i => i == d.probe) == 1 && decide (0 < z) then
    some (z, (d.cost (fun i => decide (d.probe < i)) - z) / 2,
      (d.cost (fun i => decide (i < d.probe)) - z) / 2)
  else none

/-- The side orders of all graphs of order `n` without a counterterm at the external vertex. -/
private def ordinaryProfiles (n : ℕ) : List SideOrders :=
  (List.range (2*n+2)).flatMap fun k =>
    (OpenCatalogue.readings (2*n+1) k).filterMap (ordinaryProfile? ∘ readingData)

/-- The side orders of a graph from its numerical data. -/
private theorem ordinaryProfile_sample (e : CatalogueEntry 1) :
    ordinaryProfile? (sampleData e) =
      if externalOrder e == 1 && decide (0 < crossingPhotons e) then some (entryOrders e) else none
          := by
  have ⟨hp, hl, hr⟩ := costs_data e
  have hprobe : (sampleData e).probe = externalPosition e := rfl
  simp only [ordinaryProfile?, hprobe, hp, hl, hr, crossings_data, entryOrders]

/-- To select from a list and then apply a function is a `filterMap`. -/
private theorem map_filtered {α β : Type} (rows : List α) (keep : α → Bool) (f : α → β) :
    (rows.filter keep).map f = rows.filterMap (fun row => if keep row then some (f row) else none)
        := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    cases h : keep a <;> simp [h, ih]

/-- The list from the numerical data is the list of the side orders of the graphs in `coreEntries
n`. -/
private theorem ordinary_profiles (n : ℕ) : (coreEntries n).map entryOrders = ordinaryProfiles n :=
    by
  rw [coreEntries, vertexCatalogue, ordinaryProfiles, List.filter_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro k _
  rw [map_filtered, ← OpenCatalogue.map_reading_entries, List.filterMap_map, List.filterMap_map]
  apply List.filterMap_congr
  intro r _
  exact (ordinaryProfile_sample (⟨k, r.kinds, r.rep, r.grad⟩ : CatalogueEntry 1)).symm.trans
    (congrArg ordinaryProfile? (sampleData_reading _))

/-- The side orders of the graphs in `coreEntries n` with their multiplicities, for the orders one
to three. -/
private def multiplicities : ℕ → List (SideOrders × ℕ)
  | 1 => [((1,0,0),1)]
  | 2 => [((1,0,1),4), ((1,1,0),4), ((2,0,0),2)]
  | 3 => [((1,0,2),26), ((1,1,1),16), ((1,2,0),26),
      ((2,0,1),18), ((2,1,0),18), ((3,0,0),6)]
  | _ => []

/-- A list from its members and their multiplicities. -/
private def expandMultiplicities (groups : List (SideOrders × ℕ)) : List SideOrders :=
  groups.flatMap fun (p, m) => List.replicate m p

/-- The numbers at order one. -/
private theorem profiles_one :
    (ordinaryProfiles 1).Perm (expandMultiplicities (multiplicities 1)) := by
  decide +kernel

/-- The numbers at order two. -/
private theorem profiles_two :
    (ordinaryProfiles 2).Perm (expandMultiplicities (multiplicities 2)) := by
  decide +kernel

/-- The numbers at order three. -/
private theorem profiles_three :
    (ordinaryProfiles 3).Perm (expandMultiplicities (multiplicities 3)) := by
  decide +kernel

/-- The table lists the side orders of all these graphs, up to the order in the list. -/
private theorem multiplicities_perm {n : ℕ} (hn : 1 ≤ n) (h3 : n ≤ 3) :
    ((coreEntries n).map entryOrders).Perm (expandMultiplicities (multiplicities n)) := by
  rw [ordinary_profiles]
  interval_cases n
  · exact profiles_one
  · exact profiles_two
  · exact profiles_three

/-- A sum over the graphs of order `n`, with multiplicities. -/
private def sumByMultiplicity (n : ℕ) (f : SideOrders → ℕ) : ℕ :=
  ((multiplicities n).map fun (p, m) => m * f p).sum

/-- Each group contributes its multiplicity times the common value of its entries. -/
private theorem sum_expanded (groups : List (SideOrders × ℕ)) (f : SideOrders → ℕ) :
    ((expandMultiplicities groups).map f).sum =
      (groups.map fun (p, m) => m * f p).sum := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
    rcases group with ⟨p, m⟩
    simp [expandMultiplicities,
      show ((groups.flatMap fun (p, m) => List.replicate m p).map f).sum =
        (groups.map fun (p, m) => m * f p).sum from ih]

/-- A sum over these graphs of a function of the side orders is a sum over the table. -/
private theorem sum_ordinary {n : ℕ} (hn : 1 ≤ n) (h3 : n ≤ 3) (f : SideOrders → ℕ) :
    ((coreEntries n).map fun e => f (entryOrders e)).sum = sumByMultiplicity n f := by
  change ((coreEntries n).map (f ∘ entryOrders)).sum = _
  rw [← List.map_map, ((multiplicities_perm hn h3).map f).sum_eq, sum_expanded]
  rfl

/-- The number of ways to complete a product. -/
private def tailCount (s : SetIndex) : ℕ → ℕ → SideOrders → ℕ
  | _, 0, p => if SideOrders.sort p == setType s then 1 else 0
  | 0, _+1, _ => 0
  | fuel+1, n+1, p => ((List.range (n+1)).map fun i =>
      sumByMultiplicity (i+1) fun q => tailCount s fuel (n-i) (p+q)).sum

/-- A tail entry contributes the count of completions of the extended prefix. -/
private theorem tails_count (s : SetIndex) (fuel n : ℕ) (hn : n ≤ 3) (p : SideOrders) :
    (chargeLists fuel n).countP (fun l => SideOrders.sort (p +
        (l.map fun b => entryOrders b.2).sum) == setType s) =
      tailCount s fuel n p := by
  induction fuel generalizing n p with
  | zero =>
    cases n <;> simp [chargeLists, tailCount, List.countP_cons]
  | succ fuel ih =>
    cases n with
    | zero => simp [chargeLists, tailCount, List.countP_cons]
    | succ n =>
      simp only [chargeLists, tailCount, List.countP_flatMap]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [← sum_ordinary (n := i+1) (by omega) (by omega)]
      simp only [Function.comp_apply, List.countP_flatMap]
      congr 1
      apply List.map_congr_left
      intro e _
      simpa only [List.countP_map, Function.comp_def, List.map_cons, List.sum_cons, add_assoc] using
        ih (n-i) (by omega) (p + entryOrders e)

/-- The number of products of a set, from the multiplicities. -/
private def extraCount (s : SetIndex) : ℕ :=
  ((List.range 3).map fun i => sumByMultiplicity (i+1) (tailCount s 3 (3-i))).sum

/-- The number of products of a set is the one computed from the multiplicities. -/
private theorem products_count (s : SetIndex) : (setProducts s).length = extraCount s := by
  simp only [setProducts, ← List.countP_eq_length_filter, chargeProducts, extraCount,
      List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [← sum_ordinary (n := i+1) (by omega) (by omega)]
  simp only [Function.comp_apply, List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro e _
  simpa only [List.countP_map, Function.comp_def, EntryProduct.orders] using
    tails_count s 3 (3-i) (by omega) (entryOrders e)

/-- The number of products of the set `s`. -/
theorem setProducts_length : ∀ s, SetProductsLength s := by
  intro s
  unfold SetProductsLength
  rw [products_count]
  fin_cases s <;> decide +kernel

end

end QED.FourLoop.GroupV.Link
