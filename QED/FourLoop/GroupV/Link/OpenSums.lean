/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Entries

/-!
# The sums over the open graphs are the sums over the catalogues
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.Graded QED.TwoLoop.Relabel
open QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Source (Entry)
open QED.TwoLoop.PauliZero (restMomentum)
open scoped BigOperators Classical QED.TwoLoop.Enumeration

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- Renaming internal vertices preserves membership in the external fermion cycle. -/
private theorem selfOpen_relabel {N : ℕ} {κ κ' : Fin N → Wick.VertexKind}
    (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 0 κ) :
    IsOpenSelfEnergy (relabelK π hκ C) ↔ IsOpenSelfEnergy C := by
  constructor
  · intro h t
    obtain ⟨v, hv, hs⟩ := h (π t)
    obtain ⟨w, rfl⟩ := (fvMap π hκ).surjective v
    exact ⟨w, π.injective hv, (sameCycle_relabelK_iff π hκ C (.inl 0) (.inr w)).mpr hs⟩
  · intro h t
    obtain ⟨u, rfl⟩ := π.surjective t
    obtain ⟨v, hv, hs⟩ := h u
    exact ⟨fvMap π hκ v, congrArg π hv,
      (sameCycle_relabelK_iff π hκ C (.inl 0) (.inr v)).mp hs⟩

/-- The signs from the vertices and the single fermion cycle cancel. -/
private theorem sign_of_selfOpen {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 0 κ} (hi : IsOnePI C) (ho : IsOpenSelfEnergy C) : fermionSign C = 1 := by
  have hcycle (x : Fin 1 ⊕ Wick.FermionVertex κ) : C.1.1.SameCycle (.inl 0) x := by
    rcases x with i | v
    · rw [Subsingleton.elim i 0]
    · obtain ⟨w, hw, hs⟩ := ho v.val
      rw [show w = v from Subtype.ext hw] at hs
      exact hs
  have hmove : C.1.1 (.inl 0) ≠ .inl 0 := hi.1.1 0 0
  have hc : C.1.1.IsCycle := ⟨.inl 0, hmove, fun x _ => hcycle x⟩
  have hsupport : C.1.1.support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact fun hx => hmove ((hcycle x).apply_eq_self_iff.mpr hx)
  have hcard : C.1.1.support.card = 1 + Fintype.card (Wick.FermionVertex κ) := by
    rw [hsupport, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  have hsign : (Equiv.Perm.sign C.1.1 : ℤ) =
      -((-1 : ℤ) ^ (1 + Fintype.card (Wick.FermionVertex κ))) := by
    simpa only [hcard, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun s : ℤˣ => (s : ℤ)) hc.sign
  rw [fermionSign, hsign, pow_add]
  simp only [pow_one, neg_mul, neg_neg, one_mul]
  rw [← pow_add, ← Nat.two_mul, pow_mul, neg_one_sq, one_pow]

/-- The counterterm of the first order, as a representative. -/
private def firstTree : Orbit.Sample 1 0 1 := ⟨oneVertex .fermionCt, selfEnergyTree, 0⟩

/-- The self-energy graph with one photon, as a representative. -/
private def firstLoop : Orbit.Sample 1 0 2 := ⟨gauge2, selfEnergyLoop 0 1, 0⟩

/-- A representative as an entry of the catalogue. -/
private def asSample {N : ℕ} (r : Orbit.Sample 1 0 N) : CatalogueEntry 0 :=
  ⟨N, r.kinds, r.rep, r.grad⟩

private theorem firstTree_onePI : IsOnePI firstTree.rep :=
  (isOnePI_iff_eq_selfEnergyTree _).mpr rfl

private theorem firstLoop_onePI : IsOnePI firstLoop.rep :=
  (isSelfEnergyLoop_selfEnergyLoop 0 1 (by decide)).isOnePI

/-- The single-vertex representative passes the open-line test. -/
private theorem firstTree_open : IsOpenSelfEnergy firstTree.rep := by
  intro t
  refine ⟨ctFv, Subsingleton.elim _ _, ?_⟩
  exact ⟨1, by decide⟩

/-- The open-line test holds for the two vertices of the canonical loop. -/
private theorem firstLoop_open : IsOpenSelfEnergy firstLoop.rep := by
  intro t
  refine ⟨fv2 t, rfl, ?_⟩
  fin_cases t
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

/-- Swapping vertex labels interchanges the two orientations of the named loop. -/
private theorem firstLoop_swap :
    relabelK (Equiv.swap (0 : Fin 2) 1) (fun _ => rfl) firstLoop.rep = selfEnergyLoop 1 0 := by
  decide +kernel

/-- The two possible labelings exhaust the 1PI contractions with two gauge vertices. -/
private theorem firstLoop_cases (C : Contraction 1 0 gauge2) (hC : IsOnePI C) :
    C = selfEnergyLoop 0 1 ∨ C = selfEnergyLoop 1 0 := by
  obtain ⟨a, b, h⟩ := (isOnePI_iff_exists_isSelfEnergyLoop C).mp hC
  have hab := h.ne
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
  · exact Or.inl (h.ext (isSelfEnergyLoop_selfEnergyLoop 0 1 (by decide)))
  · exact Or.inr (h.ext (isSelfEnergyLoop_selfEnergyLoop 1 0 (by decide)))

/-- Filtering the labelled list gives a singleton when exactly one contraction passes the tests. -/
private theorem small_singleton {N : ℕ} {k : Wick.VertexKind}
    (R : Contraction 1 0 (fun _ : Fin N => k))
    (h : ∀ C : Contraction 1 0 (fun _ : Fin N => k),
      (IsOnePI C ∧ IsOpenSelfEnergy C ∧ (CatalogueEntry.lineOrder ⟨N, (fun _ => k), C, 0⟩) =
        (List.finRange N).reverse) ↔ C = R) :
    firstRows N k = [⟨N, (fun _ => k), R, 0⟩] := by
  unfold firstRows
  rw [List.filter_map]
  let f (C : Contraction 1 0 (fun _ : Fin N => k)) : CatalogueEntry 0 := ⟨N, (fun _ => k), C, 0⟩
  change List.map f _ = List.map f [R]
  apply congrArg (List.map f)
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (by simp)).mpr
  intro C
  simpa only [List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_singleton,
    Function.comp_apply, decide_eq_true_eq] using h C

/-- The reverse traversal test keeps the counterterm and one labeling of the photon loop. -/
private theorem first_samples : selfEnergyCatalogue 1 = [asSample firstTree, asSample firstLoop] :=
    by
  have ht : (asSample firstTree).lineOrder = (List.finRange 1).reverse := rfl
  have hl : (asSample firstLoop).lineOrder = (List.finRange 2).reverse := rfl
  have hr : (CatalogueEntry.lineOrder ⟨2, gauge2, selfEnergyLoop 1 0, 0⟩) ≠
      (List.finRange 2).reverse := by decide
  have hTree : firstRows 1 .fermionCt = [asSample firstTree] := by
    apply small_singleton selfEnergyTree
    intro C
    constructor
    · exact fun h => (isOnePI_iff_eq_selfEnergyTree C).mp h.1
    · rintro rfl
      exact ⟨firstTree_onePI, firstTree_open, ht⟩
  have hLoop : firstRows 2 .gauge = [asSample firstLoop] := by
    apply small_singleton (selfEnergyLoop 0 1)
    intro C
    constructor
    · intro h
      exact (firstLoop_cases C h.1).resolve_right (fun he => hr (he ▸ h.2.2))
    · rintro rfl
      exact ⟨firstLoop_onePI, firstLoop_open, hl⟩
  change firstRows 1 .fermionCt ++ firstRows 2 .gauge = _
  rw [hTree, hLoop]
  rfl

/-- The self-energy graphs with `N` vertices of the kind `k` at the first order. -/
private def firstRows_aux : (N : ℕ) → List (Orbit.Sample 1 0 N)
  | 1 => [firstTree]
  | 2 => [firstLoop]
  | _ => []

/-- With one representative at each occupied size, the first-order catalogue is distinct. -/
private def firstCatalogue : Orbit.ListAt 1 0 2 where
  rows := firstRows_aux
  valid := by
    rintro (_ | _ | _ | N) r hr <;> simp only [firstRows_aux, List.not_mem_nil,
        List.mem_singleton] at hr
    · subst r
      exact ⟨firstTree_onePI, by decide, fun _ => Nat.zero_le _⟩
    · subst r
      exact ⟨firstLoop_onePI, by decide, fun _ => Nat.zero_le _⟩
  distinct := by rintro (_ | _ | _ | N) <;> simp [firstRows_aux]

/-- Both first-order representatives lie on the open line. -/
private theorem firstRows_open {N : ℕ} (r : Orbit.Sample 1 0 N) (hr : r ∈ firstCatalogue.rows N) :
    IsOpenSelfEnergy r.rep := by
  change r ∈ firstRows_aux N at hr
  obtain _ | _ | _ | N := N <;> simp only [firstRows_aux, List.not_mem_nil,
      List.mem_singleton] at hr
  · subst r
    exact firstTree_open
  · subst r
    exact firstLoop_open

/-- Relabelings of a valid open-line catalogue are 1PI and on the open line. -/
private theorem selected_is_open {K N : ℕ} {κ : Fin N → Wick.VertexKind}
    (T : Orbit.ListAt 1 0 K)
    (hopen : ∀ {N} (r : Orbit.Sample 1 0 N), r ∈ T.rows N → IsOpenSelfEnergy r.rep)
    {C : Contraction 1 0 κ} {g : Grading κ} (h : T.selected C g) : IsOnePI C ∧
        IsOpenSelfEnergy C := by
  obtain ⟨r, hr, π, hκ, rfl, rfl⟩ := h
  exact ⟨(isOnePI_relabelK_iff π hκ r.rep).mpr (T.valid r hr).1,
    (selfOpen_relabel π hκ r.rep).mpr (hopen r hr)⟩

/-- The order-two selection comprises the tree and the two labelings of the photon loop. -/
private theorem first_selected {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 0 κ) (g : Grading κ) (hg : gradedOrder κ g = 2) :
    firstCatalogue.selected C g ↔ IsOnePI C ∧ IsOpenSelfEnergy C := by
  refine ⟨selected_is_open firstCatalogue firstRows_open, ?_⟩
  rintro ⟨hi, _⟩
  have hg0 := GradedProof.eq_zero_of_gradedOrder_le_three (g := g) (by omega)
  subst g
  rw [GradedProof.gradedOrder_zero] at hg
  have hsize := QED.ChainProof.Quick.le_sum_order κ
  obtain rfl | rfl | rfl : N = 0 ∨ N = 1 ∨ N = 2 := by omega
  · exact (not_isOnePI_of_fin_zero_left C hi).elim
  · have hk : κ 0 = .fermionCt := by
      rcases GradedProof.gauge_or_fermionCt_of_selfEnergy hg C hi 0 with h | h
      · simp [h, Wick.VertexKind.order] at hg
      · exact h
    have hκ := (eq_oneVertex κ).trans (congrArg oneVertex hk)
    subst κ
    have hC := (isOnePI_iff_eq_selfEnergyTree C).mp hi
    exact ⟨firstTree, by simp [firstCatalogue, firstRows_aux],
      (identifies firstTree_onePI hi).mp (by rw [hC]; rfl)⟩
  · obtain rfl := eq_gauge2_of_sum_order_le hg.le
    have hm : firstLoop ∈ firstCatalogue.rows 2 := by simp [firstCatalogue, firstRows_aux]
    rcases firstLoop_cases C hi with hC | hC
    · exact ⟨firstLoop, hm, (identifies firstLoop_onePI hi).mp (by rw [hC]; rfl)⟩
    · exact ⟨firstLoop, hm, Equiv.swap 0 1, fun _ => rfl, hC.trans firstLoop_swap.symm, rfl⟩

/-- Restricting the source table to the open line preserves validity and distinctness. -/
private def openTable {K : ℕ} (T : Campaign.Source.Table 1 0 K) : Orbit.ListAt 1 0 K where
  rows N := ((T.rows N).filter fun r => decide (IsOpenSelfEnergy r.rep)).map Entry.sample
  valid := by
    intro N r hr
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨e.irreducible, e.degree, e.grades⟩
  distinct N := by
    rw [List.map_map]
    exact (T.checked N).sublist ((List.filter_sublist ..).map _)

/-- Every row kept from the source table has all vertices on the open line. -/
private theorem openTable_open {K N : ℕ} (T : Campaign.Source.Table 1 0 K)
    (r : Orbit.Sample 1 0 N) (hr : r ∈ (openTable T).rows N) : IsOpenSelfEnergy r.rep := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  exact of_decide_eq_true (List.mem_filter.mp he).2

/-- Completeness of the source table descends to the relabeling-invariant open-line filter. -/
private theorem openTable_selected {K N : ℕ} {κ : Fin N → Wick.VertexKind}
    (T : Campaign.Source.Table 1 0 K) (ht : T.Complete)
    (C : Contraction 1 0 κ) (g : Grading κ) (hg : gradedOrder κ g = K) :
    (openTable T).selected C g ↔ IsOnePI C ∧ IsOpenSelfEnergy C := by
  refine ⟨selected_is_open (openTable T) (openTable_open T), ?_⟩
  rintro ⟨hi, ho⟩
  obtain ⟨e, he, heq⟩ := List.mem_map.mp (ht C g hi hg).2
  obtain ⟨π, hκ, hC, hg'⟩ := (identifies e.irreducible hi).mp heq
  rw [hC] at ho
  have he' : IsOpenSelfEnergy e.rep := (selfOpen_relabel π hκ e.rep).mp ho
  exact ⟨e.sample, List.mem_map_of_mem (List.mem_filter.mpr ⟨he, decide_eq_true he'⟩),
    π, hκ, hC, hg'⟩

/-- All members of a table as entries of the catalogue. -/
private def orbitSamples {K : ℕ} (T : Orbit.ListAt 1 0 K) : List (CatalogueEntry 0) :=
  (List.range (K + 1)).flatMap fun N => (T.rows N).map asSample

/-- At the first order the two nonempty rows are exactly the `small` samples. -/
private theorem firstCatalogue_samples : orbitSamples firstCatalogue = selfEnergyCatalogue 1 := by
  rw [first_samples]
  rfl

/-- The table and orbit catalogue list the same filtered rows in the same order. -/
private theorem openTable_samples {K : ℕ} (T : Campaign.Source.Table 1 0 K) :
    orbitSamples (openTable T) = openRows T := by
  simp only [orbitSamples, openTable, openRows, List.map_map]
  rfl

/-- Summing the flattened rows agrees with summing separately at each vertex count. -/
private theorem sum_range_flatMap {α : Type} (f : ℕ → List α) (a : α → ℂ) (k : ℕ) :
    (∑ n ∈ Finset.range k, ((f n).map a).sum) = (((List.range k).flatMap f).map a).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, ih]

/-- Orbit summation removes the factorial, and the open-line signs are all positive. -/
private theorem selectedPart_orbitSamples {K : ℕ} (T : Orbit.ListAt 1 0 K)
    (hopen : ∀ {N} (r : Orbit.Sample 1 0 N), r ∈ T.rows N → IsOpenSelfEnergy r.rep)
    (hsel : ∀ {N} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ) (g : Grading κ),
      gradedOrder κ g = K → (T.selected C g ↔ IsOnePI C ∧ IsOpenSelfEnergy C))
    (Q : Params) (Φ : Lepton.Flavors Fields) (D : Ct) (p : Momentum) (i j : Fin 4) :
    selectedPart Q Φ D 1 0 (fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C) K ![p] ![p] ![] ![i] ![j]
        ![] =
      ((orbitSamples T).map fun s =>
        Graded.contractionValue Q Φ D s.C s.g ![p] ![p] ![] ![i] ![j] ![]).sum := by
  have hpart : selectedPart Q Φ D 1 0 (fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C) K
      ![p] ![p] ![] ![i] ![j] ![] = selectedPart Q Φ D 1 0 T.selected K
      ![p] ![p] ![] ![i] ![j] ![] := by
    unfold selectedPart
    refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
      Finset.sum_congr rfl fun g hg => ?_)
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hsel C g (Finset.mem_filter.mp hg).2).symm
  rw [hpart, T.formula Q Φ D ![p] ![p] ![] (by simp), orbitSamples, ← sum_range_flatMap]
  refine Finset.sum_congr rfl fun N _ => congrArg List.sum ?_
  rw [List.map_map]
  exact List.map_inj_left.mpr fun r hr => by
    simp only [sign_of_selfOpen (T.valid r hr).1 (hopen r hr), Int.cast_one, one_mul]
    rfl

/-- The rest-spin trace distributes over a finite list of matrices. -/
private theorem selfTrace_list_sum (L : List (Matrix (Fin 4) (Fin 4) ℂ)) :
    restTrace L.sum = (L.map restTrace).sum := by
  induction L with
  | nil => simp [restTrace]
  | cons A L ih =>
    simp only [List.sum_cons, List.map_cons, ← ih, restTrace, Matrix.mul_add, Matrix.trace_add,
      add_div]

/-- The component formula for a catalogue yields the self-energy after taking the spin trace. -/
private theorem selfFamily_orbitSamples {n : ℕ} (T : Orbit.ListAt 1 0 (2 * n))
    (hopen : ∀ {N} (r : Orbit.Sample 1 0 N), r ∈ T.rows N → IsOpenSelfEnergy r.rep)
    (hsel : ∀ {N} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ) (g : Grading κ),
      gradedOrder κ g = 2 * n → (T.selected C g ↔ IsOnePI C ∧ IsOpenSelfEnergy C))
    (P : Params) (D : Ct) (z ε : ℝ) :
    openSelfEnergy P D n z ε = ((orbitSamples T).map (fun s => entrySelfEnergy P D s z ε)).sum := by
  let p := restMomentum (P.m * z)
  let a (s : CatalogueEntry 0) (i j : Fin 4) : ℂ :=
    Graded.contractionValue {P with ε} (flavors P) D s.C s.g ![p] ![p] ![] ![i] ![j] ![]
  let M (s : CatalogueEntry 0) : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => (1 / Complex.I) * a s i j
  have hsum (L : List (CatalogueEntry 0)) (i j : Fin 4) :
      (L.map M).sum i j = (1 / Complex.I) * (L.map fun s => a s i j).sum := by
    induction L with
    | nil => simp
    | cons s L ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.add_apply, ih, M, Matrix.of_apply, mul_add]
  have hmatrix : selfEnergySelPart {P with ε} (flavors P) D
      (fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C) electron n p = ((orbitSamples T).map M).sum := by
    ext i j
    rw [hsum]
    exact congrArg ((1 / Complex.I) * ·)
      (selectedPart_orbitSamples T hopen hsel {P with ε} (flavors P) D p i j)
  unfold openSelfEnergy
  change restTrace (selfEnergySelPart {P with ε} (flavors P) D
    (fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C) electron n p) = _
  rw [hmatrix, selfTrace_list_sum, List.map_map]
  rfl

/-- A complete self-energy table gives the sum over its open-line rows. -/
private theorem selfFamily_table {n : ℕ} (T : Campaign.Source.Table 1 0 (2 * n))
    (ht : T.Complete) (P : Params) (D : Ct) (z ε : ℝ) :
    openSelfEnergy P D n z ε = ((openRows T).map (fun s => entrySelfEnergy P D s z ε)).sum := by
  rw [← openTable_samples]
  exact selfFamily_orbitSamples (openTable T) (openTable_open T)
    (fun C g hg => openTable_selected T ht C g hg) P D z ε

/-- The sum of all open self-energy graphs is the sum over the catalogue. -/
theorem openSelfEnergy_eq_sum : OpenSelfEnergyEqSum := by
  intro P D _ n h₁ h₂ z ε _
  obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  · rw [← firstCatalogue_samples]
    exact selfFamily_orbitSamples (n := 1) firstCatalogue firstRows_open
      (fun C g hg => first_selected C g hg) P D z ε
  · exact selfFamily_table (n := 2) Campaign.Source.SigmaTwo.table
      Campaign.Source.SigmaTwo.complete P D z ε
  · exact selfFamily_table (n := 3) Campaign.Source.Sigma.table
      Campaign.Source.Sigma.complete P D z ε

/-- Evaluate the sum of vertex entries at fixed regulator, momenta, and indices. -/
private theorem vertexEntry_sum_apply (P : Params) (D : Ct) (L : List (CatalogueEntry 1))
    (ε : ℝ) (p' p : Fin 4 → ℝ) (μ i j : Fin 4) :
    (L.map (entryVertex P D)).sum ε p' p μ i j =
      (L.map fun r => entryVertex P D r ε p' p μ i j).sum := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, Matrix.add_apply, ih]

/-- The sum of all open vertex graphs is the sum over the catalogue. -/
theorem openVertex_eq_sum : OpenVertexEqSum := by
  intro P D _ n _ _
  funext ε p' p μ
  ext i j
  unfold openVertex
  rw [OpenCatalogue.vertex (K := 2 * n + 1) (by omega)]
  simp only [Matrix.of_apply]
  rw [vertexEntry_sum_apply, vertexCatalogue, ← sum_range_flatMap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  simp only [List.map_map, Function.comp_def, entryVertex, Matrix.of_apply, List.sum_map_mul_left]

end

end QED.FourLoop.GroupV.Link
