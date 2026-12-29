/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ClosingRanges

/-!
# Joined Ranges

Construction of a file join from checked ranges of matching closing rows.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.GroupV.Relations

/-- An index belongs to the source interval of a matching range. -/
private def source {ι κ : Type} (r : Rg ι κ) (i : ι) (c : ℕ) : Prop :=
  r.i = i ∧ r.a ≤ c ∧ c < r.a + r.len

/-- An index belongs to the target interval of a matching range. -/
private def target {ι κ : Type} (r : Rg ι κ) (x : κ) (c : ℕ) : Prop :=
  r.x = x ∧ r.b ≤ c ∧ c < r.b + r.len

/-- Two ranges are disjoint within each common source or target file. -/
private def separated {ι κ : Type} (r s : Rg ι κ) : Prop :=
  (r.i ≠ s.i ∨ r.a + r.len ≤ s.a ∨ s.a + s.len ≤ r.a) ∧
  (r.x ≠ s.x ∨ r.b + r.len ≤ s.b ∨ s.b + s.len ≤ r.b)

private theorem source_disjoint {ι κ : Type} {r s : Rg ι κ} {i : ι} {c : ℕ}
    (h : separated r s) (hr : source r i c) (hs : source s i c) : False := by
  rcases hr with ⟨hri, hra, hrc⟩
  rcases hs with ⟨hsi, hsa, hsc⟩
  rcases h.1 with hne | hab | hba
  · exact hne (hri.trans hsi.symm)
  · omega
  · omega

private theorem target_disjoint {ι κ : Type} {r s : Rg ι κ} {x : κ} {c : ℕ}
    (h : separated r s) (hr : target r x c) (hs : target s x c) : False := by
  rcases hr with ⟨hrx, hrb, hrc⟩
  rcases hs with ⟨hsx, hsb, hsc⟩
  rcases h.2 with hne | hab | hba
  · exact hne (hrx.trans hsx.symm)
  · omega
  · omega

private theorem unique_range {α : Type} {D : α → α → Prop} {P : α → Prop}
    {L : List α} (h : L.Pairwise D) (disjoint : ∀ {r s}, D r s → P r → P s → False)
    {r s : α} (hr : r ∈ L) (hs : s ∈ L) (hpr : P r) (hps : P s) : r = s := by
  induction L with
  | nil => simp at hr
  | cons t L ih =>
    obtain ⟨ht, hL⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hr with hre | hrTail
    · rcases List.mem_cons.mp hs with hse | hsTail
      · exact hre.trans hse.symm
      · exact (disjoint (ht s hsTail) (hre ▸ hpr) hps).elim
    · rcases List.mem_cons.mp hs with hse | hsTail
      · exact (disjoint (ht r hrTail) (hse ▸ hps) hpr).elim
      · exact ih hL hrTail hsTail

/-- The source indices covered by one range for a given file. -/
private def sourceCells {ι κ : Type} [DecidableEq ι] (i : ι) (r : Rg ι κ) : Finset ℕ :=
  if r.i = i then Ico r.a (r.a + r.len) else ∅

/-- The source indices covered by a list of ranges for a given file. -/
private def sourceUnion {ι κ : Type} [DecidableEq ι] (i : ι) (L : List (Rg ι κ)) :
    Finset ℕ :=
  L.foldr (fun r rest => sourceCells i r ∪ rest) ∅

private theorem mem_sourceCells {ι κ : Type} [DecidableEq ι] {i : ι} {r : Rg ι κ}
    {c : ℕ} : c ∈ sourceCells i r ↔ source r i c := by
  by_cases h : r.i = i <;> simp [sourceCells, source, h]

private theorem mem_sourceUnion {ι κ : Type} [DecidableEq ι] {i : ι} {L : List (Rg ι κ)}
    {c : ℕ} : c ∈ sourceUnion i L ↔ ∃ r ∈ L, source r i c := by
  induction L with
  | nil => simp [sourceUnion]
  | cons r L ih =>
    change c ∈ sourceCells i r ∪ sourceUnion i L ↔ _
    rw [mem_union, mem_sourceCells, ih]
    simp [List.mem_cons, or_and_right, exists_or]

private theorem card_sourceUnion {ι κ : Type} [DecidableEq ι] {i : ι} {L : List (Rg ι κ)}
    (h : L.Pairwise separated) :
    (sourceUnion i L).card = ((L.filter fun r => r.i == i).map Rg.len).sum := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    obtain ⟨hr, hL⟩ := List.pairwise_cons.mp h
    have hd : Disjoint (sourceCells i r) (sourceUnion i L) := by
      refine Finset.disjoint_left.mpr fun c hc hc' => ?_
      obtain ⟨s, hs, hsc⟩ := mem_sourceUnion.mp hc'
      exact source_disjoint (hr s hs) (mem_sourceCells.mp hc) hsc
    change (sourceCells i r ∪ sourceUnion i L).card = _
    rw [Finset.card_union_of_disjoint hd, ih hL]
    by_cases he : r.i = i <;> simp [sourceCells, he]

private theorem cover_source {nF nJ : ℕ} {L : List (Rg (Fin nF) (Fin nJ))}
    {ea eb : Fin nF → ℕ}
    (hBounds : ∀ r ∈ L, ea r.i ≤ r.a ∧ r.a + r.len ≤ eb r.i)
    (hSum : ∀ i, ((L.filter fun r => r.i == i).map Rg.len).sum = eb i - ea i)
    (hPair : L.Pairwise separated) {i : Fin nF} {c : ℕ}
    (ha : ea i ≤ c) (hb : c < eb i) : ∃ r ∈ L, source r i c := by
  have hsub : sourceUnion i L ⊆ Ico (ea i) (eb i) := by
    intro d hd
    obtain ⟨r, hr, he, hda, hdb⟩ := mem_sourceUnion.mp hd
    obtain ⟨ha', hb'⟩ := hBounds r hr
    subst i
    exact mem_Ico.mpr ⟨ha'.trans hda, hdb.trans_le hb'⟩
  have hcard : (sourceUnion i L).card = (Ico (ea i) (eb i)).card := by
    rw [card_sourceUnion hPair, hSum i, Nat.card_Ico]
  have he := eq_of_subset_of_card_le hsub hcard.ge
  have hc : c ∈ Ico (ea i) (eb i) := mem_Ico.mpr ⟨ha, hb⟩
  rw [← he] at hc
  exact mem_sourceUnion.mp hc

/-- Transports a source index to the corresponding target file and index. -/
private def place {ι κ : Type} (r : Rg ι κ) (c : ℕ) : κ × ℕ :=
  (r.x, r.b + (c - r.a))

private theorem place_target {ι κ : Type} {r : Rg ι κ} {i : ι} {c : ℕ}
    (hr : source r i c) : target r (place r c).1 (place r c).2 := by
  rcases hr with ⟨_, ha, hb⟩
  simp only [target, place, true_and]
  omega

/-- Checked matching ranges determine a join and its remaining closing rows. -/
theorem joined_ranges {nF nJ : ℕ} {F : Fin nF → File} {J : Fin nJ → File}
    {L : List (Rg (Fin nF) (Fin nJ))} {ea eb : Fin nF → ℕ} (hL : rgOk L ea eb = true)
    (hF : ∀ i, ∀ c < NC, (F i).labs c ≠ [] → ea i ≤ c ∧ c < eb i) (hJ : ∀ x, (J x).Good)
    (hJ2 : ∀ x, ∀ c < NC, ∀ y, (J x).info c = some y → ∃ Ls, y = .close Ls)
    (hS : ∀ r ∈ L, SameR (F r.i) (J r.x) r.a r.b 0 r.len) (h0 : 0 < nJ) :
    ∃ φ : Fin nF → ℕ → Fin nJ × ℕ, Joined F J φ (restR L) := by
  classical
  simp only [rgOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL
  obtain ⟨⟨hBounds, hSum⟩, hPair⟩ := hL
  have hCoverage {i : Fin nF} {c : ℕ} (hc : c < NC) (hne : (F i).labs c ≠ []) :
      ∃ r ∈ L, source r i c := by
    obtain ⟨ha, hb⟩ := hF i c hc hne
    exact cover_source (fun r hr => (hBounds r hr).2)
      (fun i => hSum i (List.mem_finRange i)) hPair ha hb
  let φ (i : Fin nF) (c : ℕ) : Fin nJ × ℕ :=
    if h : ∃ r ∈ L, source r i c then place (Classical.choose h) c
    else (⟨0, h0⟩, 0)
  have hplace {r : Rg (Fin nF) (Fin nJ)} {i : Fin nF} {c : ℕ}
      (hr : r ∈ L) (hsrc : source r i c) : φ i c = place r c := by
    have hex : ∃ r ∈ L, source r i c := ⟨r, hr, hsrc⟩
    have hs := Classical.choose_spec hex
    have he := unique_range hPair source_disjoint hs.1 hr hs.2 hsrc
    change (if h : ∃ r ∈ L, source r i c then place (Classical.choose h) c else _) = _
    rw [dite_eq_left hex, he]
  refine ⟨φ, hJ, hJ2, ?_, ?_, ?_, ?_⟩
  · intro i c hc hne
    obtain ⟨r, hr, hs⟩ := hCoverage hc hne
    rw [hplace hr hs]
    rcases hs with ⟨rfl, ha, hb⟩
    have hsum : r.a + (c - r.a) = c := by omega
    simpa only [place, hsum] using (hS r hr (c - r.a) (Nat.zero_le _) (by omega)).1
  · intro i c hc i' c' hc' hne hne' he
    obtain ⟨r, hr, hs⟩ := hCoverage hc hne
    obtain ⟨r', hr', hs'⟩ := hCoverage hc' hne'
    rw [hplace hr hs, hplace hr' hs'] at he
    have ht := place_target hs
    have ht' := place_target hs'
    rw [← he] at ht'
    have er := unique_range hPair target_disjoint hr hr' ht ht'
    subst r'
    rcases hs with ⟨hi, ha, hb⟩
    rcases hs' with ⟨hi', ha', hb'⟩
    have ed := congrArg Prod.snd he
    change r.b + (c - r.a) = r.b + (c' - r.a) at ed
    exact ⟨hi.symm.trans hi', by omega⟩
  · intro x d hd
    have hmem : (x, d) ∈ restR L ↔ ∀ r ∈ L, ¬ target r x d := by
      simp [restR, target, hd]
    rw [hmem]
    constructor
    · intro hRest i c hc hne he
      obtain ⟨r, hr, hs⟩ := hCoverage hc hne
      rw [hplace hr hs] at he
      have ht := place_target hs
      rw [he] at ht
      exact hRest r hr ht
    · intro hRest r hr ht
      rcases ht with ⟨rfl, hb, hd'⟩
      let j := d - r.b
      have hj : j < r.len := by dsimp [j]; omega
      have hc : r.a + j < NC := by
        have hbound : r.a + r.len ≤ NC := (hBounds r hr).1.1.1
        omega
      have hs : source r r.i (r.a + j) := ⟨rfl, by omega, by omega⟩
      apply hRest r.i (r.a + j) hc (hS r hr j (Nat.zero_le _) hj).2
      rw [hplace hr hs]
      have hIndex : r.b + (r.a + j - r.a) = d := by dsimp [j]; omega
      rw [place, hIndex]
  · intro x hx
    exact mem_range.mp (mem_product.mp (mem_filter.mp hx).1).2

end QED.FourLoop.GroupV.Relations
