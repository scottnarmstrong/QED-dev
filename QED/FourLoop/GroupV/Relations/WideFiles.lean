/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.WideCancellation
public import QED.FourLoop.GroupV.Relations.FileAssembly
public import QED.FourLoop.GroupV.Relations.FastRecords
public import QED.FourLoop.GroupV.Relations.FastChanges
public import QED.FourLoop.GroupV.Relations.JoinedRanges
public import QED.FourLoop.GroupV.Relations.StatementOfProof

/-!
# Wide Certificate Files

File and range checks using wide coefficient cancellation.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Wide

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert Finset

noncomputable section

/-- The shared relation record check, exposed at the table's wide entry point. -/
kthm rel_chunk := @QED.FourLoop.GroupV.Relations.rel_chunk

/-- The shared move record check, exposed at the table's wide entry point. -/
kthm mov_chunk := @QED.FourLoop.GroupV.Relations.mov_chunk

/-- The shared closing record check, exposed at the table's wide entry point. -/
kthm close_chunk := @QED.FourLoop.GroupV.Relations.close_chunk

/-- Concatenates matching adjacent ranges. -/
kthm SameR.cat := @QED.FourLoop.GroupV.Relations.SameR.cat

/-- The multiplier with the number `v` as a Laurent polynomial in `e`, orders `-12` to `4` (without
the
common denominator of all multipliers). -/
noncomputable def lam (v : ℕ) (e : ℂ) : ℂ := ∑ k ∈ range 17, (zd v k : ℂ) * e ^ ((k : ℤ) - 12)

/-- The multiplier of the row `(c, r)`. -/
noncomputable def mu (T : Tr) (c r : ℕ) (e : ℂ) : ℂ := lam ((dat T c).v.sel r) e

/-- **What Lean checks for one file.** -/
structure File.Good (F : File) : Prop where
  right : Right F.T
  fam_lt : ∀ k ∈ F.fam, k < 17
  chunk : ∀ c < NC, match F.info c with
    | some x => ChunkOk F.fam c (dat F.T c) x
    | none => (dat F.T c).s = []

/-- The sum of the closing rows: multiplier times value of the label; `val` are the values of the
labels of the hosts. -/
noncomputable def File.closing (F : File) (val : ℕ → ℂ) (e : ℂ) : ℂ :=
  ∑ c ∈ range NC, ∑ r ∈ range 32, mu F.T c r e * ((F.labs c)[r]?).elim 0 fun L => val (unp F.fam L)

/-- **What Lean checks for the closing rows of all files together**: the tables `J x` have only
closing rows. `φ i c = (x, c')` is the chunk `c'` of the table `J x`
which repeats the chunk `c` of the file `i`; the other chunks of these tables are the set `R`. Since
each `J x` is an accepted table, the sum of the multipliers is zero for each label. -/
structure Joined {ι κ : Type} [Fintype ι] [Fintype κ] (F : ι → File) (J : κ → File) (φ : ι → ℕ → κ ×
    ℕ) (R : Finset (κ × ℕ)) : Prop where
  good : ∀ x, QED.FourLoop.GroupV.Relations.Wide.File.Good (J x)
  only : ∀ x, ∀ c < NC, ∀ y, (J x).info c = some y → ∃ Ls, y = .close Ls
  same : ∀ i, ∀ c < NC, (F i).labs c ≠ [] → Same (F i) (J (φ i c).1) c (φ i c).2
  inj : ∀ i, ∀ c < NC, ∀ i', ∀ c' < NC, (F i).labs c ≠ [] → (F i').labs c' ≠ [] → φ i c = φ i' c' →
      i = i' ∧ c = c'
  rest : ∀ x, ∀ c' < NC, (x, c') ∈ R ↔ ∀ i, ∀ c < NC, (F i).labs c ≠ [] → φ i c ≠ (x, c')
  small : ∀ x ∈ R, x.2 < NC

/-- The sum of the remaining closing rows, those of the target and of the final integrals. -/
noncomputable def restSum {κ : Type} (J : κ → File) (R : Finset (κ × ℕ)) (val : ℕ → ℂ) (e : ℂ) : ℂ
    :=
  ∑ x ∈ R, ∑ r ∈ range 32, mu (J x.1).T x.2 r e * (((J x.1).labs x.2)[r]?).elim 0 fun L => val (unp
      (J x.1).fam L)

/-- **The test of an expansion**: `Den * num / den`, a rational function of `e = d - 4`, has the
orders `-12` to `4` with the coefficients `g`; `v` is the order of `den`. -/
def expOk (Den : ℤ) (num den : List ℤ) (v : ℕ) (g : List ℤ) : Bool :=
  decide (g.length = 17) && ((List.range v).all fun i => decide (den.getD i 0 = 0)) && decide
      (den.getD v 0 ≠ 0) &&
  (List.range (17 + v)).all fun i => decide ((if 12 ≤ i then Den * num.getD (i - 12) 0 else 0) =
      mulC den g i)

/-- What is known of a file for the comparison of the closing rows: all closing rows are in the
chunks from `a` to `b - 1`. -/
structure Ends (F : File) (fam : List ℕ) (T : Tr) (K : KT) (a b : ℕ) : Prop where
  good : QED.FourLoop.GroupV.Relations.Wide.File.Good F
  fam : F.fam = fam
  tab : F.T = T
  labs : ∀ c < NC, F.labs c = (K.node lev c).labs
  range : ∀ c < NC, F.labs c ≠ [] → a ≤ c ∧ c < b

private theorem at_node {P : ℕ → ℕ → Tr → KT → Prop}
    (child : ∀ {k p T K r}, P (k + 1) p T K → r < 2 →
      P k (2 * p + r) (if r = 0 then T.left else T.right)
        (if r = 0 then K.left else K.right))
    {d k p c : ℕ} {T : Tr} {K : KT}
    (h : P (d + k) p T K) (hc : c < 2 ^ d) :
    P k (p * 2 ^ d + c) (node T d c) (K.node d c) := by
  induction d generalizing k c with
  | zero =>
    have : c = 0 := by simpa using hc
    simpa [this, node, KT.node] using h
  | succ d ih =>
    have hlevel : d + (k + 1) = d + 1 + k := by omega
    have half : c / 2 < 2 ^ d := by
      rw [pow_succ] at hc
      omega
    have hindex : p * 2 ^ (d + 1) + c = 2 * (p * 2 ^ d + c / 2) + c % 2 := by
      rw [pow_succ, ← Nat.mul_assoc]
      omega
    rw [node, KT.node, hindex]
    exact child (ih (k := k + 1) (hlevel ▸ h : P (d + (k + 1)) p T K) half)
      (Nat.mod_lt _ (by decide))

private theorem allK_child {fam : List ℕ} {k p r : ℕ} {T : Tr} {K : KT}
    (h : AllK fam (k + 1) p T K) (hr : r < 2) :
    AllK fam k (2 * p + r) (if r = 0 then T.left else T.right)
      (if r = 0 then K.left else K.right) := by
  cases K with
  | nd l t =>
    change AllK fam k (2 * p) T.left l ∧ AllK fam k (2 * p + 1) T.right t at h
    by_cases hz : r = 0
    · simpa [hz, KT.left] using h.1
    · have : r = 1 := by omega
      simpa [this, KT.right] using h.2
  | no | rows | close =>
    change T = .nil at h
    subst T
    simpa [Tr.left, Tr.right, KT.left, KT.right] using (AllK.no (fam := fam) k (2 * p + r))

private theorem lab_and_info {fam : List ℕ} {c : ℕ} {T : Tr} {K : KT}
    (h : AllK fam 0 c T K) :
    ∃ o : Option Info,
      (match o with | some x => ChunkOk fam c (leaf T) x | none => (leaf T).s = []) ∧
      (o.map Info.labs).getD [] = K.labs ∧
      (∀ x, o = some x → (∃ Ls, x = .close Ls) ∨ K = .rows) := by
  cases K with
  | no | nd =>
    change T = .nil at h
    subst T
    exact ⟨none, rfl, rfl, by simp⟩
  | rows =>
    change RowsOk fam c (leaf T) at h
    obtain ⟨x, hx, hcheck⟩ := h
    refine ⟨some x, hcheck, ?_, fun _ _ => Or.inr rfl⟩
    cases x with
    | rel | move => rfl
    | close ls => exact (hx ls rfl).elim
  | close n u =>
    exact ⟨some (.close (labsU n u)), h, rfl, by
      intro x hx
      cases hx
      exact Or.inl ⟨_, rfl⟩⟩

private theorem level_bound : NC = 2 ^ lev := by
  unfold NC lev
  decide

/-- A checked record tree determines a good file with the prescribed labels. -/
theorem file_exists {T : Tr} {fam : List ℕ} {K : KT}
    (h : AllK fam lev 0 T K) (hR : Right T) (hfam : ∀ k ∈ fam, k < 17) :
    ∃ F : File, F.T = T ∧ F.fam = fam ∧ QED.FourLoop.GroupV.Relations.Wide.File.Good F
        ∧ (∀ c < NC, F.labs c = (K.node lev c).labs)
      ∧
      (∀ c < NC, ∀ x, F.info c = some x → (∃ Ls, x = .close Ls) ∨ K.node lev c = .rows) := by
  classical
  have leaves (c : ℕ) (hc : c < NC) : AllK fam 0 c (node T lev c) (K.node lev c) := by
    have h' : AllK fam (lev + 0) 0 T K := h
    have hc' : c < 2 ^ lev := level_bound ▸ hc
    simpa only [Nat.zero_mul, Nat.zero_add] using at_node allK_child h' hc'
  let info (c : ℕ) : Option Info :=
    if hc : c < NC then Classical.choose (lab_and_info (leaves c hc)) else none
  let F : File := ⟨T, fam, info⟩
  have hinfo (c : ℕ) (hc : c < NC) :
      F.info c = Classical.choose (lab_and_info (leaves c hc)) := by
    change info c = _
    exact dite_eq_left hc
  refine ⟨F, rfl, rfl, ⟨hR, hfam, ?_⟩, ?_, ?_⟩
  · intro c hc
    rw [hinfo c hc]
    exact (Classical.choose_spec (lab_and_info (leaves c hc))).1
  · intro c hc
    rw [File.labs, hinfo c hc]
    exact (Classical.choose_spec (lab_and_info (leaves c hc))).2.1
  · intro c hc x hx
    rw [hinfo c hc] at hx
    exact (Classical.choose_spec (lab_and_info (leaves c hc))).2.2 x hx

/-- The file chosen from the proved existence theorem. -/
noncomputable def mkF {T : Tr} {fam : List ℕ} {K : KT}
    (h : AllK fam lev 0 T K) (hR : Right T) (hfam : ∀ k ∈ fam, k < 17) : File :=
  Classical.choose (file_exists h hR hfam)

private theorem inR_child {a b k p r : ℕ} {K : KT}
    (h : K.inR a b (k + 1) p = true) (hr : r < 2) :
    (if r = 0 then K.left else K.right).inR a b k (2 * p + r) = true := by
  cases K with
  | no | rows | close =>
    split <;> rfl
  | nd l t =>
    have h' : (Bool.rec false (t.inR a b k (2 * p + 1)) (l.inR a b k (2 * p))) = true := h
    cases hl : l.inR a b k (2 * p)
    · simp [hl] at h'
    · have ht : t.inR a b k (2 * p + 1) = true := by simpa only [hl] using h'
      by_cases hz : r = 0
      · simpa [hz, KT.left] using hl
      · have : r = 1 := by omega
        simpa [this, KT.right] using ht

/-- The closing-range test locates the closing rows of the assembled file. -/
theorem ends_of {T : Tr} {fam : List ℕ} {K : KT} {a b : ℕ}
    (h : AllK fam lev 0 T K) (hR : Right T) (hfam : ∀ k ∈ fam, k < 17)
    (hr : K.inR a b lev 0 = true) : Ends (mkF h hR hfam) fam T K a b := by
  have spec := Classical.choose_spec (file_exists h hR hfam)
  refine ⟨spec.2.2.1, spec.2.1, spec.1, spec.2.2.2.1, ?_⟩
  intro c hc hne
  have h' : (K.node lev c).inR a b 0 c = true := by
    have hc' : c < 2 ^ lev := level_bound ▸ hc
    simpa only [Nat.zero_mul, Nat.zero_add] using
      (at_node (P := fun k p _ K => K.inR a b k p = true)
        (fun h hr => inR_child h hr) (d := lev) (T := T) (k := 0) hr hc')
  have hLab : (mkF h hR hfam).labs c = (K.node lev c).labs := spec.2.2.2.1 c hc
  rw [hLab] at hne
  cases he : K.node lev c with
  | no | rows | nd => exact (hne (by rw [he]; rfl)).elim
  | close n u =>
    rw [he] at h'
    change Bool.rec false (Nat.ble (c + 1) b) (Nat.ble a c) = true at h'
    cases ha : Nat.ble a c with
    | false => simp [ha] at h'
    | true =>
      rw [ha] at h'
      exact ⟨Nat.le_of_ble_eq_true ha, Nat.le_of_ble_eq_true h'⟩

private theorem noRows_child {r : ℕ} {K : KT} (h : K.noRows = true) :
    (if r = 0 then K.left else K.right).noRows = true := by
  cases K with
  | no | rows | close => split <;> rfl
  | nd l t =>
    change Bool.rec false t.noRows l.noRows = true at h
    cases hl : l.noRows
    · simp [hl] at h
    · have ht : t.noRows = true := by simpa only [hl] using h
      split
      · exact hl
      · exact ht

/-- A checked tree with no row records gives a file containing only closing records. -/
theorem only_close {T : Tr} {fam : List ℕ} {K : KT}
    (h : AllK fam lev 0 T K) (hR : Right T) (hfam : ∀ k ∈ fam, k < 17)
    (hr : K.noRows = true) :
    ∀ c < NC, ∀ y, (mkF h hR hfam).info c = some y → ∃ Ls, y = .close Ls := by
  intro c hc y hy
  have hc' : c < 2 ^ lev := level_bound ▸ hc
  have h' : (K.node lev c).noRows = true :=
    at_node (P := fun _ _ _ K => K.noRows = true) (fun h _ => noRows_child h)
      (d := lev) (T := T) (p := 0) (k := 0) hr hc'
  rcases (Classical.choose_spec (file_exists h hR hfam)).2.2.2.2 c hc y hy with hy | he
  · exact hy
  · rw [he] at h'
    cases h'

/-- Matching packed closing records give a singleton range of matching chunks. -/
theorem SameR.one {F J : File} {fam : List ℕ} {T T' : Tr} {K K' : KT} {a b a1 b1 a2 b2 j : ℕ}
    (hF : Ends F fam T K a1 b1) (hJ : Ends J fam T' K' a2 b2)
    {S S' : StC} {c c' n u : ℕ} {v : VR}
    (h1 : Tie T c (closeD S c n u v)) (h2 : Tie T' c' (closeD S' c' n u v))
    (hc : Nat.beq (Nat.add a j) c = true) (hc' : Nat.beq (Nat.add b j) c' = true)
    (hl : Nat.ble c' 8191 = true) (hl' : Nat.ble c 8191 = true)
    (hk : K.node lev c = .close n u) (hk' : K'.node lev c' = .close n u) (hn : Nat.ble 1 n = true) :
    SameR F J a b j (Nat.succ j) := by
  have e : a + j = c := Nat.eq_of_beq_eq_true hc
  have e' : b + j = c' := Nat.eq_of_beq_eq_true hc'
  have bound {d : ℕ} (h : Nat.ble d 8191 = true) : d < NC := by
    have := Nat.le_of_ble_eq_true h
    unfold NC
    omega
  intro j' hj hj'
  have : j' = j := by omega
  subst j'
  rw [e, e']
  refine ⟨⟨bound hl, ?_, ?_⟩, ?_⟩
  · rw [hF.labs c (bound hl'), hJ.labs c' (bound hl), hk, hk', hF.fam, hJ.fam]
  · rw [hF.tab, hJ.tab]
    have labelData {tree : Tr} {index : ℕ} {d : Dat} (ht : Tie tree index d) :
        dat tree index = d := by
      have hLeaf : node tree lev index = .lf d := ht.1
      rw [dat, hLeaf]
      rfl
    rw [labelData h1, labelData h2]
    rfl
  · rw [hF.labs c (bound hl'), hk]
    change labsU n u ≠ []
    intro hempty
    have hlen : (labsU n u).length = n := by simp [labsU]
    rw [hempty] at hlen
    have hpos := Nat.le_of_ble_eq_true hn
    simp only [List.length_nil] at hlen
    omega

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
    (hF : ∀ i, ∀ c < NC, (F i).labs c ≠ [] → ea i ≤ c ∧ c < eb i)
        (hJ : ∀ x, QED.FourLoop.GroupV.Relations.Wide.File.Good (J x))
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

end

end QED.FourLoop.GroupV.Relations.Wide
