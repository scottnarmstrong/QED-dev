/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextCancellation
public import QED.FourLoop.GroupV.Relations.FileAssembly
public import QED.FourLoop.GroupV.Relations.FastChanges
public import QED.FourLoop.GroupV.Relations.ClosingRanges
public import QED.FourLoop.GroupV.Relations.LongMoveRows
public import QED.FourLoop.GroupV.Relations.NextStoredSegments
public import QED.FourLoop.GroupV.Relations.NextVanishingRows
public import QED.FourLoop.GroupV.Relations.NextScaledMultipliers
public import QED.FourLoop.GroupV.Relations.ScaledClosingRows
public import QED.FourLoop.GroupV.Relations.StatementOfProof

/-!
# Certificate Files, 24 orders

File and range checks using 24-order coefficient cancellation.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Next

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert Finset

noncomputable section

/-- The shared closing record check, exposed at the table's 24-order entry point. -/
kthm close_chunk := @QED.FourLoop.GroupV.Relations.close_chunk

/-- **All records below the node `t` with the number `p`, `k` levels above the leaves, passed their
tests.** This is `Relations.AllK`, but a record of rows may also be a move with many terms. -/
def AllK (fam : List ℕ) : ℕ → ℕ → Tr → KT → Prop
  | k + 1, p, t, .nd l r => AllK fam k (2 * p) t.left l ∧ AllK fam k (2 * p + 1) t.right r
  | 0, p, t, .rows => RowsOk fam p (leaf t) ∨ LongMoveOk fam p (leaf t)
  | 0, p, t, .close n u => closeOk 11 fam p (leaf t) (labsU n u) = true
  | _, _, t, _ => t = .nil

/-- The empty tree. -/
theorem AllK.no {fam : List ℕ} (k p : ℕ) : AllK fam k p .nil .no := by
  cases k <;> rfl

/-- A record of relations or moves. -/
theorem AllK.rows {fam : List ℕ} {p : ℕ} {a : Dat} (h : RowsOk fam p a) :
    AllK fam 0 p (.lf a) .rows := Or.inl h

/-- A record of moves with many terms. -/
theorem AllK.longRows {fam : List ℕ} {p : ℕ} {a : Dat} (h : LongMoveOk fam p a) :
    AllK fam 0 p (.lf a) .rows := Or.inr h

/-- A record of closing rows. -/
theorem AllK.close {fam : List ℕ} {p n u : ℕ} {a : Dat}
    (h : closeOk 11 fam p a (labsU n u) = true) : AllK fam 0 p (.lf a) (.close n u) := h

/-- Two trees side by side. -/
theorem AllK.nd {fam : List ℕ} {k p : ℕ} {l r : Tr} {kl kr : KT}
    (h1 : AllK fam k (Nat.mul 2 p) l kl) (h2 : AllK fam k (Nat.succ (Nat.mul 2 p)) r kr) :
    AllK fam (Nat.succ k) p (.nd l r) (.nd kl kr) := ⟨h1, h2⟩

/-- The closing records `a + j` of the file `F` with the denominator `p`, for `j` from `lo` to
`hi - 1`, are repeated as the records `b + j` of the table `J` with the denominator `q`. This is a
structure and not a definition, so that the kernel refuses a wrong denominator at once and does not
look into the statement. -/
structure SameR (p q : ℕ) (F J : File) (a b lo hi : ℕ) : Prop where
  same : ∀ j, lo ≤ j → j < hi →
    Stored.SameScaled 19 zd p q F J (a + j) (b + j) ∧ F.labs (a + j) ≠ []

/-- Concatenates matching adjacent ranges. -/
theorem SameR.cat {p q : ℕ} {F J : File} {a b l m h : ℕ} (h1 : SameR p q F J a b l m)
    (h2 : SameR p q F J a b m h) : SameR p q F J a b l h where
  same j hj hj2 := (lt_or_ge j m).elim (h1.same j hj) fun h3 => h2.same j h3 hj2

/-- The multiplier with the number `v` as a Laurent polynomial in `e`, orders `-19` to `4` (without
the common denominator of the file or table). -/
noncomputable def lam (v : ℕ) (e : ℂ) : ℂ := ∑ k ∈ range 24, (zd v k : ℂ) * e ^ ((k : ℤ) - 19)

/-- The multiplier of the row `(c, r)`. -/
noncomputable def mu (T : Tr) (c r : ℕ) (e : ℂ) : ℂ := lam ((dat T c).v.sel r) e

/-- **What Lean checks for one file.** -/
structure File.Good (F : File) : Prop where
  right : Right F.T
  fam_lt : ∀ k ∈ F.fam, k < 17
  chunk : ∀ c < NC, match F.info c with
    | some x => RecordOk F.fam c (dat F.T c) x
    | none => (dat F.T c).s = []

/-- The sum of the closing rows: multiplier times value of the label; `val` are the values of the
labels of the hosts. -/
noncomputable def File.closing (F : File) (val : ℕ → ℂ) (e : ℂ) : ℂ :=
  ∑ c ∈ range NC, ∑ r ∈ range 32, mu F.T c r e * ((F.labs c)[r]?).elim 0 fun L => val (unp F.fam L)

/-- **What Lean checks for the closing rows of all files together**: the tables `J x` have only
closing rows. The file `i` has the denominator `p i`, the table `J x` the denominator `q x`.
`φ i c = (x, c')` is the chunk `c'` of the table `J x` which repeats the chunk `c` of the file `i`,
for the chunks before `stop i`. The chunks from `stop i` on have only labels of vanishing sectors
and are not repeated. The other chunks of the tables are the set `R`. Since each `J x` is an
accepted table, the sum of the multipliers is zero for each label. -/
structure Joined {ι κ : Type} [Fintype ι] [Fintype κ] (F : ι → File) (J : κ → File) (p : ι → ℤ)
    (q : κ → ℤ) (φ : ι → ℕ → κ × ℕ) (stop : ι → ℕ) (R : Finset (κ × ℕ)) : Prop where
  file_ne : ∀ i, p i ≠ 0
  table_ne : ∀ x, q x ≠ 0
  good : ∀ x, Next.File.Good (J x)
  only : ∀ x, ∀ c < NC, ∀ y, (J x).info c = some y → ∃ Ls, y = .close Ls
  same : ∀ i, ∀ c < NC, c < stop i → (F i).labs c ≠ [] →
    Stored.SameScaled 19 zd (p i) (q (φ i c).1) (F i) (J (φ i c).1) c (φ i c).2
  inj : ∀ i, ∀ c < NC, ∀ i', ∀ c' < NC, c < stop i → c' < stop i' → (F i).labs c ≠ [] →
    (F i').labs c' ≠ [] → φ i c = φ i' c' → i = i' ∧ c = c'
  rest : ∀ x, ∀ c' < NC, (x, c') ∈ R ↔
    ∀ i, ∀ c < NC, c < stop i → (F i).labs c ≠ [] → φ i c ≠ (x, c')
  small : ∀ x ∈ R, x.2 < NC
  vanish : ∀ i, ∀ c < NC, stop i ≤ c → ∀ L ∈ (F i).labs c, zeroLab (unp (F i).fam L) = true

/-- What is known of a file for the comparison of the closing rows: all closing rows are in the
chunks from `a` to `b - 1`. -/
structure Ends (F : File) (fam : List ℕ) (T : Tr) (K : KT) (a b : ℕ) : Prop where
  good : Next.File.Good F
  fam : F.fam = fam
  tab : F.T = T
  labs : ∀ c < NC, F.labs c = (K.node lev c).labs
  range : ∀ c < NC, F.labs c ≠ [] → a ≤ c ∧ c < b

/-- What is known of a file with relations: its closing rows begin with the chunk `a`, and from the
chunk `z` on they belong to vanishing sectors. -/
structure FileEnds (F : File) (fam : List ℕ) (T : Tr) (K : KT) (a z : ℕ) : Prop where
  good : Next.File.Good F
  fam : F.fam = fam
  tab : F.T = T
  labs : ∀ c < NC, F.labs c = (K.node lev c).labs
  first : ∀ c < NC, F.labs c ≠ [] → a ≤ c
  vanish : ∀ c < NC, z ≤ c → ∀ L ∈ F.labs c, zeroLab (unp F.fam L) = true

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
      (match o with | some x => RecordOk fam c (leaf T) x | none => (leaf T).s = []) ∧
      (o.map Info.labs).getD [] = K.labs ∧
      (∀ x, o = some x → (∃ Ls, x = .close Ls) ∨ K = .rows) := by
  cases K with
  | no | nd =>
    change T = .nil at h
    subst T
    exact ⟨none, rfl, rfl, by simp⟩
  | rows =>
    change RowsOk fam c (leaf T) ∨ LongMoveOk fam c (leaf T) at h
    obtain ⟨x, hx, hcheck⟩ | h := h
    · refine ⟨some x, ?_, ?_, fun _ _ => Or.inr rfl⟩
      · cases x with
        | rel | move => exact Or.inl hcheck
        | close ls => exact (hx ls rfl).elim
      · cases x with
        | rel | move => rfl
        | close ls => exact (hx ls rfl).elim
    · exact ⟨some (.move ⟨0, 0, [], [], [], 0, [], 0, []⟩ 0 0 0 0 0 0 [] []), Or.inr h, rfl,
        fun _ _ => Or.inr rfl⟩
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
    ∃ F : File, F.T = T ∧ F.fam = fam ∧ Next.File.Good F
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

private theorem vanishesFrom_child {fam : List ℕ} {z p r : ℕ} {K : KT}
    (h : K.vanishesFrom fam z p = true) (hr : r < 2) :
    (if r = 0 then K.left else K.right).vanishesFrom fam z (2 * p + r) = true := by
  cases K with
  | no | rows | close => split <;> rfl
  | nd l t =>
    have h' : (bif l.vanishesFrom fam z (2 * p) then t.vanishesFrom fam z (2 * p + 1) else false) =
      true := h
    cases hl : l.vanishesFrom fam z (2 * p) with
    | false => simp [hl] at h'
    | true =>
      rw [hl, Bool.cond_true] at h'
      by_cases hz : r = 0
      · simpa [hz, KT.left] using hl
      · have : r = 1 := by omega
        simpa [this, KT.right] using h'

/-- The labels of the closing rows of a good file are in range. -/
private theorem labIn_of_mem_labs {F : File} (h : Next.File.Good F) {c L : ℕ} (hc : c < NC)
    (hL : L ∈ F.labs c) : labIn 11 F.fam L = true := by
  have hk := h.chunk c hc
  rw [File.labs] at hL
  cases he : F.info c with
  | none => simp [he] at hL
  | some x =>
    rw [he] at hk hL
    cases x with
    | rel | move => simp [Info.labs] at hL
    | close Ls =>
      have hk : closeOk 11 F.fam c (dat F.T c) Ls = true := hk
      rw [closeOk, Bool.and_eq_true] at hk
      exact List.all_eq_true.1 hk.2 L hL

/-- The test of the labels gives the chunks of vanishing sectors at the end of a file. -/
theorem Ends.fileEnds {F : File} {fam : List ℕ} {T : Tr} {K : KT} {a b z : ℕ}
    (h : Ends F fam T K a b) (hz : K.vanishesFrom fam z 0 = true) : FileEnds F fam T K a z := by
  refine ⟨h.good, h.fam, h.tab, h.labs, fun c hc hn => (h.range c hc hn).1, fun c hc hzc L hL => ?_⟩
  have hv : (K.node lev c).vanishesFrom fam z c = true := by
    have hc' : c < 2 ^ lev := level_bound ▸ hc
    simpa only [Nat.zero_mul, Nat.zero_add] using
      at_node (P := fun _ p _ K => K.vanishesFrom fam z p = true)
        (fun h hr => vanishesFrom_child h hr) (d := lev) (T := T) (k := 0) hz hc'
  have hin := fun L => labIn_of_mem_labs h.good hc (L := L)
  rw [h.labs c hc, h.fam] at hin
  rw [h.labs c hc] at hL
  rw [h.fam]
  cases he : K.node lev c with
  | no | rows | nd => simp [he, KT.labs] at hL
  | close n u =>
    rw [he] at hv hL hin
    have hv : (bif Nat.ble z c then isVanishingRecord fam n u else true) = true := hv
    rw [show Nat.ble z c = true from Nat.ble_eq ▸ hzc, Bool.cond_true] at hv
    exact zeroLab_of_isVanishingRecord (h.fam ▸ h.good.fam_lt) hin hv L hL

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

/-- Closing records with the same labels and the same stored numerators, for the denominator `P` of
the file and the denominator `Q` of the table, give a range of one matching chunk. -/
theorem SameR.one {F J : File} {fam : List ℕ} {T T' : Tr} {K K' : KT} {a b a1 b1 a2 b2 j : ℕ}
    (hF : Ends F fam T K a1 b1) (hJ : Ends J fam T' K' a2 b2)
    {S S' : StC} {c c' n u P Q g d k D M : ℕ}
    (h1 : Tie T c (closeD S c n u (multipliers P n g d k D M)))
    (h2 : Tie T' c' (closeD S' c' n u (multipliers Q n g d k D M)))
    (hc : Nat.beq (Nat.add a j) c = true) (hc' : Nat.beq (Nat.add b j) c' = true)
    (hl : Nat.ble c' 8191 = true) (hl' : Nat.ble c 8191 = true)
    (hk : K.node lev c = .close n u) (hk' : K'.node lev c' = .close n u) (hn : Nat.ble 1 n = true)
    (hs : fitsBoth P Q d k D = true) : SameR P Q F J a b j (Nat.succ j) := by
  have e : a + j = c := Nat.eq_of_beq_eq_true hc
  have e' : b + j = c' := Nat.eq_of_beq_eq_true hc'
  have bound {d : ℕ} (h : Nat.ble d 8191 = true) : d < NC := by
    have := Nat.le_of_ble_eq_true h
    unfold NC
    omega
  refine ⟨fun j' hj hj' => ?_⟩
  have : j' = j := by omega
  subst j'
  rw [e, e']
  have labelData {tree : Tr} {index : ℕ} {d : Dat} (ht : Tie tree index d) :
      dat tree index = d := by
    have hLeaf : node tree lev index = .lf d := ht.1
    rw [dat, hLeaf]
    rfl
  refine ⟨⟨bound hl, ?_, fun r hr k' hk'' => ?_⟩, ?_⟩
  · rw [hF.labs c (bound hl'), hJ.labs c' (bound hl), hk, hk', hF.fam, hJ.fam]
  · rw [hF.tab, hJ.tab, labelData h1, labelData h2]
    exact mul_zd_multipliers hs hr hk''
  · rw [hF.labs c (bound hl'), hk]
    change labsU n u ≠ []
    intro hempty
    have hlen : (labsU n u).length = n := by simp [labsU]
    rw [hempty] at hlen
    have hpos := Nat.le_of_ble_eq_true hn
    simp only [List.length_nil] at hlen
    omega

end

end QED.FourLoop.GroupV.Relations.Next
