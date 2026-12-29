/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ClosingRanges

/-!
# File Assembly

Construction of certificate files from checked trees and proofs about their closing rows.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations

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
    ∃ F : File, F.T = T ∧ F.fam = fam ∧ F.Good ∧ (∀ c < NC, F.labs c = (K.node lev c).labs) ∧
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

end QED.FourLoop.GroupV.Relations
